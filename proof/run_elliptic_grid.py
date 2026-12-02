"""Build all exact kernel grid checks, with bounded parallelism and restart support.

Runtime dependencies: the upstream project's Lean/Mathlib, and python-flint
for generating the integer tables. No solver or native decision axiom is used.
"""

import argparse
import concurrent.futures
import os
from pathlib import Path
import shutil
import subprocess
import threading
import time

from generate_elliptic_lean import generate
from generate_elliptic_slice import emit


HERE = Path(__file__).resolve().parent
SPACE = HERE.parent.parent
PROJECT = SPACE/'.oma/formal-conjectures'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build',type=Path)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--reserve-gib',type=float,default=0,
                        help='Leave this much physical memory available when starting a worker.')
    parser.add_argument('--batch',type=int,default=4)
    parser.add_argument('--first',type=int,default=0)
    parser.add_argument('--last',type=int,default=38)
    local = SPACE/'.oma/lean-4.33.1-windows/bin/lean.exe'
    parser.add_argument('--lean',default=str(local) if local.is_file() else 'lean')
    args = parser.parse_args()
    build = args.build.resolve()
    build.mkdir(parents=True,exist_ok=True)
    env = os.environ.copy()
    search = [str(build)]
    if env.get('LEAN_PATH'):
        search += env['LEAN_PATH'].split(os.pathsep)
    pkg = PROJECT/'.lake/packages'
    if pkg.is_dir():
        search += [str(x/'.lake/build/lib/lean') for x in pkg.iterdir() if x.is_dir()]
    env['LEAN_PATH'] = os.pathsep.join(search)
    admission = threading.Lock()

    def compile(name):
        src = build/(name+'.lean')
        obj = build/(name+'.olean')
        log = build/(name+'.log')
        # The generator writes each immutable task to a fresh build directory.
        if obj.exists() and obj.stat().st_mtime >= src.stat().st_mtime:
            return
        start = time.monotonic()
        with log.open('w',encoding='utf-8') as out:
            command=[args.lean,'-DwarningAsError=true','-R',str(build),'-o',str(obj),str(src)]
            with admission:
                if args.reserve_gib:
                    import psutil
                    parent=psutil.Process()
                    while True:
                        available=psutil.virtual_memory().available
                        for child in parent.children():
                            try:
                                available -= max(0,2.5*2**30-child.memory_info().rss)
                            except psutil.NoSuchProcess:
                                pass
                        if available >= (args.reserve_gib+2.5)*2**30:
                            break
                        time.sleep(3)
                proc=subprocess.Popen(command,cwd=build,env=env,stdout=out,stderr=subprocess.STDOUT)
            if proc.wait():
                raise subprocess.CalledProcessError(proc.returncode,command)
        print(f'{name} kernel-checked in {time.monotonic()-start:.1f}s',flush=True)

    for base in ('EllipticData','EllipticGrid'):
        src = HERE/(base+'.lean')
        dst = build/src.name
        if not dst.is_file() or dst.read_bytes() != src.read_bytes():
            shutil.copy2(src,dst)
        compile(base)
    tables = generate()
    targets = list(range(args.first,args.last+1))
    for s in targets:
        name=f'EllipticSlice{s}'
        if not (build/(name+'.lean')).is_file():
            emit(tables,s,build,checks=True,batch=args.batch)
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as exe:
        list(exe.map(compile,[f'EllipticSlice{s}' for s in targets]))


if __name__ == '__main__':
    main()
