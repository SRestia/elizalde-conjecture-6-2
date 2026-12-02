"""Assemble kernel-checked grid slices into the universal Hermite certificate.

First use run_elliptic_grid.py in the same build directory to produce the slices.
--follow permits plane assembly while the slice generator is still running.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import time

from generate_elliptic_planes import emit


HERE = Path(__file__).resolve().parent
SPACE = HERE.parent.parent


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('build',type=Path)
    ap.add_argument('--follow',action='store_true')
    ap.add_argument('--jobs',type=int,default=2)
    ap.add_argument('--reserve-gib',type=float,default=0,
                    help='Before each plane, require this much memory plus a 1 GiB worker allowance.')
    ap.add_argument('--planes-only',action='store_true')
    ap.add_argument('--batch',type=int,default=4)
    local=SPACE/'.oma/lean-4.33.1-windows/bin/lean.exe'
    ap.add_argument('--lean',default=str(local) if local.exists() else 'lean')
    args=ap.parse_args()
    build=args.build.resolve()
    emit(build,args.batch)
    env=os.environ.copy()
    search=[str(build)]
    if env.get('LEAN_PATH'):
        search += env['LEAN_PATH'].split(os.pathsep)
    pkg=SPACE/'.oma/formal-conjectures/.lake/packages'
    if pkg.exists():
        search += [str(d/'.lake/build/lib/lean') for d in pkg.iterdir() if d.is_dir()]
    env['LEAN_PATH']=os.pathsep.join(search)

    def compile(name,source=False):
        src=build/(name+'.lean')
        if source and (not src.exists() or src.read_bytes()!=(HERE/src.name).read_bytes()):
            shutil.copy2(HERE/src.name,src)
        obj=build/(name+'.olean')
        if obj.is_file() and obj.stat().st_mtime>=src.stat().st_mtime:
            return
        start=time.monotonic()
        log=build/(name+'.log')
        pending=build/(name+f'.{os.getpid()}.olean')
        with log.open('w',encoding='utf-8') as out:
            subprocess.run([args.lean,'-DwarningAsError=true','-R',str(build),'-o',str(pending),str(src)],
                           check=True,cwd=build,env=env,stdout=out,stderr=subprocess.STDOUT)
        os.replace(pending,obj)
        print(f'{name} checked in {time.monotonic()-start:.1f}s',flush=True)

    compile('EllipticRows',True)
    def plane(s):
        obj=build/f'EllipticSlice{s}.olean'
        while not obj.exists():
            if not args.follow:
                raise FileNotFoundError(obj)
            time.sleep(5)
        if args.reserve_gib:
            import psutil
            while psutil.virtual_memory().available < (args.reserve_gib+1)*2**30:
                time.sleep(5)
        compile(f'EllipticPlane{s}')
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(plane,range(39)))
    if args.planes_only:
        return
    for name in ['PolynomialGrid','EllipticExpr','EllipticShape','EllipticIdentities',
                 'EllipticLift','EllipticAtomDegrees','EllipticDegree']:
        compile(name,True)
    compile('EllipticCertificate')
    print((build/'EllipticCertificate.log').read_text(encoding='utf-8'),end='')
    for name in ['EllipticHornerDeriv','EllipticHermite','EllipticField','EllipticExact']:
        compile(name,True)
    print((build/'EllipticExact.log').read_text(encoding='utf-8'),end='')


if __name__=='__main__':
    main()
