"""Append the ODE→H1 interface to the exact original reduction and kernel-check it."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess


HERE=Path(__file__).resolve().parent
SPACE=HERE.parent.parent
PROJECT=SPACE/'.oma/formal-conjectures'
BLOB='68abbda1050206ad56acd09b23c6fe162e192264'


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--reduction',type=Path,default=SPACE/'.oma/tmp/dyck-pr157354.lean')
    ap.add_argument('--build',type=Path,default=SPACE/'.oma/tmp/elliptic-full')
    local=SPACE/'.oma/lean-4.33.1-windows/bin/lean.exe'
    ap.add_argument('--lean',default=str(local) if local.exists() else 'lean')
    args=ap.parse_args()
    raw=args.reduction.read_bytes()
    assert hashlib.sha1(f'blob {len(raw)}\0'.encode()+raw).hexdigest()==BLOB
    src=raw.decode()
    block=src.split('private def coefficientData',1)[1].split('| _ => #[]',1)[0]
    rows={int(i):json.loads(txt) for i,txt in re.findall(r'\|\s*(\d+)\s*=>\s*#(\[[^\n]*\])',block)}
    data=json.loads((HERE/'operator.json').read_text())
    assert len(rows)==168 and all(rows[28*r+d]==data[r][d] for r in range(6) for d in range(28))
    print('All 3,192 input entries match the authenticated upstream Git blob.',flush=True)
    build=args.build.resolve(); build.mkdir(exist_ok=True,parents=True)
    source=build/'VerifiedH1Interface.lean'
    source.write_text('import OperatorCoefficients\n'+src+'\n'+
                      (HERE/'h1-interface.lean.inc').read_text(encoding='utf-8'),
                      encoding='utf-8',newline='\n')
    env=os.environ.copy()
    paths=[str(build),str(PROJECT/'.lake/build/lib/lean')]
    if env.get('LEAN_PATH'):paths+=env['LEAN_PATH'].split(os.pathsep)
    packages=PROJECT/'.lake/packages'
    if packages.is_dir():paths.extend(str(p/'.lake/build/lib/lean') for p in packages.iterdir() if p.is_dir())
    env['LEAN_PATH']=os.pathsep.join(paths)
    commands=[(HERE/'OperatorCoefficients.lean',HERE,build/'OperatorCoefficients.olean'),
              (source,build,build/'VerifiedH1Interface.olean')]
    for path,root,obj in commands:
        if path!=source and obj.exists() and obj.stat().st_mtime>=path.stat().st_mtime:continue
        subprocess.run([args.lean,'-R',str(root),'-o',str(obj),str(path)],cwd=root,env=env,check=True)


if __name__=='__main__':main()
