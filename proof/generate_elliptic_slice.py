"""Generate an independently checkable integer specialization, optionally all its grid rows."""

import argparse
from pathlib import Path

from generate_elliptic_lean import generate


def evaluate(a, s):
    value = 0
    for c in reversed(a):
        value = c+s*value
    return value


def emit(tables, s, target, checks=False, batch=4):
    base = f'EllipticSlice{s}'
    with (target / f'{base}.lean').open('w',encoding='utf-8',newline='\n') as out:
        out.write(f'import EllipticGrid\nnamespace Elizalde.{base}\n'
                  'open Elizalde.EllipticGrid\nset_option maxRecDepth 100000\n'
                  'set_option maxHeartbeats 0\n\n')
        for name,cube in tables:
            for i,block in enumerate(cube):
                row=[evaluate(p,s) for p in block]
                out.write(f'def {name}_{i} : List Int := {row}\n')
            rows=', '.join(f'{name}_{i}' for i in range(len(cube)))
            out.write(f'def {name} : Square := [{rows}]\n\n')
        out.write('def slice : SData := ⟨operator, witness, [num0,num1,num2,num3,num4,num5]⟩\n')
        out.write(f'theorem specialize : specializeS {s} = slice := by decide +kernel\n')
        if checks:
            for z in range(0,71,batch):
                size = min(batch,71-z)
                out.write(f'theorem rows_{z} : checkZBlock slice {s} {z} {size} 28 = true '
                          ':= by decide +kernel\n')
        out.write(f'end Elizalde.{base}\n')


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('target',type=Path)
    ap.add_argument('parameters',nargs='+',type=int)
    ap.add_argument('--checks',action='store_true')
    ap.add_argument('--batch',type=int,default=4)
    args=ap.parse_args()
    args.target.mkdir(parents=True,exist_ok=True)
    tables=generate()
    for s in args.parameters:
        emit(tables,s,args.target,args.checks,args.batch)
