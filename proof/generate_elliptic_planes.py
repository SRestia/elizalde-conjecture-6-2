"""Group the consecutive verified blocks into the one integer-grid hypothesis."""

from pathlib import Path
import argparse


def emit(target, batch=4):
    for s in range(39):
        src = [f'import EllipticSlice{s}', 'import EllipticRows',
               f'namespace Elizalde.EllipticPlane{s}',
               'open Elizalde.EllipticGrid',
               f'theorem checked (i k : Nat) (hi : i ≤ 27) (hk : k ≤ 70) :',
               f'    checkAt i {s} k (specializeZ k (specializeS {s})) = true := by',
               f'  rw [Elizalde.EllipticSlice{s}.specialize]']
        for z in range(0,71,batch):
            size = min(batch,71-z)
            if z+size < 71:
                src.append(f'  by_cases h{z} : k < {z+size}')
                prefix = '  · '
            else:
                prefix='  '
            src.append(prefix+f'exact check_of_block Elizalde.EllipticSlice{s}.rows_{z} k i '
                       '(by omega) (by omega) (by omega)')
        src.append(f'end Elizalde.EllipticPlane{s}')
        write_if_changed(target/f'EllipticPlane{s}.lean','\n'.join(src)+'\n')
    src=[f'import EllipticPlane{s}' for s in range(39)]
    src += ['import EllipticDegree','import EllipticLift','import Mathlib.Algebra.MvPolynomial.Basic',
            'namespace Elizalde.EllipticIdentities',
            'open Elizalde.EllipticGrid Elizalde.EllipticExpr',
            'private theorem closed_grid (i j k : Nat) (hi : i ≤ 27) (hj : j ≤ 38) (hk : k ≤ 70) :',
            '    checkAt i j k (specializeZ k (specializeS j)) = true := by',
            '  interval_cases j']
    src += [f'  · exact Elizalde.EllipticPlane{s}.checked i k hi hk' for s in range(39)]
    src += ['','/-- The seven explicit elliptic identities in every characteristic-zero domain. -/',
            'theorem elliptic_certificate {K : Type*} [CommRing K] [IsDomain K] [CharZero K]',
            '    (e : E) (he : e ∈ equations) (u s z : K) : e.interpret u s z = 0 := by',
            '  obtain ⟨hu,hs,hz⟩ := degree_box e he',
            '  apply E.zero_of_box hu hs hz _ u s z',
            '  intro i j k hi hj hk',
            '  exact (equations_iff i j k).mp (closed_grid i j k hi hj hk) e he',
            '', '/-- Direct polynomial identity over the original three independent indeterminates. -/',
            'theorem polynomial_certificate (e : E) (he : e ∈ equations) :',
            '    e.interpret (MvPolynomial.X (0 : Fin 3)) (MvPolynomial.X 1) (MvPolynomial.X 2) =',
            '      (0 : MvPolynomial (Fin 3) ℤ) := elliptic_certificate e he _ _ _',
            'end Elizalde.EllipticIdentities',
            '#print axioms Elizalde.EllipticIdentities.elliptic_certificate',
            '#print axioms Elizalde.EllipticIdentities.polynomial_certificate']
    write_if_changed(target/'EllipticCertificate.lean','\n'.join(src)+'\n')


def write_if_changed(path,text):
    if not path.exists() or path.read_text(encoding='utf-8') != text:
        path.write_text(text,encoding='utf-8',newline='\n')


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('target',type=Path)
    ap.add_argument('--batch',type=int,default=4)
    a=ap.parse_args()
    a.target.mkdir(parents=True,exist_ok=True)
    emit(a.target,a.batch)
