"""Generate separate shape checks and an abstract degree composition proof."""
from generate_elliptic_lean import HERE, generate


def hdegree(x, rows):
    if not rows:
        return 0
    value=rows[-1]
    for v in reversed(rows[:-1]):
        value=max(v,x+value)
    return value


def deg(cube,mode,axis):
    outer=[]
    for sq in cube:
        middle=[int(axis=='s')*max(0,len(row)-1) for row in sq]
        outer.append(hdegree(int(axis=='z'),middle[int(mode=='dz'):]))
    return hdegree(int(axis=='u'),outer[int(mode=='du'):])


def main():
    d=dict(generate())
    atoms=[]
    for i,op in enumerate(d['operator']):
        op=[[v for v in row] for row in op]
        for row in op:
            while row and not row[-1]: row.pop()
        while op and not op[-1]: op.pop()
        atoms.append((f'o{i}',f'[trimOperator operator_{i}]','plain',[op]))
    atoms += [(nm,'witness',kind,d['witness']) for nm,kind in [('b','plain'),('bu','du')]]
    for kind,prefix,count in [('plain','p',6),('dz','d',5)]:
        for i in range(count):
            atoms.append((f'{prefix}{i}',f'num{i}',kind,d[f'num{i}']))
    axes=['u','s','z']
    def atom(x):
        return f'(table .{x[2]} {x[1]})'
    header=['namespace Elizalde.EllipticIdentities',
            'open Elizalde.EllipticExpr Elizalde.EllipticData',
            'set_option maxRecDepth 100000','set_option maxHeartbeats 0','']
    rows=['import EllipticIdentities','import EllipticShape','']+header
    for a in atoms:
        for ax in axes:
            rows += [f'theorem shape_{a[0]}_{ax} : {atom(a)}.degree .{ax} = {deg(a[3],a[2],ax)} := by',
                     '  rw [table_degree]', '  decide +kernel']
    rows+=['end Elizalde.EllipticIdentities']
    (HERE/'EllipticAtomDegrees.lean').write_text('\n'.join(rows)+'\n',encoding='utf-8',newline='\n')
    names=' '.join(a[0] for a in atoms)
    rows=['import EllipticAtomDegrees','']+header+[
        'local instance (n : Nat) : OfNat E n := ⟨E.const n⟩',
        'local instance : Add E := ⟨E.add⟩','local instance : Sub E := ⟨E.sub⟩',
        'local instance : Mul E := ⟨E.mul⟩','local instance : Pow E Nat := ⟨E.pow⟩',
        'private theorem degadd (a b : E) (i : Axis) : (a+b).degree i = max (a.degree i) (b.degree i) := rfl',
        'private theorem degsub (a b : E) (i : Axis) : (a-b).degree i = max (a.degree i) (b.degree i) := rfl',
        'private theorem degmul (a b : E) (i : Axis) : (a*b).degree i = a.degree i + b.degree i := rfl',
        'private theorem degpow (a : E) (n : Nat) (i : Axis) : (a^n).degree i = n*a.degree i := rfl',
        'private theorem degnum (n : Nat) (i : Axis) : (OfNat.ofNat n : E).degree i = 0 := rfl',
        'private def assembled ('+names+' : E) : List E :=',
        '  let u := E.var .u','  let z := E.var .z',
        '  let q := 2*z*model.r*model.v',
        '  let n := fun (i : Nat) (p d : E) => q*d -',
        '    (E.const (2*(i+1))*model.r*model.v+E.const (2*(i+1))*z*model.rz*model.v+',
        '     E.const (2*i+1)*z*model.r*model.vz)*p',
        '  [p0-(1-2*z)*(1-4*u)*(u+2*z+4*z^2), p1-n 0 p0 d0, p2-n 1 p1 d1,',
        '   p3-n 2 p2 d2, p4-n 3 p3 d3, p5-n 4 p4 d4,',
        '   (((((o0*p0*q+o1*p1)*q+o2*p2)*q+o3*p3)*q+o4*p4)*q+o5*p5)-',
        '    (32*model.r*model.v*bu-(160*model.ru*model.v+144*model.r*model.vu)*b)]','']
    for ax,limit in zip(axes,[27,38,70]):
        rows+=['set_option linter.unusedSimpArgs false in',
               f'private theorem bound_{ax} ({names} : E)']
        for a in atoms:
            rows.append(f'    (h_{a[0]} : {a[0]}.degree .{ax} = {deg(a[3],a[2],ax)})')
        rows+=[f'    : ∀ e ∈ assembled {names}, e.degree .{ax} ≤ {limit} := by',
               '  simp [assembled, model, degadd, degsub, degmul, degpow, degnum, E.degree, '+', '.join('h_'+a[0] for a in atoms)+']']
    rows+=['','theorem degree_box (e : E) (he : e ∈ equations) :',
           '    e.degree .u ≤ 27 ∧ e.degree .s ≤ 38 ∧ e.degree .z ≤ 70 := by',
           '  change e ∈ assembled '+' '.join(atom(a) for a in atoms)+' at he',
           '  refine ⟨?_, ?_, ?_⟩']
    for ax in axes:
        rows+=['  · exact bound_'+ax+' '+' '.join('_' for _ in atoms)+' '+
               ' '.join('shape_'+a[0]+'_'+ax for a in atoms)+' e he']
    rows+=['end Elizalde.EllipticIdentities']
    (HERE/'EllipticDegree.lean').write_text('\n'.join(rows)+'\n',encoding='utf-8',newline='\n')


if __name__=='__main__':
    main()
