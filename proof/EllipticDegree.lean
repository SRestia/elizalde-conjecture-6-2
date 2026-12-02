import EllipticAtomDegrees

namespace Elizalde.EllipticIdentities
open Elizalde.EllipticExpr Elizalde.EllipticData
set_option maxRecDepth 100000
set_option maxHeartbeats 0

local instance (n : Nat) : OfNat E n := ⟨E.const n⟩
local instance : Add E := ⟨E.add⟩
local instance : Sub E := ⟨E.sub⟩
local instance : Mul E := ⟨E.mul⟩
local instance : Pow E Nat := ⟨E.pow⟩
private theorem degadd (a b : E) (i : Axis) : (a+b).degree i = max (a.degree i) (b.degree i) := rfl
private theorem degsub (a b : E) (i : Axis) : (a-b).degree i = max (a.degree i) (b.degree i) := rfl
private theorem degmul (a b : E) (i : Axis) : (a*b).degree i = a.degree i + b.degree i := rfl
private theorem degpow (a : E) (n : Nat) (i : Axis) : (a^n).degree i = n*a.degree i := rfl
private theorem degnum (n : Nat) (i : Axis) : (OfNat.ofNat n : E).degree i = 0 := rfl
private def assembled (o0 o1 o2 o3 o4 o5 b bu p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4 : E) : List E :=
  let u := E.var .u
  let z := E.var .z
  let q := 2*z*model.r*model.v
  let n := fun (i : Nat) (p d : E) => q*d -
    (E.const (2*(i+1))*model.r*model.v+E.const (2*(i+1))*z*model.rz*model.v+
     E.const (2*i+1)*z*model.r*model.vz)*p
  [p0-(1-2*z)*(1-4*u)*(u+2*z+4*z^2), p1-n 0 p0 d0, p2-n 1 p1 d1,
   p3-n 2 p2 d2, p4-n 3 p3 d3, p5-n 4 p4 d4,
   (((((o0*p0*q+o1*p1)*q+o2*p2)*q+o3*p3)*q+o4*p4)*q+o5*p5)-
    (32*model.r*model.v*bu-(160*model.ru*model.v+144*model.r*model.vu)*b)]

set_option linter.unusedSimpArgs false in
private theorem bound_u (o0 o1 o2 o3 o4 o5 b bu p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4 : E)
    (h_o0 : o0.degree .u = 0)
    (h_o1 : o1.degree .u = 0)
    (h_o2 : o2.degree .u = 0)
    (h_o3 : o3.degree .u = 0)
    (h_o4 : o4.degree .u = 0)
    (h_o5 : o5.degree .u = 0)
    (h_b : b.degree .u = 23)
    (h_bu : bu.degree .u = 22)
    (h_p0 : p0.degree .u = 2)
    (h_p1 : p1.degree .u = 7)
    (h_p2 : p2.degree .u = 12)
    (h_p3 : p3.degree .u = 17)
    (h_p4 : p4.degree .u = 22)
    (h_p5 : p5.degree .u = 27)
    (h_d0 : d0.degree .u = 2)
    (h_d1 : d1.degree .u = 7)
    (h_d2 : d2.degree .u = 12)
    (h_d3 : d3.degree .u = 17)
    (h_d4 : d4.degree .u = 22)
    : ∀ e ∈ assembled o0 o1 o2 o3 o4 o5 b bu p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4, e.degree .u ≤ 27 := by
  simp [assembled, model, degadd, degsub, degmul, degpow, degnum, E.degree, h_o0, h_o1, h_o2, h_o3, h_o4, h_o5, h_b, h_bu, h_p0, h_p1, h_p2, h_p3, h_p4, h_p5, h_d0, h_d1, h_d2, h_d3, h_d4]
set_option linter.unusedSimpArgs false in
private theorem bound_s (o0 o1 o2 o3 o4 o5 b bu p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4 : E)
    (h_o0 : o0.degree .s = 17)
    (h_o1 : o1.degree .s = 18)
    (h_o2 : o2.degree .s = 18)
    (h_o3 : o3.degree .s = 18)
    (h_o4 : o4.degree .s = 18)
    (h_o5 : o5.degree .s = 18)
    (h_b : b.degree .s = 34)
    (h_bu : bu.degree .s = 34)
    (h_p0 : p0.degree .s = 0)
    (h_p1 : p1.degree .s = 4)
    (h_p2 : p2.degree .s = 8)
    (h_p3 : p3.degree .s = 12)
    (h_p4 : p4.degree .s = 16)
    (h_p5 : p5.degree .s = 20)
    (h_d0 : d0.degree .s = 0)
    (h_d1 : d1.degree .s = 4)
    (h_d2 : d2.degree .s = 8)
    (h_d3 : d3.degree .s = 12)
    (h_d4 : d4.degree .s = 16)
    : ∀ e ∈ assembled o0 o1 o2 o3 o4 o5 b bu p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4, e.degree .s ≤ 38 := by
  simp [assembled, model, degadd, degsub, degmul, degpow, degnum, E.degree, h_o0, h_o1, h_o2, h_o3, h_o4, h_o5, h_b, h_bu, h_p0, h_p1, h_p2, h_p3, h_p4, h_p5, h_d0, h_d1, h_d2, h_d3, h_d4]
set_option linter.unusedSimpArgs false in
private theorem bound_z (o0 o1 o2 o3 o4 o5 b bu p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4 : E)
    (h_o0 : o0.degree .z = 18)
    (h_o1 : o1.degree .z = 23)
    (h_o2 : o2.degree .z = 24)
    (h_o3 : o3.degree .z = 25)
    (h_o4 : o4.degree .z = 26)
    (h_o5 : o5.degree .z = 27)
    (h_b : b.degree .z = 62)
    (h_bu : bu.degree .z = 62)
    (h_p0 : p0.degree .z = 3)
    (h_p1 : p1.degree .z = 11)
    (h_p2 : p2.degree .z = 19)
    (h_p3 : p3.degree .z = 27)
    (h_p4 : p4.degree .z = 35)
    (h_p5 : p5.degree .z = 43)
    (h_d0 : d0.degree .z = 2)
    (h_d1 : d1.degree .z = 10)
    (h_d2 : d2.degree .z = 18)
    (h_d3 : d3.degree .z = 26)
    (h_d4 : d4.degree .z = 34)
    : ∀ e ∈ assembled o0 o1 o2 o3 o4 o5 b bu p0 p1 p2 p3 p4 p5 d0 d1 d2 d3 d4, e.degree .z ≤ 70 := by
  simp [assembled, model, degadd, degsub, degmul, degpow, degnum, E.degree, h_o0, h_o1, h_o2, h_o3, h_o4, h_o5, h_b, h_bu, h_p0, h_p1, h_p2, h_p3, h_p4, h_p5, h_d0, h_d1, h_d2, h_d3, h_d4]

theorem degree_box (e : E) (he : e ∈ equations) :
    e.degree .u ≤ 27 ∧ e.degree .s ≤ 38 ∧ e.degree .z ≤ 70 := by
  change e ∈ assembled (table .plain [trimOperator operator_0]) (table .plain [trimOperator operator_1]) (table .plain [trimOperator operator_2]) (table .plain [trimOperator operator_3]) (table .plain [trimOperator operator_4]) (table .plain [trimOperator operator_5]) (table .plain witness) (table .du witness) (table .plain num0) (table .plain num1) (table .plain num2) (table .plain num3) (table .plain num4) (table .plain num5) (table .dz num0) (table .dz num1) (table .dz num2) (table .dz num3) (table .dz num4) at he
  refine ⟨?_, ?_, ?_⟩
  · exact bound_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape_o0_u shape_o1_u shape_o2_u shape_o3_u shape_o4_u shape_o5_u shape_b_u shape_bu_u shape_p0_u shape_p1_u shape_p2_u shape_p3_u shape_p4_u shape_p5_u shape_d0_u shape_d1_u shape_d2_u shape_d3_u shape_d4_u e he
  · exact bound_s _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape_o0_s shape_o1_s shape_o2_s shape_o3_s shape_o4_s shape_o5_s shape_b_s shape_bu_s shape_p0_s shape_p1_s shape_p2_s shape_p3_s shape_p4_s shape_p5_s shape_d0_s shape_d1_s shape_d2_s shape_d3_s shape_d4_s e he
  · exact bound_z _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ shape_o0_z shape_o1_z shape_o2_z shape_o3_z shape_o4_z shape_o5_z shape_b_z shape_bu_z shape_p0_z shape_p1_z shape_p2_z shape_p3_z shape_p4_z shape_p5_z shape_d0_z shape_d1_z shape_d2_z shape_d3_z shape_d4_z e he
end Elizalde.EllipticIdentities
