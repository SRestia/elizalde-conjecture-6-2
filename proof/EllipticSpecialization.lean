import EllipticPlane3
import EllipticDegree
import EllipticLift

/-! Two-variable specialization independent of the remaining parameter slices. -/

namespace Elizalde.EllipticIdentities
open Elizalde.EllipticExpr Elizalde.PolynomialGrid

theorem mark_three {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (e : E) (he : e ∈ equations) (u z : K) : e.interpret u 3 z = 0 := by
  obtain ⟨hu,_,hz⟩ := degree_box e he
  apply on_line (f:=fun v => e.interpret v 3 z) ((e.interpret_slice .u 0 3 z).mono hu) _ u
  intro i hi
  apply on_line (f:=fun v => e.interpret (i:K) 3 v) ((e.interpret_slice .z (i:K) 3 0).mono hz) _ z
  intro k hk
  have h := (equations_iff i 3 k).mp (Elizalde.EllipticPlane3.checked i k hi hk) e he
  simpa only [Int.cast_natCast, Int.cast_ofNat, h, Int.cast_zero] using
    (e.interpret_cast (K:=K) (i:Int) 3 (k:Int))

end Elizalde.EllipticIdentities
#print axioms Elizalde.EllipticIdentities.mark_three
