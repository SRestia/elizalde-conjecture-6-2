import EllipticSpecialization
import EllipticField

namespace Elizalde.EllipticField
open Elizalde.EllipticIdentities Elizalde.EllipticData Elizalde.EllipticHermite

theorem mark_three_exact {K : Type*} [Field K] [CharZero K]
    (u z y : K) (D W : Derivation ℤ K K) (du : D u=0) (dz : D z=1)
    (wu : W u=1) (wz : W z=0) (hz : z≠0) (hy : y≠0)
    (hr : model.r.interpret u 3 z ≠ 0) (yv : model.v.interpret u 3 z = y^2) :
    (∑ i ∈ Finset.range 6, six (opEntry u 3 z operator_0) (opEntry u 3 z operator_1)
      (opEntry u 3 z operator_2) (opEntry u 3 z operator_3) (opEntry u 3 z operator_4)
      (opEntry u 3 z operator_5) i *
      D^[i] ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/base z (model.r.interpret u 3 z) y)) =
      W (entry u 3 z witness /(z^6*(model.r.interpret u 3 z)^5*(y^2)^4*y)) :=
  actual_equation_of_certificate u 3 z y D W du (D.map_natCast 3) dz wu (W.map_natCast 3)
    wz hz hy hr yv (fun e he => mark_three e he u z)

end Elizalde.EllipticField
#print axioms Elizalde.EllipticField.mark_three_exact
