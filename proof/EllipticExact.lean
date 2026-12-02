import EllipticCertificate
import EllipticField

namespace Elizalde.EllipticField
open Elizalde.EllipticIdentities Elizalde.EllipticData Elizalde.EllipticHermite

/-- The actual fifth-order operator applied to the elliptic summand is the
relative derivative of the rational primitive with the stored 23rd-degree numerator. -/
theorem candidate_exact {K : Type*} [Field K] [CharZero K]
    (u s z y : K) (D W : Derivation ℤ K K)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (wu : W u=1) (ws : W s=0) (wz : W z=0)
    (hz : z≠0) (hy : y≠0) (hr : model.r.interpret u s z ≠ 0)
    (yv : model.v.interpret u s z = y^2) :
    (∑ i ∈ Finset.range 6, six (opEntry u s z operator_0) (opEntry u s z operator_1)
      (opEntry u s z operator_2) (opEntry u s z operator_3) (opEntry u s z operator_4)
      (opEntry u s z operator_5) i *
      D^[i] ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/base z (model.r.interpret u s z) y)) =
      W (entry u s z witness /(z^6*(model.r.interpret u s z)^5*(y^2)^4*y)) :=
  actual_equation_of_certificate u s z y D W du ds dz wu ws wz hz hy hr yv
    (fun e he => elliptic_certificate e he u s z)

end Elizalde.EllipticField
#print axioms Elizalde.EllipticField.candidate_exact
