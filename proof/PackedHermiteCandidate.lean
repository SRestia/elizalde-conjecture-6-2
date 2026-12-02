import EllipticData
import PackedHermiteZero
import PackedHermiteImage

namespace Elizalde.PackedHermite
open Elizalde.EllipticData Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def markBase : Nat := Nat.shiftLeft 1 511
private def timeBase : Nat := Nat.shiftLeft 1 68832

private theorem candidate_bounds :
    (runFull major 1 1 operator).all (· < markBase) = true ∧
    (runFull major markBase 1 operator).all (· < timeBase) = true := by decide +kernel

private theorem candidate_zero :
    (runFull signed (markBase:Int) (timeBase:Int) operator).all (· == 0) = true := by decide +kernel

theorem operator_remainder_zero {K : Type} [CommRing K] (s z : K) :
    ∀ v ∈ runFull (inRing K) s z operator, v = 0 :=
  universal_remainder operator markBase timeBase candidate_bounds.1 candidate_bounds.2
    candidate_zero s z

theorem operator_polynomial_primitive {K : Type} [Field K] [CharZero K] (s z : K)
    (hs : 1-(s-1)^2 ≠ 0) :
    ∃ b : K[X], polynomial (build scalar s z operator).a * derivative b +
      polynomial (build scalar s z operator).g * b = polynomial (build scalar s z operator).h := by
  apply polynomial_primitive s z operator _ (operator_remainder_zero s z)
  change (build (inRing K) s z operator).lead ≠ 0
  rw [leading_formula]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)

end Elizalde.PackedHermite
#print axioms Elizalde.PackedHermite.operator_polynomial_primitive
