import CompactPullback
import PackedEllipticPhysical

noncomputable section
namespace Elizalde.EllipticIntegral
open Elizalde.RawCharacters Elizalde.MixedCharacter Elizalde.PackedHermite Elizalde.Elementary
variable {K : Type} [Field K] [CharZero K]

theorem mixed_exact (c z w a b : K) (D W : Derivation ℤ K K)
    (dc : D c=0) (dz : D z=1) (dw : D w=0) (wc : W c=0) (wz : W z=0) (ww : W w=1)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0)
    (hc : 1-c^2≠0) :
    ∃ G, operatorApply D (c+1) z (mixedValue c (2*z) w a b/(4*z))=W G := by
  apply CompactPullback.mixed_of_exact c z w a b D W dc dw wc ww ha hb hz hd hA hB hw hv hp hq
  let u := w*(1-w)
  let y := (1-2*w)*a*b
  have dU : D u=0 := by simp [u,D.leibniz,dw]
  have wU : W u=1-2*w := by simp [u,W.leibniz,ww]; ring
  have hr : curveR u (c+1) z ≠ 0 := by
    rw [CompactPullback.curve_poles,poles_product]; exact mul_ne_zero hp hq
  exact packed_pulled_back u (c+1) z y D W dU (by simp [dc]) dz (wU ▸ hd)
    (by simp [wc]) wz hz (mul_ne_zero (mul_ne_zero hd hA) hB) hr
    (discriminant_pullback w z a b ha hb) (by simpa only [add_sub_cancel_right] using hc)

end Elizalde.EllipticIntegral
