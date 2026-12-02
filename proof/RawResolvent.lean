import Resolvent
import RawCharacters

/-! The determinant of the half-line Green functions in original coordinates. -/
namespace Elizalde.RawResolvent
open Elizalde.Resolvent Elizalde.RawCharacters
variable {L : Type*} [Field L]

private theorem ret_value (z c w r a : L) (hs : c+1≠0) (ha : a=w-2*z*r) (n : ℕ) :
    ret z (c+1) w r n = (c+1)*(r^n/(a-c*(1-w))) := by
  let d := w-shift (c+1)-2*z/(c+1)*r
  have he : (c+1)*d = a-c*(1-w) := by
    rw [ha]
    unfold d shift
    field_simp
    ring
  change r^n/d = _
  calc
    _ = ((c+1)*r^n)/((c+1)*d) := (mul_div_mul_left _ _ hs).symm
    _ = _ := by rw [he,mul_div_assoc]

private theorem free_value (z c w r a : L) (hs : c+1≠0) (ha : a=w-2*z*r) (n : ℕ) :
    free z (c+1) w r n = (1+c*(1-2*z)*(r^n/(a-c*(1-w))))/(w-2*z) := by
  unfold free
  rw [ret_value z c w r a hs ha]
  have hshift : shift (c+1)*(c+1) = c := by unfold shift; field_simp; ring
  congr 2
  linear_combination (norm := ring_nf) (1-2*z)*(r^n/(a-c*(1-w)))*hshift

theorem determinant (z c w r u a b : L) (hs : c+1≠0) (hh : 2*z≠0)
    (ha : a=w-2*z*r) (hb : b=(1-w)-2*z*u) :
    (c+1)⁻¹*(free z (c+1) w r 1 * ret z (c+1) (1-w) u 0 -
      ret z (c+1) w r 1 * free z (c+1) (1-w) u 0) = original c (2*z) w a b := by
  rw [free_value z c w r a hs ha, ret_value z c w r a hs ha,
    ret_value z c (1-w) u b hs hb, free_value z c (1-w) u b hs hb]
  simp only [pow_zero,pow_one,sub_sub_cancel]
  have hr : (w-a)/(2*z) = r := (div_eq_iff hh).mpr (by rw [ha]; ring)
  simp only [original,hr]
  rw [show ∀ a f g j k : L, a⁻¹*(f*(a*g)-a*j*k)=(a⁻¹*a)*(f*g-j*k) from
    fun a f g j k => by ring,inv_mul_cancel₀ hs,one_mul]

end Elizalde.RawResolvent
