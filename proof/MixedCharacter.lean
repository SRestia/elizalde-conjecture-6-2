import RawCharacters

noncomputable section
namespace Elizalde.MixedCharacter
open Elizalde.RawCharacters

variable {K : Type*} [Field K]

def discr (u z : K) := (1-4*u)*((u+4*z^2)^2-4*z^2)

def poles (u c z : K) :=
  let a := 1-c^2
  let b := 2*c^2
  let e := -c^2-4*z^2
  a^2*u^2 + (a*b-2*a*e+b^2)*u + e*(a+b+e)

theorem poles_product (w c z : K) : poles (w*(1-w)) c z =
    p c (2*z) w * p c (2*z) (1-w) := by
  unfold poles p
  ring

theorem discriminant_pullback (w z a b : K)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2) :
    discr (w*(1-w)) z = ((1-2*w)*a*b)^2 := by
  rw [mul_pow, mul_pow, ha, hb]
  unfold discr
  ring

/-- Substitution u=w(1-w), Y=(1-2w)AB. The factor 1-2w is du/dw. -/
theorem mixed_pullback (c z w a b : K)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0) :
    let u := w*(1-w)
    let y := (1-2*w)*a*b
    mixedValue c (2*z) w a b = -z*c*(c+1)*(1-2*w) *
      ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*poles u c z*y)) := by
  dsimp only
  rw [poles_product]
  unfold mixedValue mixedNum
  have he : (a*b)^2 = ((w-2*z)*(1-w-2*z))*((w+2*z)*(1-w+2*z)) := by
    rw [mul_pow, ha,hb]; ring
  have hprod : (a*b)/((w-2*z)*(1-w-2*z)) = ((w+2*z)*(1-w+2*z))/(a*b) := by
    apply (div_eq_div_iff (mul_ne_zero hw hv) (mul_ne_zero hA hB)).2
    linear_combination he
  rw [show 1-4*(w*(1-w)) = (1-2*w)^2 by ring,
    show w*(1-w)+2*z+4*z^2=(w+2*z)*(1-w+2*z) by ring]
  let n := -c*(1-2*z)*(c+1)*(1-2*w)^2
  calc
    _ = n*((a*b)/((w-2*z)*(1-w-2*z)))/(p c (2*z) w*p c (2*z) (1-w)) := by
      dsimp only [n]
      field_simp [hw,hv,hp,hq]
      ring
    _ = _ := by
      rw [hprod]
      dsimp only [n]
      field_simp [hz,hd,hA,hB,hp,hq]

end Elizalde.MixedCharacter
