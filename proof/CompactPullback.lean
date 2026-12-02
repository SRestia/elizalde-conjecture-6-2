import PackedHermiteCurve
import MixedCharacter
import ElementaryTrace

noncomputable section
namespace Elizalde.CompactPullback
open Elizalde.RawCharacters Elizalde.MixedCharacter Elizalde.PackedHermite Elizalde.Elementary
variable {K : Type} [Field K]

theorem curve_poles (u c z : K) : curveR u (c+1) z = poles u c z := by
  simp only [curveR, poles,add_sub_cancel_right]
  ring

private theorem const_scale (D : Derivation ℤ K K) (s z a x : K) (ha : D a=0) :
    operatorApply D s z (a*x)=a*operatorApply D s z x := by
  have hx (v : K) : D (a*v)=a*D v := by simp [D.leibniz,ha]
  simp only [operatorApply,hx]
  ring

variable [CharZero K]

theorem mixed_of_exact (c z w a b : K) (D W : Derivation ℤ K K)
    (dc : D c=0) (dw : D w=0) (wc : W c=0) (ww : W w=1)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0)
    (he : let u := w*(1-w)
          let y := (1-2*w)*a*b
          ∃ G, W u * operatorApply D (c+1) z
            ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*curveR u (c+1) z*y)) = W G) :
    ∃ G, operatorApply D (c+1) z (mixedValue c (2*z) w a b/(4*z))=W G := by
  let u := w*(1-w)
  let y := (1-2*w)*a*b
  let J := 1-2*w
  let Ω := (1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*poles u c z*y)
  let m := -c*(c+1)/4
  have d2 : D (2:K)=0 := D.map_natCast 2
  have d4 : D (4:K)=0 := D.map_natCast 4
  have w4 : W (4:K)=0 := W.map_natCast 4
  have dJ : D J=0 := by simp [J,D.leibniz,dw,d2]
  have wU : W u=J := by simp [u,J,W.leibniz,ww]; ring
  obtain ⟨g,hg⟩ := he
  rw [curve_poles] at hg
  change W u * operatorApply D (c+1) z Ω=W g at hg
  rw [wU] at hg
  have dm : D m=0 := by simp [m,D.leibniz_div,D.leibniz,dc,d4]
  have wm : W m=0 := by simp [m,W.leibniz_div,W.leibniz,wc,w4]
  have hmix : mixedValue c (2*z) w a b/(4*z)=m*(J*Ω) := by
    have hval := mixed_pullback c z w a b ha hb hz hd hA hB hw hv hp hq
    change mixedValue c (2*z) w a b= -z*c*(c+1)*J*Ω at hval
    rw [hval]
    dsimp only [m]
    field_simp
  refine ⟨m*g,?_⟩
  rw [hmix,const_scale _ _ _ _ _ dm,const_scale _ _ _ _ _ dJ,hg]
  simp [W.leibniz,wm]

end Elizalde.CompactPullback
