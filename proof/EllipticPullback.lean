import EllipticCertificate
import EllipticField
import MixedCharacter
import ElementaryTrace

/-! The physical mixed character, including its normalization and the
Jacobian of u=w(1-w), is a relative exact form after applying the operator. -/
noncomputable section
namespace Elizalde.EllipticIntegral
open Elizalde.EllipticField Elizalde.EllipticIdentities Elizalde.EllipticHornerDeriv
open Elizalde.EllipticHermite Elizalde.EllipticData Elizalde.Elementary
open Elizalde.MixedCharacter Elizalde.RawCharacters Elizalde.EllipticGrid

variable {K : Type*} [Field K]

private theorem horner_map_h {A : Type*} (f : A → K) (x : K) (ls : List A) :
    h x (ls.map f) = horner f x ls := by
  induction ls with
  | nil => rfl
  | cons a t ih => simp [h, horner, ih]

private theorem trim_plane (s z : K) (op : Elementary.Square) :
    plane s z (trimOperator op)=plane s z op := by
  unfold plane
  induction op with
  | nil => rfl
  | cons a t ih =>
    cases ht : trimOperator t with
    | nil =>
      simp [ht,horner] at ih
      simp only [intPoly] at ih
      cases a <;> simp [trimOperator,ht,horner,←ih,intPoly]
    | cons b r =>
      simp only [trimOperator,ht,horner]
      simp only [ht,horner] at ih
      rw [ih]

theorem opEntry_plane (u s z : K) (op : Elementary.Square) : opEntry u s z op=plane s z op := by
  rw [opEntry,entry,table_i]
  simp only [vals,List.map_cons,List.map_nil,h,mul_zero,add_zero,horner_map_h]
  exact trim_plane s z op

private theorem six_sum (a b c d e f x : K) (D : K → K) :
    (∑ i ∈ Finset.range 6, six a b c d e f i * D^[i] x) =
      a*x+b*D x+c*D (D x)+d*D (D (D x))+e*D (D (D (D x)))+f*D (D (D (D (D x)))) := by
  simp [Finset.sum_range_succ,six,Function.iterate_succ_apply']

open Elizalde.EllipticExpr

local instance (n : Nat) : OfNat E n := ⟨E.const n⟩
local instance : Add E := ⟨E.add⟩
local instance : Sub E := ⟨E.sub⟩
local instance : Mul E := ⟨E.mul⟩
local instance : Pow E Nat := ⟨E.pow⟩

private theorem ia (a b : E) (u s z : K) :
    (a+b).interpret u s z = a.interpret u s z+b.interpret u s z := rfl
private theorem im (a b : E) (u s z : K) :
    (a*b).interpret u s z = a.interpret u s z*b.interpret u s z := rfl
private theorem isub (a b : E) (u s z : K) :
    (a-b).interpret u s z = a.interpret u s z-b.interpret u s z := rfl
private theorem ip (a : E) (n : ℕ) (u s z : K) :
    (a^n).interpret u s z = a.interpret u s z^n := rfl
private theorem ic (n : Nat) (u s z : K) :
    (OfNat.ofNat n : E).interpret u s z = (n : K) := Int.cast_natCast _

theorem model_r_eq (u c z : K) : model.r.interpret u (c+1) z = poles u c z := by
  simp [model,ia,isub,ip,E.interpret,poles]

theorem model_v_eq (u c z : K) : model.v.interpret u (c+1) z = discr u z := by
  simp [model,isub,im,ip,E.interpret,discr]

private theorem operator_const (D : Derivation ℤ K K) (s z a x : K) (ha : D a=0) :
    operatorApply D s z (a*x)=a*operatorApply D s z x := by
  have hx (v : K) : D (a*v)=a*D v := by simp [D.leibniz,ha]
  simp only [operatorApply,hx]
  ring

variable [CharZero K]

/-- The primitive exists in the actual field. The hypotheses refer only
to the original marking, coordinates, and the two physical branches. -/
theorem mixed_exact (c z w a b : K) (D W : Derivation ℤ K K)
    (dc : D c=0) (dz : D z=1) (dw : D w=0) (wc : W c=0) (wz : W z=0) (ww : W w=1)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0) :
    ∃ G, operatorApply D (c+1) z (mixedValue c (2*z) w a b/(4*z))=W G := by
  let u := w*(1-w)
  let y := (1-2*w)*a*b
  let J := 1-2*w
  let r := poles u c z
  let Ω := (1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*r*y)
  let g := entry u (c+1) z witness /(z^6*r^5*(y^2)^4*y)
  let m := -c*(c+1)/4
  have d2 : D (2:K)=0 := D.map_natCast 2
  have d4 : D (4:K)=0 := D.map_natCast 4
  have w4 : W (4:K)=0 := W.map_natCast 4
  have dJ : D J=0 := by simp [J,D.leibniz,dw,d2]
  have dU : D u=0 := by simp [u,D.leibniz,dw]
  have wU : W u=J := by simp [u,J,W.leibniz,ww]; ring
  have h2 : W u≠0 := wU ▸ hd
  have hy : y≠0 := mul_ne_zero (mul_ne_zero hd hA) hB
  have hr : model.r.interpret u (c+1) z ≠ 0 := by
    rw [model_r_eq,poles_product]; exact mul_ne_zero hp hq
  have hcurve : model.v.interpret u (c+1) z=y^2 := by
    rw [model_v_eq]; exact discriminant_pullback w z a b ha hb
  have e := pulled_back_of_certificate u (c+1) z y D W dU (by simp [dc]) dz h2
    (by simp [wc]) wz hz hy hr hcurve
    (fun v hv => elliptic_certificate v hv u (c+1) z)
  simp only [wU,opEntry_plane,six_sum,model_r_eq,base] at e
  change J*operatorApply D (c+1) z Ω=W g at e
  have dm : D m=0 := by simp [m,D.leibniz_div,D.leibniz,dc,d4]
  have wm : W m=0 := by simp [m,W.leibniz_div,W.leibniz,wc,w4]
  have hmix : mixedValue c (2*z) w a b/(4*z)=m*(J*Ω) := by
    have hval := mixed_pullback c z w a b ha hb hz hd hA hB hw hv hp hq
    change mixedValue c (2*z) w a b= -z*c*(c+1)*J*Ω at hval
    rw [hval]
    dsimp only [m]
    field_simp
  refine ⟨m*g,?_⟩
  rw [hmix,operator_const _ _ _ _ _ dm,operator_const _ _ _ _ _ dJ,e]
  simp [W.leibniz,wm]

end Elizalde.EllipticIntegral
