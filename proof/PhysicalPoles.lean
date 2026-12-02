import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! The two moving poles after c=tq,z=t, and the physical second radical
at either pole. The coefficient y distinguishes the two roots. -/

noncomputable section
namespace Elizalde.PhysicalPoles
open PowerSeries

variable {K : Type*} [Field K]

def cat (u : PowerSeries K) : PowerSeries K :=
  (map (Nat.castRingHom K) catalanSeries).subst (u^2)

def cut (u : PowerSeries K) : PowerSeries K := 1-2*u^2*cat u

theorem cut_cc (u : PowerSeries K) (hu : constantCoeff u=0) : constantCoeff (cut u)=1 := by
  simp [cut,hu]

theorem cut_sq (u : PowerSeries K) (hu : constantCoeff u=0) : (cut u)^2=1-4*u^2 := by
  have hs : HasSubst (u^2) := HasSubst.of_constantCoeff_zero' (by simp [hu])
  let φ : PowerSeries ℕ →+* PowerSeries K :=
    (substAlgHom (R := K) hs).toRingHom.comp (map (Nat.castRingHom K))
  have he := congrArg φ catalanSeries_sq_mul_X_add_one
  have hx : φ X = u^2 := by
    simp only [φ, RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_substAlgHom, subst_X hs]
  change φ (_^2*X+1) = φ _ at he
  rw [map_add,map_one,map_mul,map_pow,hx] at he
  have hφ : φ catalanSeries=cat u := by
    simp only [φ, cat, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
  rw [hφ] at he
  unfold cut
  linear_combination (norm := ring_nf) 4*u^2*he

def weight (q : K) : PowerSeries K := X*C q
def lead (q : K) : PowerSeries K := 1-(weight q)^2

def slope (q y : K) : PowerSeries K :=
  (C y * cut (X * C (q/y)) - X * (C q)^2) * (lead q)⁻¹

def root (q y : K) : PowerSeries K := X * slope q y
def beta (q y : K) : PowerSeries K :=
  let v := 1-root q y
  v * cut (X*v⁻¹)

theorem root_cc (q y : K) : constantCoeff (root q y) = 0 := by simp [root]
theorem lead_cc (q : K) : constantCoeff (lead q)=1 := by simp [lead,weight]
theorem slope_cc (q y : K) : constantCoeff (slope q y)=y := by
  simp [slope,cut_cc,lead_cc, PowerSeries.constantCoeff_inv]

theorem root_first (q y : K) : PowerSeries.coeff 1 (root q y) = y := by
  change PowerSeries.coeff (0+1) (X*slope q y)=y
  rw [PowerSeries.coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,slope_cc]

theorem beta_cc (q y : K) : constantCoeff (beta q y) = 1 := by simp [beta, root_cc, cut_cc]

theorem beta_sq (q y : K) :
    (beta q y)^2 = (1-root q y)^2 - 4*(X : PowerSeries K)^2 := by
  let v := 1-root q y
  have hv : constantCoeff v ≠ 0 := by simp [v,root_cc]
  have hi : v*v⁻¹=1 := PowerSeries.mul_inv_cancel _ hv
  change (v * cut (X*v⁻¹))^2 = v^2-4*X^2
  rw [mul_pow, cut_sq _ (by simp)]
  linear_combination (norm := ring_nf) -4*X^2*(v*v⁻¹+1)*hi

theorem root_equation (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    (root q y)^2 - (weight q)^2*(1-root q y)^2 - 4*X^2=0 := by
  let a := lead q
  let c := weight q
  let r := root q y
  let b := C y * cut (X*C (q/y))
  have hau : a*a⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simp [a, lead_cc])
  have haa : a=1-c^2 := rfl
  have hr : a*r+c^2=X*b := by
    change a*(X*((b-X*(C q)^2)*a⁻¹))+(X*C q)^2=X*b
    linear_combination (X*(b-X*(C q)^2))*hau
  have cy : (C y : PowerSeries K)^2=(C q)^2+4 := by
    have hh := congrArg (C : K →+* PowerSeries K) hy2
    simpa only [map_pow, map_add, map_ofNat] using hh
  have hc : (C y : PowerSeries K)*C (q/y) = C q := by rw [← map_mul]; congr 1; field_simp
  have hb : (X*b)^2=c^2+4*a*X^2 := by
    dsimp only [b]
    rw [mul_pow, mul_pow, cut_sq _ (by simp), haa]
    change _ = (X*C q)^2+4*(1-(X*C q)^2)*X^2
    linear_combination (norm := ring_nf) X^2*cy - 4*X^4*(C y*C (q/y)+C q)*hc
  have han : a≠0 := by
    intro h
    rw [h,zero_mul] at hau
    exact zero_ne_one hau
  apply (mul_eq_zero.mp ?_).resolve_left han
  change a*(r^2-c^2*(1-r)^2-4*X^2)=0
  rw [haa] at hr hb ⊢
  linear_combination (norm := ring_nf) ((1-c^2)*r+c^2+X*b)*hr + hb
theorem cut_neg (u : PowerSeries K) : cut (-u) = cut u := by simp [cut,cat]

theorem root_sum (q y : K) :
    lead q * (root q y + root q (-y)) = -2*(weight q)^2 := by
  have hau : lead q*(lead q)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simp [lead_cc])
  have hcut : cut (X*C (q/(-y))) = cut ((X:PowerSeries K)*C (q/y)) := by
    rw [div_neg, map_neg, mul_neg, cut_neg]
  simp only [root, slope, map_neg, hcut, weight]
  linear_combination (norm := ring_nf) -(2*X^2*(C q)^2)*hau

theorem root_product (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    lead q * (root q y*root q (-y)) = -(weight q)^2-4*X^2 := by
  have he := root_equation q y hy hy2
  have hs := root_sum q y
  unfold lead at *
  linear_combination (norm := ring_nf) root q y * hs - he

/-- Factorization in any target ring receiving coefficients and time. -/
theorem factor_pole {R : Type*} [CommRing R] (φ : PowerSeries K →+* R)
    (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) (w : R) :
    w^2 - (φ (weight q))^2*(1-w)^2 - 4*(φ X)^2 =
      φ (lead q)*(w-φ (root q y))*(w-φ (root q (-y))) := by
  have hs := congrArg φ (root_sum q y)
  have hp := congrArg φ (root_product q y hy hy2)
  simp only [lead, map_mul, map_add,map_sub,map_pow,map_neg,map_one,map_ofNat] at *
  linear_combination (norm := ring_nf) w*hs - hp

theorem branch_distinct [CharZero K] (q y : K) (hy : y≠0) : root q y ≠ root q (-y) := by
  intro h
  have hh := congrArg (coeff 1) h
  rw [root_first,root_first] at hh
  exact hy (CharZero.eq_neg_self_iff.mp hh)

private theorem cc_nonzero (f : PowerSeries K) (h : constantCoeff f≠0) : f≠0 := by
  intro hf
  exact h (by simp [hf])

/-- All denominators used by the original-coordinate elementary operator,
and the nonzero physical square root, hold for both formal branches. -/
theorem regularity [CharZero K] (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let c := weight q
    let w := root q y
    c≠0 ∧ 1-w≠0 ∧ beta q y≠0 ∧ 1+c^2≠0 ∧ (X:PowerSeries K)≠0 ∧
      w-2*X≠0 ∧ 1-w-2*X≠0 ∧ w+c^2*(1-w)≠0 := by
  dsimp only
  have hw : constantCoeff (root q y)=0 := root_cc q y
  have hc : constantCoeff (weight q)=0 := by simp [weight]
  have hx : (X : PowerSeries K) ≠ 0 := X_ne_zero
  have hq' : C q ≠ (0 : PowerSeries K) := fun h => hq (by simpa using congrArg constantCoeff h)
  have hn : y ≠ 2 := by
    rintro rfl
    have hq2 : q^2=0 := by linear_combination -hy2
    exact (pow_ne_zero 2 hq) hq2
  refine ⟨mul_ne_zero hx hq', cc_nonzero _ (by simp [hw]), cc_nonzero _ (by simp [beta_cc]),
    cc_nonzero _ (by simp [hc]), hx, ?_, cc_nonzero _ (by simp [hw]), ?_⟩
  · have hf : root q y-2*X=X*(slope q y-2) := by unfold root; ring
    rw [hf]
    apply mul_ne_zero hx
    apply cc_nonzero
    rw [map_sub,slope_cc]
    change y-2≠0
    exact sub_ne_zero.mpr hn
  · have hf : root q y+(weight q)^2*(1-root q y) =
        X*(slope q y+X*(C q)^2*(1-root q y)) := by unfold root weight; ring
    rw [hf]
    exact mul_ne_zero hx (cc_nonzero _ (by simp [slope_cc,hy]))
end Elizalde.PhysicalPoles
