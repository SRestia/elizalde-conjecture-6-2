import ContourPair
import FormalBranch
import KernelConic
import PhysicalPoles
import Mathlib.RingTheory.PowerSeries.Substitution

/-! The local coordinate is w and the outer variable is t. Regular numerators
are arbitrary double formal power series, completed first in t. -/

noncomputable section
namespace Elizalde.MovingPole

open Elizalde.FormalContour HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

def scalar (a : PowerSeries K) : PowerSeries (LaurentSeries K) :=
  PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) a

def regular (h : PowerSeries (PowerSeries K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.map (ofPowerSeries ℤ K) h

def coordinate : PowerSeries (LaurentSeries K) :=
  PowerSeries.C (single (1 : ℤ) (1 : K))

private def back : PowerSeries (LaurentSeries K) :=
  PowerSeries.C Elizalde.ContourPair.wl

private theorem back_coordinate : (back : PowerSeries (LaurentSeries K)) * coordinate = 1 := by
  simp [back, coordinate, ← map_mul, Elizalde.ContourPair.wl]

/-- The coefficient of w^j, still a series in t. -/
def wCoeff (h : PowerSeries (PowerSeries K)) (j : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n => PowerSeries.coeff j (PowerSeries.coeff n h)

/-- Substitute w=rho(t) by its finite coefficient formula. -/
def atPole (h : PowerSeries (PowerSeries K)) (rho : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n+1),
    PowerSeries.coeff n (rho^j * wCoeff h j)

private theorem regular_shift (h : PowerSeries (PowerSeries K)) (j : ℕ) :
    integrate ((back : PowerSeries (LaurentSeries K))^(j+1) * regular h) = wCoeff h j := by
  ext n
  simp only [integrate, wCoeff, back, regular, PowerSeries.coeff_mk, ← map_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  change (_ * _ : LaurentSeries K).coeff (-1) = _
  rw [Elizalde.ContourPair.wl_pow, coeff_single_mul,
    show (-1 : ℤ)-(-(j : ℤ)-1) = j by omega, one_mul]
  exact LaurentSeries.coeff_coe_powerSeries _ _

private theorem regular_term (h : PowerSeries (PowerSeries K)) (rho : PowerSeries K) (j : ℕ) :
    integrate (scalar rho ^ j * (back^(j+1) * regular h)) = rho^j * wCoeff h j := by
  unfold scalar
  rw [← map_pow, integrate_scalar_mul, regular_shift]

private theorem scalar_constant (rho : PowerSeries K) :
    PowerSeries.constantCoeff (scalar rho) = HahnSeries.C (PowerSeries.constantCoeff rho) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scalar, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem denominator_unit (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0) :
    (coordinate - scalar rho) * (coordinate - scalar rho)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simpa only [map_sub, coordinate, PowerSeries.constantCoeff_C, scalar_constant, h0, map_zero, sub_zero] using
    (HahnSeries.single_ne_zero (one_ne_zero : (1 : K) ≠ 0) :
      single (1 : ℤ) (1 : K) ≠ 0)

private theorem kernel_rec (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0) :
    (coordinate-scalar rho)⁻¹ = back + (scalar rho*back)*(coordinate-scalar rho)⁻¹ := by
  have hu := congrArg (fun x : PowerSeries (LaurentSeries K) => back*x) (denominator_unit rho h0)
  change back*((coordinate - scalar rho) * (coordinate-scalar rho)⁻¹) = back*1 at hu
  rw [← mul_assoc, mul_sub, back_coordinate, sub_mul, one_mul, mul_one] at hu
  linear_combination hu

private theorem kernel_expansion (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0)
    (h : PowerSeries (PowerSeries K)) (n : ℕ) :
    regular h * (coordinate-scalar rho)⁻¹ =
      (∑ j ∈ Finset.range n, scalar rho^j * (back^(j+1) * regular h)) +
        (scalar rho)^n * (back^n * regular h * (coordinate-scalar rho)⁻¹) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have hr := congrArg
      (fun x : PowerSeries (LaurentSeries K) => scalar rho ^ n * (back ^ n * regular h * x))
      (kernel_rec rho h0)
    rw [Finset.sum_range_succ]
    calc
      _ = _ := ih
      _ = _ := by
        linear_combination (norm := ring_nf) hr

private theorem tail_zero (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0)
    (v : PowerSeries (LaurentSeries K)) (n : ℕ) :
    PowerSeries.coeff n (scalar rho ^ (n+1) * v) = 0 := by
  have hd : (PowerSeries.X : PowerSeries (LaurentSeries K)) ∣ scalar rho :=
    PowerSeries.X_dvd_iff.mpr (by rw [scalar_constant, h0, map_zero])
  obtain ⟨u, hu⟩ := hd
  rw [hu, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul']
  simp

/-- Formal Cauchy evaluation for a moving simple pole in the w-disc. -/
theorem integrate_div (h : PowerSeries (PowerSeries K)) (rho : PowerSeries K)
    (h0 : PowerSeries.constantCoeff rho = 0) :
    integrate (regular h * (coordinate - scalar rho)⁻¹) = atPole h rho := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk]
  rw [kernel_expansion rho h0 h (n+1)]
  simp only [map_add, map_sum, tail_zero rho h0, add_zero, atPole, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [integrate, PowerSeries.coeff_mk] using
    congrArg (PowerSeries.coeff n) (regular_term h rho j)

/-- A quadratic denominator gives a divided difference. Clearing the
difference makes the identity valid even when the two poles coalesce. -/
theorem integrate_two (h : PowerSeries (PowerSeries K)) (r s : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0) (hs : PowerSeries.constantCoeff s = 0) :
    (r-s) * integrate (regular h * (coordinate-scalar r)⁻¹ * (coordinate-scalar s)⁻¹) =
      atPole h r - atPole h s := by
  have part :
      scalar (r-s) * (regular h * (coordinate-scalar r)⁻¹ * (coordinate-scalar s)⁻¹) =
      regular h * (coordinate-scalar r)⁻¹ - regular h * (coordinate-scalar s)⁻¹ := by
    have hsc : scalar (r-s) = scalar r - scalar s := map_sub _ _ _
    rw [hsc]
    linear_combination (norm := ring_nf)
      regular h * (coordinate-scalar r)⁻¹ * (denominator_unit s hs) -
      regular h * (coordinate-scalar s)⁻¹ * (denominator_unit r hr)
  rw [← integrate_scalar_mul, ← integrate_div h r hr, ← integrate_div h s hs]
  change integrate (scalar (r-s) * _) = _
  rw [part]
  ext n
  simp [integrate]


/-- The original regular local ring, before Laurent expansion in w. -/
abbrev LocalRing (K : Type*) [Field K] := PowerSeries (PowerSeries K)

def liftScalar : PowerSeries K →+* LocalRing K := PowerSeries.map PowerSeries.C
def localW : LocalRing K := PowerSeries.C PowerSeries.X
def poleIdeal (r : PowerSeries K) : Ideal (LocalRing K) :=
  Ideal.span {localW - liftScalar r}

theorem quotient_coordinate (r : PowerSeries K) :
    Ideal.Quotient.mk (poleIdeal r) localW = Ideal.Quotient.mk (poleIdeal r) (liftScalar r) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))

theorem integrate_regular (h : LocalRing K) : integrate (regular h) = 0 := by
  ext n
  simp only [integrate, regular, PowerSeries.coeff_mk, PowerSeries.coeff_map, map_zero]
  exact (PowerSeries.coeff_coe _ (-1)).trans (if_pos (by decide))

private theorem wCoeff_one (j : ℕ) : wCoeff (1 : LocalRing K) j = if j = 0 then 1 else 0 := by
  ext n
  by_cases hn : n = 0 <;> by_cases hj : j = 0 <;>
    simp [wCoeff, PowerSeries.coeff_one, hn, hj]

theorem integrate_kernel (r : PowerSeries K) (hr : PowerSeries.constantCoeff r = 0) :
    integrate ((coordinate-scalar r)⁻¹) = 1 := by
  have h := integrate_div (1 : LocalRing K) r hr
  rw [show regular (1 : LocalRing K) = 1 from map_one _, one_mul] at h
  rw [h]
  ext n
  simp only [atPole, PowerSeries.coeff_mk, wCoeff_one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem regular_lift (a : PowerSeries K) : regular (liftScalar a) = scalar a := by
  ext n
  simp [regular, liftScalar, scalar, PowerSeries.coeff_map, HahnSeries.ofPowerSeries_C]

theorem regular_w : regular (localW : LocalRing K) = coordinate := by
  simp [regular, localW, coordinate, PowerSeries.map_C, HahnSeries.ofPowerSeries_X]

/-- A congruence in the regular local ring is enough to evaluate a residue.
It applies to denominators that are units in both variables. -/
theorem atPole_of_quotient (h : LocalRing K) (r a : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0)
    (he : Ideal.Quotient.mk (poleIdeal r) h = Ideal.Quotient.mk (poleIdeal r) (liftScalar a)) :
    atPole h r = a := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have hd : h = liftScalar a + (localW-liftScalar r)*q := by linear_combination hq
  rw [← integrate_div h r hr, hd]
  have hi : regular (liftScalar a + (localW-liftScalar r)*q) * (coordinate-scalar r)⁻¹ =
      scalar a*(coordinate-scalar r)⁻¹ + regular q := by
    change (PowerSeries.map (ofPowerSeries ℤ K) _)*_ = _
    simp only [map_add, map_sub, map_mul]
    change (regular (liftScalar a) + (regular localW-regular (liftScalar r))*regular q)*_ = _
    rw [regular_lift, regular_lift, regular_w]
    linear_combination regular q * denominator_unit r hr
  rw [hi]
  have ha := integrate_scalar_mul a ((coordinate-scalar r)⁻¹)
  change integrate (scalar a*_) = _ at ha
  have hq0 := integrate_regular q
  rw [integrate_kernel r hr, mul_one] at ha
  ext n
  simpa only [integrate, PowerSeries.coeff_mk, map_add, map_zero, add_zero] using
    congrArg (PowerSeries.coeff n) (congrArg₂ (·+·) ha hq0)

/-- The physical radical is the branch B=1-w at t=0. -/
def physicalB : LocalRing K :=
  1-localW-2*PowerSeries.X*Elizalde.FormalBranch.root (Elizalde.ContourPair.yr : PowerSeries K)

theorem physicalB_sq : (physicalB : LocalRing K)^2 =
    (1-localW)^2-4*(PowerSeries.X : LocalRing K)^2 := by
  let y := (Elizalde.ContourPair.yr : PowerSeries K)
  let u := Elizalde.FormalBranch.root y
  have hy : (1-localW : LocalRing K)*PowerSeries.C y = 1 := by
    change (1-PowerSeries.C PowerSeries.X)*PowerSeries.C y = 1
    rw [← map_one PowerSeries.C, ← map_sub, ← map_mul]
    congr 1
    change (1-PowerSeries.X)*(PowerSeries.invOneSubPow K 1).val = 1
    simpa only [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] using
      (PowerSeries.invOneSubPow K 1).inv_val
  have hu := congrArg (fun x : LocalRing K => (1-localW)*x) (Elizalde.FormalBranch.root_eq y)
  change (1-localW)*u = (1-localW)*(PowerSeries.X*PowerSeries.C y*(1+u^2)) at hu
  rw [show (1-localW)*(PowerSeries.X*PowerSeries.C y*(1+u^2)) =
      (1-localW)*PowerSeries.C y*(PowerSeries.X*(1+u^2)) by ring, hy, one_mul] at hu
  change (1-localW-2*PowerSeries.X*u)^2 = _
  linear_combination -4*PowerSeries.X*hu

theorem lift_X : liftScalar (PowerSeries.X : PowerSeries K) = PowerSeries.X :=
  PowerSeries.map_X _

private theorem lift_cc (a : PowerSeries K) :
    PowerSeries.constantCoeff (liftScalar a) = PowerSeries.C (PowerSeries.constantCoeff a) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftScalar, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

/-- Selects the positive physical square root after substituting the moving
root. No separability or choice of a formal substitution homomorphism is needed. -/
theorem quotient_physicalB [CharZero K] (r b : PowerSeries K)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1) :
    Ideal.Quotient.mk (poleIdeal r) physicalB = Ideal.Quotient.mk (poleIdeal r) (liftScalar b) := by
  let f := Ideal.Quotient.mk (poleIdeal r)
  have hplus : IsUnit (physicalB + liftScalar b) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [physicalB, localW, lift_cc, hb0]
  have hs : (f physicalB)^2 = (f (liftScalar b))^2 := by
    rw [← map_pow, ← map_pow, physicalB_sq, ← map_pow liftScalar, hb]
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_one, lift_X]
    rw [show f localW = f (liftScalar r) from quotient_coordinate r]
  apply (hplus.map f).mul_left_cancel
  change f (physicalB+liftScalar b) * f physicalB = f (physicalB+liftScalar b) * f (liftScalar b)
  rw [map_add]
  linear_combination hs

theorem atPole_physicalB [CharZero K] (r b : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1) :
    atPole physicalB r = b :=
  atPole_of_quotient _ _ _ hr (quotient_physicalB r b hb hb0)

/-- Residue of the repaired conic numerator at either of its two poles:
the other root enters only through Vieta's sum. -/
theorem representative_residue [CharZero K] (c z r s b : K)
    (hvieta : (1-c^2)*(r+s) = -2*c^2) (hp : Elizalde.KernelConic.pole c z r = 0)
    (hb : b^2 = (1-r)^2-4*z^2) (hbn : b ≠ 0)
    (hz : 2*z*(1+c^2) ≠ 0) (hone : 1-2*z ≠ 0)
    (hw : r-2*z ≠ 0) (hv : (1-r)-2*z ≠ 0) (hd : r+c^2*(1-r) ≠ 0) :
    Elizalde.KernelConic.representative c z r / (b*((1-c^2)*(r-s))) =
      b*Elizalde.KernelConic.residueFactor c z r/2 := by
  have hder : (1-c^2)*(r-s) = 2*(r+c^2*(1-r)) := by linear_combination -hvieta
  rw [Elizalde.KernelConic.representative_at_pole c z r hp hz hone hw hv hd, ← hb, hder]
  field_simp

/- The numerator and the unit radical are kept in the regular local ring.
The scalar factor 2z(1+c²)(1−2z) is restored in the Laurent field. -/

def conicNumerator {A : Type*} [CommRing A] (c z w : A) :=
  -((c+1)*(1-2*w)*(1-w)*(1-w+2*z)*((1-c^2)*(w+2*z)+2*c^2))

private theorem map_numerator {A D : Type*} [CommRing A] [CommRing D]
    (f : A →+* D) (c z w : A) :
    f (conicNumerator c z w) = conicNumerator (f c) (f z) (f w) := by
  simp only [conicNumerator, map_neg, map_mul, map_add, map_sub, map_one, map_ofNat, map_pow]

theorem physicalB_unit : IsUnit (physicalB : LocalRing K) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [physicalB, localW]

/-- The regular numerator after clearing the scalar factors of the conic term. -/
def conicRegular (c : PowerSeries K) : LocalRing K :=
  conicNumerator (liftScalar c) PowerSeries.X localW * (physicalB_unit (K := K)).unit.inv

theorem atPole_conicRegular [CharZero K] (c r b : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1) :
    atPole (conicRegular c) r = conicNumerator c PowerSeries.X r * b⁻¹ := by
  apply atPole_of_quotient _ _ _ hr
  let f := Ideal.Quotient.mk (poleIdeal r)
  have hw : f localW = f (liftScalar r) := quotient_coordinate _
  have hB : f physicalB = f (liftScalar b) := quotient_physicalB r b hb hb0
  have hu : (physicalB : LocalRing K)*physicalB_unit.unit.inv = 1 := by
    simpa only [IsUnit.unit_spec] using (physicalB_unit (K := K)).unit.val_inv
  have hbunit : b*b⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hb0])
  have hi : f (physicalB_unit (K := K)).unit.inv = f (liftScalar b⁻¹) := by
    apply (physicalB_unit.map f).mul_left_cancel
    rw [← map_mul, hu, map_one, hB, ← map_mul f, ← map_mul liftScalar, hbunit, map_one, map_one]
  change f (conicRegular c) = f (liftScalar _)
  simp only [conicRegular, map_mul, map_numerator, lift_X, hw, hi]

/-- The actual two evaluations of the physical conic term, with neither
root difference nor the scalar 2t inverted in the power series ring. -/
theorem integrate_conicRegular [CharZero K] (c r s b d : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0) (hs : PowerSeries.constantCoeff s = 0)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1)
    (hd : d^2 = (1-s)^2-4*PowerSeries.X^2) (hd0 : PowerSeries.constantCoeff d = 1) :
    (r-s)*integrate (regular (conicRegular c)*(coordinate-scalar r)⁻¹*(coordinate-scalar s)⁻¹) =
      conicNumerator c PowerSeries.X r*b⁻¹ - conicNumerator c PowerSeries.X s*d⁻¹ := by
  rw [integrate_two _ _ _ hr hs, atPole_conicRegular c r b hr hb hb0,
    atPole_conicRegular c s d hs hd hd0]

open Elizalde.PhysicalPoles in
/-- Both physical residues after c=tq, z=t. All displayed power series
are defined, including at coalescing directions. -/
theorem physical_conic_evaluation [CharZero K] (q y : K) :
    (root q y-root q (-y))*integrate (regular (conicRegular (weight q))*
      (coordinate-scalar (root q y))⁻¹*(coordinate-scalar (root q (-y)))⁻¹) =
    conicNumerator (weight q) PowerSeries.X (root q y)*(beta q y)⁻¹ -
      conicNumerator (weight q) PowerSeries.X (root q (-y))*(beta q (-y))⁻¹ :=
  integrate_conicRegular _ _ _ _ _ (root_cc _ _) (root_cc _ _)
    (beta_sq _ _) (beta_cc _ _) (beta_sq _ _) (beta_cc _ _)

end Elizalde.MovingPole

namespace Elizalde.MovingPole

open Elizalde.PhysicalPoles Elizalde.FormalContour HahnSeries
open scoped LaurentSeries PowerSeries
variable {K : Type*} [Field K] [CharZero K]

private local instance : CharZero (LaurentSeries K) where
  cast_injective a b h := by
    apply Nat.cast_injective (R := K)
    apply HahnSeries.C_injective (Γ := ℤ)
    simpa only [map_natCast] using h

/-- The scalar originally cleared from the numerator. -/
def conicScale (c z : K) := 2*z*(1+c^2)*(1-2*z)

private theorem conicNumerator_value (c z r s b : K)
    (hvieta : (1-c^2)*(r+s) = -2*c^2) (hp : Elizalde.KernelConic.pole c z r = 0)
    (hb : b^2 = (1-r)^2-4*z^2) (hbn : b ≠ 0)
    (hz : 2*z*(1+c^2) ≠ 0) (hone : 1-2*z ≠ 0)
    (hw : r-2*z ≠ 0) (hv : (1-r)-2*z ≠ 0) (hd : r+c^2*(1-r) ≠ 0) :
    conicNumerator c z r/b =
      conicScale c z*((1-c^2)*(r-s))*(b*Elizalde.KernelConic.residueFactor c z r/2) := by
  have hrep := representative_residue c z r s b hvieta hp hb hbn hz hone hw hv hd
  change (conicNumerator c z r/conicScale c z)/(b*((1-c^2)*(r-s))) = _ at hrep
  have hder : (1-c^2)*(r-s) = 2*(r+c^2*(1-r)) := by linear_combination -hvieta
  have hsep : (1-c^2)*(r-s) ≠ 0 := hder ▸ mul_ne_zero (by norm_num) hd
  have hsc : conicScale c z ≠ 0 := mul_ne_zero hz hone
  rw [← hrep]
  field_simp
  rw [mul_assoc, mul_div_cancel_right₀ _ hsep]

private theorem physicalNumerator_value (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    let r := e (root q y)
    let s := e (root q (-y))
    let b := e (beta q y)
    e (conicNumerator (weight q) PowerSeries.X (root q y)*(beta q y)⁻¹) =
      conicScale c z*((1-c^2)*(r-s))*(b*Elizalde.KernelConic.residueFactor c z r/2) := by
  dsimp only
  let e := ofPowerSeries ℤ K
  have hinj : Function.Injective e := ofPowerSeries_injective
  have ne {v : PowerSeries K} (h : v≠0) : e v≠0 :=
    fun hh => h (hinj (hh.trans (map_zero e).symm))
  obtain ⟨_, _, hbn, h1, hx, hw, hv, hd⟩ := regularity q y hq hy hy2
  have hone : (1-2*PowerSeries.X : PowerSeries K) ≠ 0 := by
    intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp at h0
  have hbi : e ((beta q y)⁻¹) = (e (beta q y))⁻¹ := by
    have hh := congrArg e (PowerSeries.mul_inv_cancel (beta q y) (by simp [beta_cc]))
    rw [map_mul, map_one] at hh
    exact eq_inv_of_mul_eq_one_right hh
  change e (_*_) = _
  rw [map_mul, map_numerator, hbi, ← div_eq_mul_inv]
  apply conicNumerator_value
  · simpa only [lead, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, map_neg] using
      congrArg e (root_sum q y)
  · simpa only [Elizalde.KernelConic.pole, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg e (root_equation q y hy hy2)
  · simpa only [map_sub, map_pow, map_mul, map_ofNat, map_one] using congrArg e (beta_sq q y)
  · exact ne hbn
  · apply mul_ne_zero (mul_ne_zero (by norm_num) (ne hx))
    simpa only [map_add, map_one, map_pow] using ne h1
  · simpa only [map_sub, map_one, map_mul, map_ofNat] using ne hone
  · simpa only [map_sub, map_mul, map_ofNat] using ne hw
  · simpa only [map_sub, map_one, map_mul, map_ofNat] using ne hv
  · simpa only [map_add, map_sub, map_one, map_mul, map_pow] using ne hd

/-- With the scalars restored in K((t)), the conic contribution equals
half the sum of the two elementary moving-root terms. -/
theorem physical_conic_residue (q y : K) (hq : q≠0) (hy : y≠0)
    (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    let r := root q y
    let s := root q (-y)
    e (integrate (regular (conicRegular (weight q))*(coordinate-scalar r)⁻¹*(coordinate-scalar s)⁻¹)) =
      (conicScale c z*(1-c^2))*
        ((e (beta q y)*Elizalde.KernelConic.residueFactor c z (e r) +
          e (beta q (-y))*Elizalde.KernelConic.residueFactor c z (e s))/2) := by
  let e := ofPowerSeries ℤ K
  have hh := congrArg e (physical_conic_evaluation q y)
  rw [map_mul, map_sub, map_sub, physicalNumerator_value q y hq hy hy2,
    physicalNumerator_value q (-y) hq (neg_ne_zero.mpr hy) (by simpa using hy2), neg_neg] at hh
  have hsep : e (root q y)-e (root q (-y)) ≠ 0 := by
    exact sub_ne_zero.mpr (fun he => branch_distinct q y hy (ofPowerSeries_injective he))
  apply mul_left_cancel₀ hsep
  linear_combination hh

/-- The original, unfactored quadratic p(w), expanded in the physical annulus. -/
def conicQuadratic (q : K) : PowerSeries (LaurentSeries K) :=
  coordinate^2-(scalar (weight q))^2*(1-coordinate)^2-4*(scalar PowerSeries.X)^2

private theorem scalar_factor {R : Type*} [Field R] (p a u v : PowerSeries R)
    (hf : p=a*u*v) (ha : PowerSeries.constantCoeff a ≠ 0)
    (hu : PowerSeries.constantCoeff u ≠ 0) (hv : PowerSeries.constantCoeff v ≠ 0) :
    a*p⁻¹ = u⁻¹*v⁻¹ := by
  have hp : p*p⁻¹=1 := PowerSeries.mul_inv_cancel _ (by
    rw [hf, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero ha hu) hv)
  have e : p*(u⁻¹*v⁻¹)=a := by
    calc
      _ = a*(u*u⁻¹)*(v*v⁻¹) := by rw [hf]; ac_rfl
      _ = a := by rw [PowerSeries.mul_inv_cancel _ hu, PowerSeries.mul_inv_cancel _ hv, mul_one, mul_one]
  calc
    a*p⁻¹ = (p*(u⁻¹*v⁻¹))*p⁻¹ := congrArg (·*p⁻¹) e.symm
    _ = (p*p⁻¹)*(u⁻¹*v⁻¹) := by ac_rfl
    _ = _ := by rw [hp,one_mul]

omit [CharZero K] in
theorem quadratic_factor (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    conicQuadratic q = scalar (lead q)*(coordinate-scalar (root q y))*(coordinate-scalar (root q (-y))) :=
  factor_pole (R := PowerSeries (LaurentSeries K)) (PowerSeries.map HahnSeries.C) q y hy hy2 coordinate

omit [CharZero K] in
theorem quadratic_inverse (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    scalar (lead q)*(conicQuadratic q)⁻¹ =
      (coordinate-scalar (root q y))⁻¹*(coordinate-scalar (root q (-y)))⁻¹ := by
  have hcc (a : PowerSeries K) (ha : PowerSeries.constantCoeff a = 0) :
      PowerSeries.constantCoeff (coordinate-scalar a) ≠ 0 := by
    simp only [map_sub, coordinate, PowerSeries.constantCoeff_C, scalar_constant, ha, map_zero, sub_zero]
    exact HahnSeries.single_ne_zero one_ne_zero
  exact scalar_factor _ _ _ _ (quadratic_factor q y hy hy2)
    (by rw [scalar_constant, lead_cc, map_one]; exact one_ne_zero)
    (hcc _ (root_cc _ _)) (hcc _ (root_cc _ _))

/-- Contour of the original unfactored conic summand. Only its globally
scalar denominator is cleared, so this can be used before or after localization. -/
theorem physical_conic_integral (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    e (integrate (regular (conicRegular (weight q))*(conicQuadratic q)⁻¹)) =
      conicScale c z*((e (beta q y)*Elizalde.KernelConic.residueFactor c z (e (root q y)) +
        e (beta q (-y))*Elizalde.KernelConic.residueFactor c z (e (root q (-y))))/2) := by
  let e := ofPowerSeries ℤ K
  have hlead : e (lead q) ≠ 0 := by
    intro h
    have h0 := ofPowerSeries_injective (h.trans (map_zero e).symm)
    have hc := congrArg PowerSeries.constantCoeff h0
    simp [lead_cc] at hc
  have h := integrate_scalar_mul (lead q) (regular (conicRegular (weight q))*(conicQuadratic q)⁻¹)
  change integrate (scalar (lead q)*(_*_)) = _ at h
  rw [mul_left_comm, quadratic_inverse q y hy hy2, ← mul_assoc] at h
  have hloc := congrArg e h.symm
  rw [map_mul, physical_conic_residue q y hq hy hy2] at hloc
  apply mul_left_cancel₀ hlead
  rw [hloc]
  change _ = e (1-(weight q)^2)*_
  rw [map_sub, map_one, map_pow]
  ring

end Elizalde.MovingPole
