import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown

/-! Residue identities for a parameter-dependent formal contour. The outer
series variable is the generating-function variable, while the coefficients
are Laurent series in a local coordinate along the contour. -/

noncomputable section
namespace Elizalde.FormalContour

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

def residue : LaurentSeries K →ₗ[K] K := HahnSeries.coeff.linearMap (-1 : ℤ)

theorem residue_exact (f : LaurentSeries K) : residue (LaurentSeries.derivative K f) = 0 := by
  change (LaurentSeries.derivative K f).coeff (-1) = 0
  simp [LaurentSeries.derivative]

/-- The residue of w^(-j-1)/(1-w)^(k+1) is the binomial convolution weight. -/
theorem residue_resolvent (j k : ℕ) :
    residue (single (-(j : ℤ)-1) (1 : K) *
      (((PowerSeries.invOneSubPow K (k+1)).val : PowerSeries K) : LaurentSeries K)) =
      ((j+k).choose j : K) := by
  change (_ * _ : LaurentSeries K).coeff (-1) = _
  rw [coeff_single_mul, show (-1 : ℤ)-(-(j : ℤ)-1) = (j : ℤ) by omega, one_mul,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, Nat.add_comm k j, Nat.choose_symm_add]

def integrate (F : PowerSeries (LaurentSeries K)) : PowerSeries K :=
  PowerSeries.mk fun n => residue (PowerSeries.coeff n F)

def innerDerivative (F : PowerSeries (LaurentSeries K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.mk fun n => LaurentSeries.derivative K (PowerSeries.coeff n F)

theorem integrate_exact (F : PowerSeries (LaurentSeries K)) : integrate (innerDerivative F) = 0 := by
  ext n
  simp only [integrate, innerDerivative, PowerSeries.coeff_mk, residue_exact, map_zero]

theorem integrate_derivative (F : PowerSeries (LaurentSeries K)) :
    integrate (PowerSeries.derivative (LaurentSeries K) F) =
      PowerSeries.derivative K (integrate F) := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk, PowerSeries.coeff_derivative]
  simpa only [Nat.cast_succ, nsmul_eq_mul, mul_comm] using
    (map_nsmul (residue (K := K)) (n+1) (PowerSeries.coeff (n+1) F))

theorem integrate_iterate (i : ℕ) (F : PowerSeries (LaurentSeries K)) :
    integrate ((PowerSeries.derivative (LaurentSeries K))^[i] F) =
      (PowerSeries.derivative K)^[i] (integrate F) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', integrate_derivative, ih]

theorem integrate_scalar_mul (A : PowerSeries K) (F : PowerSeries (LaurentSeries K)) :
    integrate (PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) A * F) = A * integrate F := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_map,
    map_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact HahnSeries.coeff_single_zero_mul

/-- Any telescoping certificate for the integrand gives a differential
equation for its residue, without an analytic limiting argument. -/
theorem annihilates_residue {ι : Type*} (I : Finset ι) (ord : ι → ℕ)
    (A : ι → PowerSeries K) (F G : PowerSeries (LaurentSeries K))
    (cert : (∑ i ∈ I, PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) (A i) *
      (PowerSeries.derivative (LaurentSeries K))^[ord i] F) = innerDerivative G) :
    (∑ i ∈ I, A i * (PowerSeries.derivative K)^[ord i] (integrate F)) = 0 := by
  have h := congrArg integrate cert
  rw [integrate_exact] at h
  have hsum (s : Finset ι) (f : ι → PowerSeries (LaurentSeries K)) :
      integrate (∑ j ∈ s, f j) = ∑ j ∈ s, integrate (f j) := by
    ext n
    simp [integrate]
  rw [hsum I (fun i => PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) (A i) *
    (PowerSeries.derivative (LaurentSeries K))^[ord i] F)] at h
  simpa only [integrate_scalar_mul, integrate_iterate] using h

end Elizalde.FormalContour
