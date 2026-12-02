import SeriesDerivation
import FormalContour

/-! Coefficient derivations on Laurent series commute with the residue in
the Laurent coordinate. The external parameter can itself have poles. -/

noncomputable section
namespace Elizalde.ContourDerivation

open Elizalde.SeriesDerivation Elizalde.FormalContour
open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] [Algebra ℚ K]

def laurentCoeffs (E : Derivation ℚ K K) :=
  extendFraction (LaurentSeries K) (liftCoeffs E)

theorem laurentCoeffs_regular (E : Derivation ℚ K K) (g : PowerSeries K) :
    laurentCoeffs E (g : LaurentSeries K) = (liftCoeffs E g : PowerSeries K) := by
  exact extendFraction_apply (LaurentSeries K) (liftCoeffs E) g

private theorem diff_zpow_zero {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (x : L) (hx : D x=0) (k : ℤ) : D (x^k)=0 := by
  simp [D.leibniz_zpow,hx]

theorem laurentCoeffs_single (E : Derivation ℚ K K) (k : ℤ) :
    laurentCoeffs E (single k 1)=0 := by
  rw [RatFunc.single_zpow]
  apply diff_zpow_zero
  rw [← PowerSeries.coe_X,laurentCoeffs_regular,liftCoeffs_X,PowerSeries.coe_zero]

private theorem coeff_regular (E : Derivation ℚ K K) (g : PowerSeries K) (i : ℤ) :
    ((liftCoeffs E g : PowerSeries K) : LaurentSeries K).coeff i = E ((g : LaurentSeries K).coeff i) := by
  simp only [PowerSeries.coeff_coe, coeff_liftCoeffs]
  split <;> simp

private theorem diff_product {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (v g : L) (h : D v=0) : D (v*g)=v*D g := by
  simp [D.leibniz,h]

theorem coeff_laurentCoeffs (E : Derivation ℚ K K) (f : LaurentSeries K) (i : ℤ) :
    (laurentCoeffs E f).coeff i = E (f.coeff i) := by
  obtain ⟨n,g,rfl⟩ : ∃ (n : ℤ) (g : PowerSeries K), f = single n 1 * (g : LaurentSeries K) :=
    ⟨f.order,f.powerSeriesPart,f.single_order_mul_powerSeriesPart.symm⟩
  rw [diff_product _ _ _ (laurentCoeffs_single E n), laurentCoeffs_regular,
    coeff_single_mul,coeff_single_mul,one_mul,one_mul,coeff_regular]

theorem residue_laurentCoeffs (E : Derivation ℚ K K) (f : LaurentSeries K) :
    residue (laurentCoeffs E f) = E (residue f) := coeff_laurentCoeffs E f (-1)

theorem integrate_liftCoeffs (E : Derivation ℚ K K) (F : PowerSeries (LaurentSeries K)) :
    integrate (liftCoeffs (laurentCoeffs E) F) = liftCoeffs E (integrate F) := by
  ext n
  simp only [integrate,PowerSeries.coeff_mk,coeff_liftCoeffs,residue_laurentCoeffs]

/-- Apply the inner residue to every integer-indexed coefficient of an
outer Laurent series. -/
def integrateLaurent (F : LaurentSeries (LaurentSeries K)) : LaurentSeries K := F.map (residue (K := K))

omit [Algebra ℚ K] in
theorem coeff_integrateLaurent (F : LaurentSeries (LaurentSeries K)) (i : ℤ) :
    (integrateLaurent F).coeff i = residue (F.coeff i) := rfl

omit [Algebra ℚ K] in
theorem integrateLaurent_regular (F : PowerSeries (LaurentSeries K)) :
    integrateLaurent (F : LaurentSeries (LaurentSeries K)) = (integrate F : PowerSeries K) := by
  ext i
  simp only [coeff_integrateLaurent,PowerSeries.coeff_coe,integrate,PowerSeries.coeff_mk]
  split <;> simp

theorem integrateLaurent_laurentCoeffs (E : Derivation ℚ K K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (laurentCoeffs (laurentCoeffs E) F) = laurentCoeffs E (integrateLaurent F) := by
  ext i
  simp only [coeff_integrateLaurent, coeff_laurentCoeffs, residue_laurentCoeffs]

end Elizalde.ContourDerivation
