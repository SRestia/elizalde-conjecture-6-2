import PhysicalEuler
import ContourDerivation

/-! The contour residue commutes with differentiation holding the original
marking fixed, on the field of iterated Laurent series. -/

noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.SeriesDerivation Elizalde.PhysicalEuler Elizalde.FormalContour
open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem coeff_seriesEuler (E : Derivation ℚ K K) (g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (seriesEuler E g) = (n:K) * PowerSeries.coeff n g - E (PowerSeries.coeff n g) := by
  change PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative K g - liftCoeffs E g) = _
  rw [map_sub,coeff_liftCoeffs]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,mul_comm]

def laurentEuler (E : Derivation ℚ K K) := extendFraction (LaurentSeries K) (seriesEuler E)

private theorem laurentEuler_regular (E : Derivation ℚ K K) (g : PowerSeries K) :
    laurentEuler E (g : LaurentSeries K) = (seriesEuler E g : PowerSeries K) :=
  extendFraction_apply _ _ _

private theorem diff_zpow_self {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (x : L) (hx : D x=x) (hne:x≠0) (k : ℤ) :
    D (x^k)=(k:L)*x^k := by
  rw [D.leibniz_zpow,hx,smul_eq_mul,zsmul_eq_mul]
  rw [← zpow_add_one₀ hne]
  simp

private theorem laurentEuler_single (E : Derivation ℚ K K) (k : ℤ) :
    laurentEuler E (single k 1) = (k:LaurentSeries K)*(single k 1) := by
  rw [RatFunc.single_zpow]
  apply diff_zpow_self
  · let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
    rw [← PowerSeries.coe_X,laurentEuler_regular,seriesEuler_X]
  · exact single_ne_zero one_ne_zero

private theorem coeff_euler_regular (E : Derivation ℚ K K) (g : PowerSeries K) (i : ℤ) :
    ((seriesEuler E g : PowerSeries K) : LaurentSeries K).coeff i =
      (i:K)*(g:LaurentSeries K).coeff i-E ((g:LaurentSeries K).coeff i) := by
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries, coeff_seriesEuler, Int.cast_natCast]
  | negSucc n => simp [PowerSeries.coeff_coe]

omit [Algebra ℚ K] in
private theorem coeff_int_mul (k : ℤ) (g : LaurentSeries K) (i : ℤ) :
    ((k:LaurentSeries K)*g).coeff i=(k:K)*g.coeff i := by
  rw [← map_intCast (HahnSeries.C : K →+* LaurentSeries K) k]
  exact HahnSeries.coeff_single_zero_mul

private theorem diff_product_full {L : Type*} [Field L] [Algebra ℚ L] (D : Derivation ℚ L L) (a b : L) :
    D (a*b)=a*D b+D a*b := by simp [D.leibniz,mul_comm]

theorem coeff_laurentEuler (E : Derivation ℚ K K) (g : LaurentSeries K) (i : ℤ) :
    (laurentEuler E g).coeff i = (i:K)*g.coeff i - E (g.coeff i) := by
  obtain ⟨k,p,rfl⟩ : ∃ (k : ℤ) (p : PowerSeries K), g = single k 1 * (p : LaurentSeries K) :=
    ⟨g.order,g.powerSeriesPart,g.single_order_mul_powerSeriesPart.symm⟩
  rw [diff_product_full,laurentEuler_single,laurentEuler_regular,mul_assoc,coeff_add,coeff_int_mul]
  simp only [coeff_single_mul,one_mul,coeff_euler_regular,Int.cast_sub]
  ring

private theorem scaledExtension {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (a g : L) : (a • D) g=a * D g := rfl

omit [Algebra ℚ K] in
private theorem time_inv : (embedding (PowerSeries.X : PowerSeries K))⁻¹ = single (-1) 1 := by
  change ((PowerSeries.X : PowerSeries K) : LaurentSeries K)⁻¹ = _
  rw [PowerSeries.coe_X,inv_single,inv_one]

theorem coeff_fixedMark (E : Derivation ℚ K K) (f : LaurentSeries K) (i : ℤ) :
    (fixedMark E f).coeff i =
      ((i+1:ℤ):K)*f.coeff (i+1) - E (f.coeff (i+1)) := by
  change (((embedding PowerSeries.X)⁻¹ • laurentEuler E) f).coeff i = _
  rw [scaledExtension,time_inv,coeff_single_mul,one_mul,sub_neg_eq_add,coeff_laurentEuler]

theorem integrateLaurent_fixedMark (E : Derivation ℚ K K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (fixedMark (laurentCoeffs E) F) = fixedMark E (integrateLaurent F) := by
  ext i
  simp only [coeff_integrateLaurent,coeff_fixedMark,map_sub,residue_laurentCoeffs]
  simp only [← zsmul_eq_mul,map_zsmul]

/-- Inner differentiation on all two-sided coefficients, including poles. -/
def innerLaurent (K : Type*) [Field K] [Algebra ℚ K] :=
  laurentCoeffs (fixedMark (0 : Derivation ℚ K K))

theorem integrateLaurent_inner_exact (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (innerLaurent K F) = 0 := by
  ext i
  change ((laurentCoeffs _ F).coeff i).coeff (-1) = 0
  rw [coeff_laurentCoeffs,coeff_fixedMark]
  simp

end Elizalde.ContourDerivation
