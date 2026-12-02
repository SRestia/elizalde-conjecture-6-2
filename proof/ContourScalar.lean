import ContourDerivation

/-! Pulling Laurent-valued scalar factors through the formal contour. -/

noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.FormalContour HahnSeries
open scoped LaurentSeries
variable {K : Type*} [Field K]

def scalarRegular : PowerSeries K →+* LaurentSeries (LaurentSeries K) :=
  (ofPowerSeries ℤ (LaurentSeries K)).comp (PowerSeries.map HahnSeries.C)

private theorem scalarRegular_injective : Function.Injective (scalarRegular (K := K)) :=
  fun _ _ h => PowerSeries.map_injective (HahnSeries.C : K →+* LaurentSeries K)
    (HahnSeries.C_injective (Γ := ℤ))
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := LaurentSeries K) h)

/-- Embed the coefficient field K((t)) in K((w))((t)). -/
def scalarField : LaurentSeries K →+* LaurentSeries (LaurentSeries K) :=
  IsFractionRing.lift scalarRegular_injective

theorem scalarField_regular (p : PowerSeries K) :
    scalarField (p : LaurentSeries K) = (PowerSeries.map HahnSeries.C p : PowerSeries (LaurentSeries K)) :=
  IsFractionRing.lift_algebraMap scalarRegular_injective p

theorem scalarField_single (k : ℤ) : scalarField (K := K) (single k 1)=single k 1 := by
  rw [RatFunc.single_zpow, map_zpow₀, ← PowerSeries.coe_X,scalarField_regular,
    PowerSeries.map_X,PowerSeries.coe_X, ← RatFunc.single_zpow]

theorem integrateLaurent_add (F G : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (F+G)=integrateLaurent F+integrateLaurent G := by
  ext n
  simp only [coeff_integrateLaurent, coeff_add, map_add]

theorem integrateLaurent_shift (k : ℤ) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (single k 1 * F) = single k 1 * integrateLaurent F := by
  ext n
  simp only [coeff_integrateLaurent,coeff_single_mul,one_mul]

private theorem integrate_regular_scalar (p : PowerSeries K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (scalarField (p:LaurentSeries K)*F) = (p : LaurentSeries K)*integrateLaurent F := by
  obtain ⟨k,g,rfl⟩ : ∃ (k : ℤ) (g : PowerSeries (LaurentSeries K)), F=single k 1 * (g:LaurentSeries (LaurentSeries K)) :=
    ⟨F.order,F.powerSeriesPart,F.single_order_mul_powerSeriesPart.symm⟩
  rw [mul_left_comm,integrateLaurent_shift,integrateLaurent_shift,scalarField_regular,
    ← PowerSeries.coe_mul,integrateLaurent_regular,integrate_scalar_mul,PowerSeries.coe_mul,
    integrateLaurent_regular,mul_left_comm]

theorem integrateLaurent_scalar_mul (p : LaurentSeries K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (scalarField p * F)=p*integrateLaurent F := by
  obtain ⟨k,g,rfl⟩ : ∃ (k : ℤ) (g : PowerSeries K), p=single k 1 * (g:LaurentSeries K) :=
    ⟨p.order,p.powerSeriesPart,p.single_order_mul_powerSeriesPart.symm⟩
  rw [map_mul,scalarField_single,mul_assoc,integrateLaurent_shift,integrate_regular_scalar,mul_assoc]

end Elizalde.ContourDerivation
