import SeriesDerivation
import PhysicalResidue
import HomogeneousKernel
import HomogeneousODE
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Polynomial.Derivation

/-! The derivation at fixed original marking for c=tq with q a rational
direction. It acts on the full Laurent field, including poles of the
separated summands. -/

noncomputable section
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false
namespace Elizalde.PhysicalEuler

open Elizalde.SeriesDerivation Elizalde.PhysicalPoles Elizalde.Homogeneous
open scoped LaurentSeries

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

def seriesEuler (E : Derivation ℚ K K) : Derivation ℚ (PowerSeries K) (PowerSeries K) :=
  (PowerSeries.X : PowerSeries K) • ((PowerSeries.derivative K).restrictScalars ℚ) - liftCoeffs E

theorem seriesEuler_X (E : Derivation ℚ K K) :
    seriesEuler E PowerSeries.X=PowerSeries.X := by simp [seriesEuler,liftCoeffs_X]

theorem seriesEuler_C (E : Derivation ℚ K K) (a : K) :
    seriesEuler E (PowerSeries.C a) = -PowerSeries.C (E a) := by simp [seriesEuler,liftCoeffs_C]

theorem seriesEuler_weight (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    seriesEuler E (weight q) = 0 := by
  simp [weight, Derivation.leibniz,seriesEuler_X,seriesEuler_C,h,mul_comm]

def embedding : PowerSeries K →+* LaurentSeries K := algebraMap _ _

abbrev FieldDerivation (L : Type*) [Field L] [Algebra ℚ L] := Derivation ℚ L L

private theorem scaledExtension_apply {A L : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field L] [Algebra ℚ L] [Algebra A L] [IsFractionRing A L]
    (c : L) (D : Derivation ℚ A A) (p : A) :
    (c • extendFraction L D) (algebraMap A L p) = c * algebraMap A L (D p) := by
  rw [Derivation.smul_apply, smul_eq_mul, extendFraction_apply]

def fixedMark (E : Derivation ℚ K K) : FieldDerivation (LaurentSeries K) :=
  ((embedding (K := K)) PowerSeries.X)⁻¹ • extendFraction (LaurentSeries K) (seriesEuler E)

theorem time_ne : embedding (PowerSeries.X : PowerSeries K)≠0 := by
  intro h
  exact PowerSeries.X_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero embedding).symm))

theorem fixedMark_apply (E : Derivation ℚ K K) (p : PowerSeries K) :
    fixedMark E (embedding p) = (embedding PowerSeries.X)⁻¹ * embedding (seriesEuler E p) := by
  exact scaledExtension_apply _ _ _

theorem fixedMark_time (E : Derivation ℚ K K) :
    fixedMark E (embedding PowerSeries.X) = 1 := by simp [fixedMark_apply,seriesEuler_X,time_ne]

theorem fixedMark_weight (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    fixedMark E (embedding (weight q))=0 := by simp [fixedMark_apply,seriesEuler_weight E q h]

local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ

def lambdaDerivative : Derivation ℚ DirectionField DirectionField :=
  extendFraction DirectionField (Polynomial.derivative' (R := ℚ))

theorem lambdaDerivative_X : lambdaDerivative RatFunc.X=1 := by
  rw [← RatFunc.algebraMap_X]
  change extendFraction DirectionField _ (algebraMap (Polynomial ℚ) DirectionField _) = _
  rw [extendFraction_apply]
  simp [Polynomial.derivative'_apply]

def directionEuler : Derivation ℚ DirectionField DirectionField :=
  (RatFunc.X*direction/eigenvalue) • lambdaDerivative

theorem directionEuler_q : directionEuler direction = direction := by
  change (RatFunc.X*direction/eigenvalue)*lambdaDerivative direction=direction
  have hn : (RatFunc.X : DirectionField) ≠0 := RatFunc.X_ne_zero
  rw [div_mul_eq_mul_div, div_eq_iff eigenvalue_nonzero]
  dsimp only [direction,eigenvalue]
  simp only [map_sub, Derivation.leibniz_inv, lambdaDerivative_X, smul_eq_mul, mul_one]
  field_simp
  ring

theorem directionEuler_eval (p : Polynomial ℚ) :
    directionEuler (directionMap p)= directionMap (Polynomial.X*p.derivative) := by
  change directionEuler (Polynomial.aeval direction p) = Polynomial.aeval direction _
  rw [Derivation.comp_aeval_eq, directionEuler_q, map_mul, Polynomial.aeval_X, smul_eq_mul, mul_comm]

theorem seriesEuler_map (f : Homogeneous.Series ℚ) :
    seriesEuler directionEuler (PowerSeries.map directionMap f) =
      PowerSeries.map directionMap (transformedEuler f) := by
  have hD : PowerSeries.derivative DirectionField (PowerSeries.map directionMap f) =
      PowerSeries.map directionMap (PowerSeries.derivative _ f) := by
    ext n
    simp [PowerSeries.coeff_derivative]
  have hE : liftCoeffs directionEuler (PowerSeries.map directionMap f) =
      PowerSeries.map directionMap (eulerX f) := by
    ext n
    simp only [coeff_liftCoeffs, PowerSeries.coeff_map, eulerX, PowerSeries.coeff_mk,
      directionEuler_eval]
  change PowerSeries.X * PowerSeries.derivative DirectionField _ -
    (liftCoeffs directionEuler) (PowerSeries.map directionMap f) = _
  rw [hD,hE]
  simp [transformedEuler, eulerT]

local instance : Algebra ℚ (LaurentSeries DirectionField) := HahnSeries.powerSeriesAlgebra ℤ DirectionField

local instance : CharZero (LaurentSeries DirectionField) :=
  charZero_of_injective_ringHom (algebraMap ℚ (LaurentSeries DirectionField)).injective

theorem physical_ode :
    Elizalde.Elementary.operatorApply (fixedMark directionEuler) (embedding (weight direction)+1)
      (embedding PowerSeries.X) (elementaryPart embedding direction eigenvalue)=0 :=
  physical_elementary_annihilated embedding (IsFractionRing.injective _ _)
    (fixedMark directionEuler) direction eigenvalue direction_nonzero eigenvalue_nonzero eigenvalue_squared
    (fixedMark_weight directionEuler direction directionEuler_q) (fixedMark_time directionEuler)

end Elizalde.PhysicalEuler
