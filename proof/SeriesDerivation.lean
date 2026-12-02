import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! Fraction-field and coefficientwise extensions of rational derivations. -/

noncomputable section
namespace Elizalde.SeriesDerivation
open scoped nonZeroDivisors

section Fraction
variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
variable (L : Type*) [Field L] [Algebra ℚ L] [Algebra A L] [IsFractionRing A L]

private def dualMap (D : Derivation ℚ A A) : A →+* DualNumber L where
  toFun a := ⟨algebraMap A L a, algebraMap A L (D a)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by
    apply Prod.ext
    · exact map_add _ _ _
    · change algebraMap A L (D (a+b)) = algebraMap A L (D a)+algebraMap A L (D b)
      rw [map_add,map_add]
  map_mul' a b := by
    apply Prod.ext
    · exact map_mul _ _ _
    · change algebraMap A L (D (a*b)) = (algebraMap A L a)*(algebraMap A L (D b)) +
        (algebraMap A L (D a))*(algebraMap A L b)
      simp [D.leibniz, mul_comm]

omit [Algebra ℚ L] in
private theorem dualUnit (D : Derivation ℚ A A) (a : A⁰) : IsUnit (dualMap L D a) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  apply isUnit_iff_ne_zero.mpr
  change algebraMap A L (a:A) ≠ 0
  exact (IsFractionRing.injective A L).ne (nonZeroDivisors.ne_zero a.property) |>.trans_eq (map_zero _)

private def dualLift (D : Derivation ℚ A A) : L →+* DualNumber L :=
  IsLocalization.lift (M := A⁰) (dualUnit L D)

omit [Algebra ℚ L] in
private theorem lift_fst (D : Derivation ℚ A A) (a : L) : (dualLift L D a).fst = a := by
  let fst : DualNumber L →+* L := (TrivSqZeroExt.fstHom L L L).toRingHom
  have he : fst.comp (dualLift L D) = RingHom.id L := by
    apply IsLocalization.ringHom_ext A⁰
    ext b
    change (dualLift L D (algebraMap A L b)).fst = algebraMap A L b
    rw [dualLift, IsLocalization.lift_eq]
    rfl
  exact RingHom.congr_fun he a

private def fractionAdd (D : Derivation ℚ A A) : L →+ L where
  toFun x := (dualLift L D x).snd
  map_zero' := by simp
  map_add' x y := by simp

/-- Extend a rational derivation of an integral domain to its fraction field. -/
def extendFraction (D : Derivation ℚ A A) : Derivation ℚ L L :=
  Derivation.mk' (fractionAdd L D).toRatLinearMap fun a b => by
    change (dualLift L D (a*b)).snd = a * (dualLift L D b).snd + b * (dualLift L D a).snd
    rw [map_mul, DualNumber.snd_mul, lift_fst, lift_fst, mul_comm b]

theorem extendFraction_apply (D : Derivation ℚ A A) (a : A) :
    extendFraction L D (algebraMap A L a) = algebraMap A L (D a) := by
  change (dualLift L D (algebraMap A L a)).snd = _
  rw [dualLift, IsLocalization.lift_eq]
  rfl

end Fraction

section Coeff
variable {K : Type*} [Field K] [Algebra ℚ K]

private def coeffAdd (D : Derivation ℚ K K) : PowerSeries K →+ PowerSeries K where
  toFun f := PowerSeries.mk fun n => D (PowerSeries.coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

/-- Differentiate the coefficients at fixed outer variable. -/
def liftCoeffs (D : Derivation ℚ K K) : Derivation ℚ (PowerSeries K) (PowerSeries K) :=
  Derivation.mk' (coeffAdd D).toRatLinearMap fun f g => by
    apply PowerSeries.ext
    intro n
    simp only [AddMonoidHom.coe_toRatLinearMap, smul_eq_mul]
    change PowerSeries.coeff n (PowerSeries.mk (fun i => D (PowerSeries.coeff i (f*g)))) = PowerSeries.coeff n (f*coeffAdd D g + g*coeffAdd D f)
    rw [PowerSeries.coeff_mk, map_add]
    rw [mul_comm g, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    simp only [D.leibniz, smul_eq_mul, coeffAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      PowerSeries.coeff_mk, Finset.sum_add_distrib, mul_comm (PowerSeries.coeff _ g)]

theorem coeff_liftCoeffs (D : Derivation ℚ K K) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (liftCoeffs D f)= D (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk n (fun j => D (PowerSeries.coeff j f))

theorem liftCoeffs_C (D : Derivation ℚ K K) (a : K) :
    liftCoeffs D (PowerSeries.C a)=PowerSeries.C (D a) := by
  ext n
  rw [coeff_liftCoeffs, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split <;> simp_all

theorem liftCoeffs_X (D : Derivation ℚ K K) : liftCoeffs D PowerSeries.X=0 := by
  ext n
  rw [coeff_liftCoeffs, PowerSeries.coeff_X]
  split <;> simp

end Coeff
end Elizalde.SeriesDerivation
