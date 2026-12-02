import ContourOperator

/-! The two derivations on the physical coordinates c=tq, z=t and w. -/
noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.SeriesDerivation Elizalde.PhysicalEuler Elizalde.PhysicalPoles
open HahnSeries
open scoped LaurentSeries

set_option maxRecDepth 3000
set_option maxHeartbeats 1000000

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem laurentCoeffs_C (E : Derivation ℚ K K) (a : K) :
    laurentCoeffs E (HahnSeries.C a) = HahnSeries.C (E a) := by
  rw [← PowerSeries.coe_C,laurentCoeffs_regular,liftCoeffs_C,PowerSeries.coe_C]

private theorem fixedMark_C (E : Derivation ℚ K K) (a : K) (h : E a=0) :
    fixedMark E (HahnSeries.C a)=0 := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  rw [← PowerSeries.coe_C]
  change fixedMark E (embedding (PowerSeries.C a))=0
  rw [fixedMark_apply,seriesEuler_C,h,map_zero,neg_zero,map_zero,mul_zero]

def contourW : LaurentSeries (LaurentSeries K) := HahnSeries.C (single (1 : ℤ) (1 : K))
def contourT : LaurentSeries (LaurentSeries K) := embedding PowerSeries.X
def contourC (q : K) : LaurentSeries (LaurentSeries K) := embedding (weight (HahnSeries.C q))

omit [Algebra ℚ K] in
theorem scalarField_time : scalarField (K := K) (embedding PowerSeries.X) = contourT := by
  rw [show embedding (K := K) PowerSeries.X = ((PowerSeries.X : PowerSeries K) : LaurentSeries K) from rfl,
    scalarField_regular, PowerSeries.map_X]
  rfl

omit [Algebra ℚ K] in
theorem scalarField_weight (q : K) : scalarField (embedding (weight q)) = contourC q := by
  rw [show embedding (weight q) = ((weight q : PowerSeries K) : LaurentSeries K) from rfl,
    scalarField_regular]
  simp only [weight,map_mul,PowerSeries.map_X,PowerSeries.map_C,contourC]
  rfl

local instance : Algebra ℚ (LaurentSeries K) := HahnSeries.powerSeriesAlgebra ℤ K

private theorem deriv_mul_zero {L : Type*} [Field L] [Algebra ℚ L] (D : Derivation ℚ L L)
    (a b : L) (ha : D a=0) (hb : D b=0) : D (a*b)=0 := by
  simp [D.leibniz,ha,hb]

theorem partials (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    fixedMark (laurentCoeffs E) (contourC q)=0 ∧ fixedMark (laurentCoeffs E) (contourT (K:=K))=1 ∧
    fixedMark (laurentCoeffs E) (contourW (K:=K))=0 ∧ innerLaurent K (contourC q)=0 ∧
    innerLaurent K contourT=0 ∧ innerLaurent K contourW=1 := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let _ : CharZero (LaurentSeries K) := charZero_of_injective_ringHom (HahnSeries.C : K →+* LaurentSeries K).injective
  have hE : laurentCoeffs E (HahnSeries.C q)=HahnSeries.C q := by rw [laurentCoeffs_C,h]
  have hW : innerLaurent K (contourT (K:=K))=0 := by
    change laurentCoeffs (fixedMark (0 : Derivation ℚ K K)) (embedding (PowerSeries.X : PowerSeries (LaurentSeries K)))=0
    change laurentCoeffs (fixedMark (0 : Derivation ℚ K K)) ((PowerSeries.X : PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K))=0
    rw [PowerSeries.coe_X,laurentCoeffs_single]
  refine ⟨fixedMark_weight _ _ hE,fixedMark_time _,?_,?_,hW,?_⟩
  · exact fixedMark_C _ _ (laurentCoeffs_single E 1)
  · have he : contourC q=contourT*HahnSeries.C (HahnSeries.C q) := by
      simp only [contourC,weight,map_mul,contourT]
      exact congrArg (embedding PowerSeries.X * ·) (ofPowerSeries_C (HahnSeries.C q))
    rw [he]
    have hq : innerLaurent K (HahnSeries.C (HahnSeries.C q))=0 := by
      change laurentCoeffs _ (HahnSeries.C (HahnSeries.C q))=0
      rw [laurentCoeffs_C,fixedMark_C (0 : Derivation ℚ K K) q (by simp),map_zero]
    exact deriv_mul_zero (innerLaurent K) _ _ hW hq
  · change laurentCoeffs _ (HahnSeries.C (single (1:ℤ) (1:K)))=1
    rw [laurentCoeffs_C,←PowerSeries.coe_X]
    change HahnSeries.C (fixedMark (0 : Derivation ℚ K K) (embedding PowerSeries.X))=1
    rw [fixedMark_time,map_one]

end Elizalde.ContourDerivation
