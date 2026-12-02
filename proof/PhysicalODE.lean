import PhysicalEuler

/-! The coefficient injection into the actual Laurent field commutes with
ordinary z-differentiation at fixed marking. -/

noncomputable section
namespace Elizalde.PhysicalEuler

open Elizalde.PhysicalPoles Elizalde.Homogeneous Elizalde.CommonKernel
open OMA.S_arxiv_2002_12874 Elizalde.Elementary Elizalde.EllipticData
open scoped LaurentSeries

set_option maxRecDepth 4000
local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ

abbrev FormalField := LaurentSeries DirectionField

def χ : PowerSeries Weight →+* FormalField :=
  embedding.comp (homogeneousMap directionMap)

theorem χ_injective : Function.Injective χ :=
  (IsFractionRing.injective (PowerSeries DirectionField) FormalField).comp
    (homogeneousMap_injective directionMap directionMap_injective)

theorem χ_time : χ PowerSeries.X = embedding PowerSeries.X := by
  change embedding (homogeneousMap directionMap PowerSeries.X) = _
  rw [homogeneousMap_time]

theorem χ_mark : χ (PowerSeries.C Polynomial.X) = embedding (weight direction)+1 := by
  change embedding (homogeneousMap directionMap (PowerSeries.C Polynomial.X)) = _
  rw [homogeneousMap_mark]
  simp [homogeneousMark, weight, directionMap, add_comm]

theorem χ_derivative (f : PowerSeries Weight) :
    fixedMark directionEuler (χ f) = χ (PowerSeries.derivative Weight f) := by
  change fixedMark directionEuler (embedding (PowerSeries.map directionMap (substitute f))) = _
  rw [fixedMark_apply, seriesEuler_map]
  change _ * embedding (PowerSeries.map directionMap (eulerT (substitute f)-eulerX (substitute f))) = _
  rw [← substitute_derivative, map_mul, PowerSeries.map_X, map_mul, ← mul_assoc, inv_mul_cancel₀ time_ne, one_mul]
  rfl

private theorem horner_map {A B C : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : C → A) (v : A) (ls : List C) :
    φ (horner f v ls) = horner (fun a => φ (f a)) (φ v) ls := by
  induction ls with
  | nil => simp [horner]
  | cons x xs ih => simp [horner, ih]

theorem plane_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (s z : A) (p : Square) :
    φ (plane s z p) = plane (φ s) (φ z) p := by
  simp only [plane, intPoly, horner_map, map_intCast]

/-- The named order-five z-operator as a series-valued expression over
the original ring of polynomial weights. -/
def originalOperator (f : PowerSeries Weight) : PowerSeries Weight :=
  let P := plane (PowerSeries.C Polynomial.X : PowerSeries Weight) PowerSeries.X
  let D := PowerSeries.derivative Weight
  P operator_0 * f + P operator_1 * D f + P operator_2 * D (D f) +
  P operator_3 * D (D (D f)) + P operator_4 * D (D (D (D f))) +
  P operator_5 * D (D (D (D (D f))))

theorem descend (f : PowerSeries Weight)
    (h : operatorApply (fixedMark directionEuler) (embedding (weight direction)+1)
      (embedding PowerSeries.X) (χ f)=0) : originalOperator f=0 := by
  apply χ_injective
  simp only [originalOperator, map_add, map_mul, map_zero, plane_map, χ_time, χ_mark, ← χ_derivative]
  exact h

end Elizalde.PhysicalEuler
