import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic

/-! Select the small quadratic branch over the polynomial ring in the
inverse spectral parameter. All three denominators have constant term one. -/

noncomputable section
namespace Elizalde.FormalBranch

open PowerSeries

variable {A : Type*} [CommRing A]

def catMap (y : A) : PowerSeries ℕ →+* PowerSeries A :=
  (rescale y).comp ((expand 2 (by decide)).toRingHom.comp (map (Nat.castRingHom A)))

def root (y : A) : PowerSeries A := X * C y * catMap y catalanSeries

theorem catMap_X (y : A) : catMap y X = (X * C y)^2 := by
  simp [catMap, expand_X, rescale_X, mul_comm]

theorem root_eq (y : A) : root y = X*C y*(1+(root y)^2) := by
  have h := congrArg (catMap y) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, catMap_X] at h
  unfold root
  linear_combination -(X*C y)*h

def mark (q : A) : PowerSeries A := 1 + X * C q
def imark (q : A) : PowerSeries A := invOfUnit (mark q) 1
def boundary (q : A) : PowerSeries A := 1 - imark q

theorem mark_mul (q : A) : mark q * imark q = 1 := by
  apply mul_invOfUnit
  simp [mark]

theorem imark_cc (q : A) : constantCoeff (imark q) = 1 := by
  have h := congrArg constantCoeff (mark_mul q)
  simpa [mark] using h

def den (q y : A) : PowerSeries A :=
  1 - boundary q * C y - 2 * X * C y * imark q * root y

def pole (q y : A) : PowerSeries A := invOfUnit (den q y) 1

theorem den_mul (q y : A) : den q y * pole q y = 1 := by
  apply mul_invOfUnit
  simp [den, boundary, imark_cc]

def bulkDen (y : A) : PowerSeries A := 1 - 2 * X * C y
def bulkPole (y : A) : PowerSeries A := invOfUnit (bulkDen y) 1

theorem bulk_mul (y : A) : bulkDen y * bulkPole y = 1 := by
  apply mul_invOfUnit
  simp [bulkDen]

/-- Multiplying by the missing leading y gives the actual return resolvent. -/
def returns (q y : A) (h : ℕ) := (root y)^h * pole q y

/-- The constant-source solution, again after removing its leading y. -/
def constantSource (q y : A) (h : ℕ) :=
  (1+boundary q*(1-2*X)*C y*returns q y h)*bulkPole y

end Elizalde.FormalBranch
