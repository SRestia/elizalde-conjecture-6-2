import BranchEvaluation
import ContourSeries

noncomputable section
namespace Elizalde.PhysicalPeriod

open Elizalde.FormalBranch Elizalde.FormalContour Elizalde.ContourPair

variable {K : Type*} [Field K]

def retP (x : K) (h : ℕ) := returns (Polynomial.C x) Polynomial.X h
def freeP (x : K) (h : ℕ) := constantSource (Polynomial.C x) Polynomial.X h

def kernel (x : K) (h j : ℕ) : PowerSeries (LaurentSeries K) :=
  lefts (freeP x h) * rights (retP x j) - lefts (retP x h) * rights (freeP x j)

theorem integrate_sub (f g : PowerSeries (LaurentSeries K)) :
    integrate (f-g) = integrate f - integrate g := by
  ext n
  simp [integrate]

theorem physical_skew (x : K) (h j : ℕ) :
    integrate (kernel x h j) = -integrate (kernel x j h) := by
  simp only [kernel, integrate_sub]
  rw [integral_product (freeP x h) (retP x j), integral_product (retP x h) (freeP x j)]
  abel

theorem physical_diagonal (x : K) (h : ℕ) : integrate (kernel x h h) = 0 := by
  rw [kernel, integrate_sub, integral_product, sub_self]

theorem left_ret (x : K) (h : ℕ) :
    integrate (lefts (retP x h)) = if h=0 then 1 else 0 := by
  rw [integrate_lefts]
  apply base_return
  simp

theorem left_free (x : K) (h : ℕ) :
    integrate (lefts (freeP x h)) = 1 := by
  rw [integrate_lefts]
  apply base_constant
  simp

theorem local_coords : (HahnSeries.single (1 : ℤ) (1 : K)) * wl = 1 ∧
    (1-HahnSeries.single (1 : ℤ) (1 : K)) * wr = 1 := by
  constructor
  · simp [wl]
  · rw [← PowerSeries.coe_X]
    change (1-(HahnSeries.ofPowerSeries ℤ K) PowerSeries.X) *
      (HahnSeries.ofPowerSeries ℤ K) yr = 1
    rw [← map_one (HahnSeries.ofPowerSeries ℤ K), ← map_sub, ← map_mul]
    congr 1
    have hu := (PowerSeries.invOneSubPow K 1).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at hu
    exact hu

end Elizalde.PhysicalPeriod
