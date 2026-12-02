import FormalBranch
import Resolvent

noncomputable section
namespace Elizalde.FormalBranch

open PowerSeries

variable {A K : Type*} [CommRing A] [Field K]

theorem root_at (e : PowerSeries A →+* K) (y : A) (w : K) (hw : w*e (C y)=1) :
    e X * (e (root y))^2 - w * e (root y) + e X = 0 := by
  have h := congrArg e (root_eq y)
  simp only [map_mul, map_pow, map_add, map_one] at h
  linear_combination -w*h - e X*(1+e (root y)^2)*hw

theorem mark_at (e : PowerSeries A →+* K) (q : A) : e (mark q) * e (imark q) = 1 := by
  simpa only [map_mul, map_one] using congrArg e (mark_mul q)

theorem imark_at (e : PowerSeries A →+* K) (q : A) :
    e (imark q) = (e (mark q))⁻¹ := by
  exact (eq_inv_of_mul_eq_one_right (mark_at e q))

theorem den_at (e : PowerSeries A →+* K) (q y : A) (w : K) (hw : w*e (C y)=1) :
    w*e (den q y) = w - Resolvent.shift (e (mark q)) -
      2*e X/e (mark q)*e (root y) := by
  simp only [den, boundary, map_sub, map_mul, map_ofNat, map_one, imark_at, Resolvent.shift,
    div_eq_mul_inv]
  linear_combination (-(1-(e (mark q))⁻¹)-2*e X*(e (mark q))⁻¹*e (root y))*hw

theorem value_ret (e : PowerSeries A →+* K) (q y : A) (w : K) (hw : w*e (C y)=1) (h : ℕ) :
    e (C y * returns q y h) = Resolvent.ret (e X) (e (mark q)) w (e (root y)) h := by
  have hprod : e (den q y) * e (pole q y) = 1 := by
    simpa only [map_mul, map_one] using congrArg e (den_mul q y)
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hd0 : e (den q y) ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  rw [Resolvent.ret, ← den_at e q y w hw, eq_div_iff (mul_ne_zero hw0 hd0)]
  simp only [returns, map_mul, map_pow]
  calc
    _ = (e (root y))^h * ((w*e (C y)) * (e (den q y)*e (pole q y))) := by ring
    _ = _ := by rw [hw, hprod]; ring

theorem value_constant (e : PowerSeries A →+* K) (q y : A) (w : K) (hw : w*e (C y)=1)
    (h : ℕ) : e (C y * constantSource q y h) =
      Resolvent.free (e X) (e (mark q)) w (e (root y)) h := by
  have hb : e (bulkDen y) * e (bulkPole y) = 1 := by
    simpa only [map_mul, map_one] using congrArg e (bulk_mul y)
  have hb' : w * e (bulkDen y) = w - 2*e X := by
    simp only [bulkDen, map_sub, map_one, map_mul, map_ofNat]
    linear_combination -2*e X*hw
  have hret := value_ret e q y w hw h
  rw [map_mul] at hret
  have hscalar : e (C y) * e (bulkPole y) = (w - 2*e X)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hb']
    calc
      _ = (w*e (C y))*(e (bulkDen y)*e (bulkPole y)) := by ring
      _ = 1 := by rw [hw, hb]; ring
  simp only [constantSource, map_mul, map_add, map_sub, map_one, map_ofNat,
    Resolvent.free, Resolvent.shift, boundary, imark_at, div_eq_mul_inv]
  rw [← hscalar, ← hret]
  ring

theorem base_return {R : Type*} [CommRing R] (a : A →+* R) (q y : A) (hy : a y = 0) (h : ℕ) :
    PowerSeries.map a (returns q y h) = if h=0 then 1 else 0 := by
  have hr : PowerSeries.map a (root y) = 0 := by
    simp [root, hy]
  have hd : PowerSeries.map a (den q y) = 1 := by simp [den, hy]
  have hp := congrArg (PowerSeries.map a) (den_mul q y)
  simp only [map_mul, hd, one_mul, map_one] at hp
  cases h <;> simp [returns, hr, hp]

theorem base_constant {R : Type*} [CommRing R] (a : A →+* R) (q y : A) (hy : a y = 0) (h : ℕ) :
    PowerSeries.map a (constantSource q y h) = 1 := by
  have hd : PowerSeries.map a (bulkDen y) = 1 := by simp [bulkDen, hy]
  have hp := congrArg (PowerSeries.map a) (bulk_mul y)
  simp only [map_mul, hd, one_mul, map_one] at hp
  simp [constantSource, hy, hp]

end Elizalde.FormalBranch
