import PackedHermiteCore
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

namespace Elizalde.PackedHermite
open Polynomial

set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false

noncomputable section
variable {K : Type} [Field K]

def scalar : Ops K := ⟨Int.cast,(· + ·),(· * ·)⟩

def polynomial : List K → K[X]
  | [] => 0
  | x::xs => C x + X*polynomial xs

theorem polynomial_plus (u v : List K) :
    polynomial (plus (· + ·) u v) = polynomial u + polynomial v := by
  induction u generalizing v with
  | nil => simp [polynomial,plus]
  | cons x xs ih => cases v <;> simp [polynomial,plus,ih] <;> ring

theorem polynomial_scale (a : K) (u : List K) :
    polynomial (u.map (a*·)) = C a * polynomial u := by
  induction u <;> simp_all [polynomial] <;> ring

theorem polynomial_times (u v : List K) :
    polynomial (times 0 (· + ·) (· * ·) u v) = polynomial u * polynomial v := by
  induction u with
  | nil => simp [polynomial,times]
  | cons x xs ih => simp [times,polynomial_plus,polynomial_scale,polynomial,ih]; ring

theorem polynomial_coeff (xs : List K) (i : Nat) :
    (polynomial xs).coeff i = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [polynomial]
  | cons x xs ih => cases i <;> simp [polynomial,ih]

theorem polynomial_take_coeff (xs : List K) {i n : Nat} (hi : i < n) :
    (polynomial (xs.take n)).coeff i = (polynomial xs).coeff i := by
  simp [polynomial_coeff,List.getElem?_take,hi]

theorem polynomial_deriv (xs : List K) :
    polynomial (deriv (fun n v => (n:K)*v) xs) = derivative (polynomial xs) := by
  ext i
  simp only [Polynomial.coeff_derivative,polynomial_coeff,deriv,List.getElem?_map,
    List.getElem?_zipIdx,List.getElem?_tail,Nat.zero_add]
  cases he : xs[i+1]? <;> simp [mul_comm]

theorem polynomial_shift (n : Nat) (u : List K) :
    polynomial (List.replicate n 0 ++ u) = X^n * polynomial u := by
  induction n <;> simp_all [List.replicate_succ,polynomial,pow_succ] <;> ring

/-- The relative numerator operator on the univariate polynomial ring. -/
def hermiteLinear (a g : K[X]) : K[X] →ₗ[K] K[X] where
  toFun b := a * derivative b + g*b
  map_add' x y := by simp [mul_add]; ring
  map_smul' c x := by simp [mul_smul_comm,smul_add]

def pivot (lead : K) (k : Nat) : K := (((2*k:Nat) - (47:Int)):Int) * lead

theorem polynomial_clear (a g : Poly K) (lead : K) (h : Poly K) (k : Nat) :
    polynomial (clearFull scalar a g lead h k) =
      pivot lead k • polynomial h -
      coef scalar h (k+4) • hermiteLinear (polynomial a) (polynomial g) (X^k) := by
  simp only [clearFull,scalar,polynomial_plus,polynomial_scale,polynomial_shift,
    hermiteLinear,LinearMap.coe_mk,AddHom.coe_mk,derivative_X_pow,pivot,
    Polynomial.smul_eq_C_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast,neg_one_mul,
    Int.cast_zero,Polynomial.C_neg]
  ring

theorem from_clear (a g : Poly K) (lead : K) (h : Poly K) (k : Nat)
    (hp : pivot lead k ≠ 0)
    (hc : polynomial (clearFull scalar a g lead h k) ∈
      LinearMap.range (hermiteLinear (polynomial a) (polynomial g))) :
    polynomial h ∈ LinearMap.range (hermiteLinear (polynomial a) (polynomial g)) := by
  let T := hermiteLinear (polynomial a) (polynomial g)
  have hm : T (X^k) ∈ LinearMap.range T := LinearMap.mem_range_self T _
  have hr := (LinearMap.range T).add_mem hc
    ((LinearMap.range T).smul_mem (coef scalar h (k+4)) hm)
  rw [polynomial_clear] at hr
  change pivot lead k • polynomial h - _ + _ ∈ _ at hr
  rw [sub_add_cancel] at hr
  have hx := (LinearMap.range T).smul_mem (pivot lead k)⁻¹ hr
  simpa [smul_smul,inv_mul_cancel₀ hp] using hx

theorem from_all (a g : Poly K) (lead : K) (steps : List Nat) (row : Poly K)
    (hp : ∀ k ∈ steps, pivot lead k ≠ 0)
    (hc : polynomial (steps.foldl (clearFull scalar a g lead) row) ∈
      LinearMap.range (hermiteLinear (polynomial a) (polynomial g))) :
    polynomial row ∈ LinearMap.range (hermiteLinear (polynomial a) (polynomial g)) := by
  induction steps generalizing row with
  | nil => exact hc
  | cons i is ih =>
    apply from_clear _ _ _ _ _ (hp i (by simp))
    exact ih _ (fun k hk => hp k (by simp [hk])) hc

theorem polynomial_zero_of_entries (xs : List K) (h : ∀ x ∈ xs, x=0) :
    polynomial xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [polynomial,hx,ht]

private theorem rows_primitive [CharZero K] (r : Rows K) (hl : r.lead ≠ 0)
    (h : ∀ v ∈ (List.range 24).reverse.foldl (clearFull scalar r.a r.g r.lead) r.h,v=0) :
    ∃ b : K[X], polynomial r.a * derivative b + polynomial r.g*b = polynomial r.h := by
  have hp : ∀ k ∈ (List.range 24).reverse, pivot r.lead k ≠ 0 := by
    intro k hk
    have hk' : k < 24 := List.mem_range.mp (List.mem_reverse.mp hk)
    have hn : ((2*k:Nat) - (47:Int)) ≠ 0 := by omega
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) hl
  have hc : polynomial ((List.range 24).reverse.foldl (clearFull scalar r.a r.g r.lead) r.h) ∈
      LinearMap.range (hermiteLinear (polynomial r.a) (polynomial r.g)) := by
    rw [polynomial_zero_of_entries _ h]
    exact Submodule.zero_mem _
  obtain ⟨b,hb⟩ := from_all r.a r.g r.lead _ r.h hp hc
  exact ⟨b,hb⟩

theorem polynomial_primitive [CharZero K] (s z : K) (input : Input)
    (hl : (build scalar s z input).lead ≠ 0) (h : ∀ v ∈ runFull scalar s z input, v=0) :
    ∃ b : K[X], polynomial (build scalar s z input).a * derivative b +
      polynomial (build scalar s z input).g*b = polynomial (build scalar s z input).h :=
  rows_primitive (build scalar s z input) hl h

end
end Elizalde.PackedHermite
