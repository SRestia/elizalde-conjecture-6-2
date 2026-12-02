import ReflectionEnergy
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum

/-! The free-end and return rows of the boundary-departure transfer on the half-line. -/

open Finset Polynomial
open Elizalde.Reflection
noncomputable section

namespace Elizalde.OneDim

abbrev Family := ℕ → Polynomial ℚ

def step (f : Family) : Family
  | 0 => 2*X*f 1
  | h+1 => f h + f (h+2)

def one : Family := fun _ => 1
def atZero : Family := fun h => if h=0 then 1 else 0
def A (m : ℕ) : Polynomial ℚ := (step^[m] one) 0
def B (m : ℕ) : Polynomial ℚ := (step^[m] atZero) 0

private theorem step_linear (a b : Polynomial ℚ) (f g : Family) :
    step (fun h => a*f h+b*g h) = fun h => a*step f h+b*step g h := by
  funext h
  cases h <;> simp only [step] <;> ring

private theorem iterate_linear (m : ℕ) (a b : Polynomial ℚ) (f g : Family) :
    (step^[m] (fun h => a*f h+b*g h)) = fun h => a*(step^[m] f) h+b*(step^[m] g) h := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, step_linear, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem A_succ (m : ℕ) : A (m+1) = 2*A m + 2*(X-1)*B m := by
  have ht : step one = fun h => 2*one h + 2*(X-1)*atZero h := by
    funext h
    cases h <;> simp [step, one, atZero] <;> ring
  unfold A B
  rw [Function.iterate_succ_apply, ht, iterate_linear]

theorem A_eval (m : ℕ) : (A m).eval 1 = 2^m := by
  induction m with
  | zero => simp [A, one]
  | succ m ih => simp [A_succ, ih, pow_succ, mul_comm]

theorem A_derivative_succ (m : ℕ) :
    (A (m+1)).derivative.eval 1 = 2*(A m).derivative.eval 1 + 2*(B m).eval 1 := by
  simp [A_succ, Polynomial.derivative_mul]

theorem freeCount_gt (n : ℕ) (t : ℤ) (ht : n<t) : freeCount n t = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  simp [show t ≠ 2*(j:ℤ)-n by omega]

def ray (n : ℕ) (h : ℤ) : ℤ :=
  ∑ j ∈ range (n+1), freeCount n (h+2*((j:ℤ)+1))

private theorem ray_last (n : ℕ) (h : ℤ) (hh : -1≤h) :
    freeCount n (h+2*(((n+1:ℕ):ℤ)+1))=0 := freeCount_gt _ _ (by omega)

theorem ray_succ (n : ℕ) (h : ℤ) (hh : 0≤h) :
    ray (n+1) h = ray n (h+1) + ray n (h-1) := by
  unfold ray
  rw [Finset.sum_range_succ, freeCount_gt (n+1) _ (by omega), add_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [freeCount_succ]
  ring_nf

private theorem ray_boundary (n : ℕ) : ray n (-1) = freeCount n 1 + ray n 1 := by
  let u (j : ℕ) := freeCount n (-1+2*((j:ℤ)+1))
  have shift := Finset.sum_range_succ' u (n+1)
  rw [Finset.sum_range_succ] at shift
  have last : u (n+1)=0 := ray_last n (-1) (by decide)
  have first : u 0=freeCount n 1 := by simp [u]
  rw [last, add_zero, first] at shift
  have hs : ray n 1 = ∑ j ∈ range (n+1), u (j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [u]
    ring_nf
  change ∑ j ∈ range (n+1), u j = _
  rw [hs, add_comm (freeCount n 1)]
  exact shift

theorem B_row_eval (m h : ℕ) :
    ((step^[m] atZero) h).eval 1 = (freeCount m h : ℚ) := by
  induction m generalizing h with
  | zero =>
    by_cases he : h=0 <;> simp [atZero, freeCount_zero, he]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases h with
    | zero => simp [step, ih, freeCount_succ, freeCount_neg m 1]; ring
    | succ h =>
      simp only [step, Polynomial.eval_add, ih, freeCount_succ]
      push_cast
      ring_nf

theorem B_row_derivative (m h : ℕ) :
    ((step^[m] atZero) h).derivative.eval 1 = (2*(ray m h) : ℤ) := by
  induction m generalizing h with
  | zero =>
    have hz : ray 0 h = 0 := by
      simp [ray, freeCount_gt 0 _ (by omega : (0:ℤ) < (h:ℤ)+2)]
    rw [hz]
    by_cases he : h=0 <;> simp [atZero, he]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases h with
    | zero =>
      simp [step, Polynomial.derivative_mul, B_row_eval, ih, ray_succ m 0 (by decide), ray_boundary]
      ring
    | succ h =>
      rw [ray_succ m (↑(h+1) : ℤ) (by positivity)]
      simp only [step, map_add, eval_add, ih]
      push_cast
      ring_nf

private theorem even_at_odd (k : ℕ) (j : ℤ) : freeCount (2*k+1) (2*j)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (show 2*j ≠ 2*(i:ℤ)-((2*k+1:ℕ):ℤ) by omega)]

theorem B_eval_odd (k : ℕ) : (B (2*k+1)).eval 1=0 := by
  rw [B, B_row_eval]
  simpa using congrArg (fun t : ℤ => (t:ℚ)) (even_at_odd k 0)

theorem B_eval_even (k : ℕ) : (B (2*k)).eval 1=(k.centralBinom : ℚ) := by
  rw [B, B_row_eval, Nat.centralBinom_eq_two_mul_choose]
  have he := freeCount_at (2*k) k
  rw [show 2*(k:ℤ)-((2*k:ℕ):ℤ)=0 by omega] at he
  exact_mod_cast he

theorem B_derivative_odd (k : ℕ) : (B (2*k+1)).derivative.eval 1=0 := by
  rw [B, B_row_derivative]
  have hz : ray (2*k+1) 0 = 0 := by simp [ray, even_at_odd]
  simp [hz]

private theorem ray_even_sum (k : ℕ) :
    ray (2*k) 0 = ∑ j ∈ range k, ((2*k).choose (k+1+j) : ℤ) := by
  let f (j : ℕ) : ℤ := (2*k).choose (k+1+j)
  calc
    ray (2*k) 0 = ∑ j ∈ range (2*k+1), f j := by
      apply Finset.sum_congr rfl
      intro j _
      have he := freeCount_at (2*k) (k+1+j)
      rw [show 2*((k+1+j:ℕ):ℤ)-((2*k:ℕ):ℤ)=0+2*((j:ℤ)+1) by omega] at he
      exact he
    _ = ∑ j ∈ range k, f j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have hj' : k≤j := by simpa using hj
      simp [f, Nat.choose_eq_zero_of_lt (by omega : 2*k<k+1+j)]

private theorem twice_ray_even (k : ℕ) : 2*ray (2*k) 0 = 4^k-(k.centralBinom:ℤ) := by
  rw [ray_even_sum, Nat.centralBinom_eq_two_mul_choose]
  let f (j : ℕ) : ℤ := (2*k).choose j
  have hsum : ∑ j ∈ range (2*k+1), f j = 4^k := by
    have ht : ∑ j ∈ range (2*k+1), f j = (2:ℤ)^(2*k) := by
      dsimp [f]
      exact_mod_cast Nat.sum_range_choose (2*k)
    rw [ht, pow_mul]
    norm_num
  have heq : (∑ j ∈ range k, f j) = ∑ j ∈ range k, f (k+1+j) := by
    rw [← Finset.sum_range_reflect f k]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    dsimp [f]
    exact_mod_cast Nat.choose_symm_of_eq_add (by omega : 2*k=(k-1-j)+(k+1+j))
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add, Finset.sum_range_succ] at hsum
  change 2*(∑ j ∈ range k, f (k+1+j)) = 4^k-f k
  linarith

theorem B_derivative_even (k : ℕ) :
    (B (2*k)).derivative.eval 1 = 4^k-(k.centralBinom:ℚ) := by
  rw [B, B_row_derivative]
  exact_mod_cast twice_ray_even k

theorem A_derivative_even (k : ℕ) :
    (A (2*k)).derivative.eval 1 = 2*(k:ℚ)*k.centralBinom := by
  induction k with
  | zero => simp [A, one]
  | succ k ih =>
    have hratio : ((k:ℚ)+1)*(k+1).centralBinom=2*(2*(k:ℚ)+1)*k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [show 2*(k+1)=2*k+1+1 by omega, A_derivative_succ, B_eval_odd,
      A_derivative_succ, B_eval_even, ih]
    push_cast
    linarith

theorem A_derivative_odd (k : ℕ) :
    (A (2*k+1)).derivative.eval 1 = 2*(2*(k:ℚ)+1)*k.centralBinom := by
  rw [A_derivative_succ, B_eval_even, A_derivative_even]
  ring

theorem A_derivative_two_step (m : ℕ) :
    (A (m+2)).derivative.eval 1-4*(A m).derivative.eval 1 =
      4*(B m).eval 1+2*(B (m+1)).eval 1 := by
  rw [A_derivative_succ, A_derivative_succ]
  ring

private theorem central_difference (k : ℕ) :
    4*(k.centralBinom:ℚ)-((k+1).centralBinom:ℚ) = 2*(catalan k:ℚ) := by
  have hratio : ((k:ℚ)+1)*(k+1).centralBinom=2*(2*(k:ℚ)+1)*k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hc : ((k:ℚ)+1)*(catalan k:ℚ)=k.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  apply (mul_right_inj' (show (k:ℚ)+1≠0 by positivity)).mp
  nlinarith only [hratio, hc]

theorem B_eval_two_step_even (k : ℕ) :
    (B (2*k+2)).eval 1-4*(B (2*k)).eval 1 = -2*(catalan k:ℚ) := by
  rw [show 2*k+2=2*(k+1) by omega, B_eval_even, B_eval_even]
  linarith only [central_difference k]

theorem B_derivative_two_step_even (k : ℕ) :
    (B (2*k+2)).derivative.eval 1-4*(B (2*k)).derivative.eval 1 = 2*(catalan k:ℚ) := by
  rw [show 2*k+2=2*(k+1) by omega, B_derivative_even, B_derivative_even, pow_succ]
  linarith only [central_difference k]

end Elizalde.OneDim
