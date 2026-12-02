import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring

/-! Telescoping logarithmic differentials for a finite-order scalar operator.
The recurrence for the primitive avoids expanding binomial coefficients. -/

namespace Elizalde.LogTrace

variable {k K : Type*} [CommRing k] [Field K] [Algebra k K]

/-- Iterated differentiation of a scalar. -/
def jet (D : Derivation k K K) (x : K) : ℕ → K
  | 0 => x
  | n + 1 => D (jet D x n)

/-- A primitive for the terms in which at least one derivative hits the log form.
Here `a` is the residue, and `f` is the argument of the logarithmic differential. -/
def primitive (D : Derivation k K K) (a f : K) : ℕ → K
  | 0 => 0
  | n + 1 => jet D a n * (D f / f) + D (primitive D a f n)

theorem jet_sum {ι : Type*} (D : Derivation k K K)
    (roots : Finset ι) (term : ι → K) (n : ℕ) :
    jet D (∑ i ∈ roots, term i) n = ∑ i ∈ roots, jet D (term i) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [jet, ih, map_sum]

variable (D W : Derivation k K K) (comm : Function.Commute D W)
include comm

theorem log_derivatives_commute (f : K) :
    D (W f / f) = W (D f / f) := by
  rw [D.leibniz_div, W.leibniz_div, comm f]
  simp only [smul_eq_mul]
  ring

theorem jet_constant {a : K} (ha : W a = 0) (n : ℕ) :
    W (jet D a n) = 0 := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [jet, ← comm, ih, map_zero]

theorem jet_log_differential {a : K} (ha : W a = 0) (f : K) (n : ℕ) :
    jet D (a * (W f / f)) n =
      jet D a n * (W f / f) + W (primitive D a f n) := by
  induction n with
  | zero => simp [jet, primitive]
  | succ n ih =>
    simp only [jet, primitive, ih, map_add, D.leibniz, W.leibniz, smul_eq_mul]
    rw [jet_constant D W comm ha, log_derivatives_commute D W comm, ← comm]
    ring

/-- An operator annihilating the residue sends a log differential to a relative
exact differential. The primitive is explicit even for variable coefficients. -/
theorem operator_log_differential
    (indices : Finset ℕ) (coefficient : ℕ → K) {a : K} (f : K)
    (ha : W a = 0) (hc : ∀ n ∈ indices, W (coefficient n) = 0)
    (annihilate : ∑ n ∈ indices, coefficient n * jet D a n = 0) :
    ∑ n ∈ indices, coefficient n * jet D (a * (W f / f)) n =
      W (∑ n ∈ indices, coefficient n * primitive D a f n) := by
  simp_rw [jet_log_differential D W comm ha, mul_add, ← mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, annihilate, zero_mul, zero_add, map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [W.leibniz, hc n hn]
  simp [smul_eq_mul]

/-- Apply the same operator to a finite partial-fraction expansion in one field.
Every pole contributes an explicit rational relative primitive. -/
theorem operator_log_trace {ι : Type*} (roots : Finset ι) (a f : ι → K)
    (indices : Finset ℕ) (coefficient : ℕ → K)
    (ha : ∀ r ∈ roots, W (a r) = 0)
    (hc : ∀ n ∈ indices, W (coefficient n) = 0)
    (annihilate : ∀ r ∈ roots, ∑ n ∈ indices, coefficient n * jet D (a r) n = 0) :
    ∑ n ∈ indices, coefficient n *
      jet D (∑ r ∈ roots, a r * (W (f r) / f r)) n =
      W (∑ r ∈ roots, ∑ n ∈ indices, coefficient n * primitive D (a r) (f r) n) := by
  simp_rw [jet_sum, Finset.mul_sum]
  rw [Finset.sum_comm, map_sum]
  apply Finset.sum_congr rfl
  intro r hr
  exact operator_log_differential D W comm indices coefficient (f r) (ha r hr) hc
    (annihilate r hr)

end Elizalde.LogTrace
