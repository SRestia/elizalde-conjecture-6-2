import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-! Exact Vandermonde evaluations of the two first-moment sums in
first-moment.md. Indices in antidiagonal t always add to t. -/

namespace Elizalde.SeparationSums

open Finset

private theorem choose_ratio (a b : ℕ) : (((a+b).choose a : ℕ) : ℚ) =
    ((a+b).factorial : ℚ) / (a.factorial*b.factorial) := by
  apply (eq_div_iff (by positivity)).mpr
  have h := Nat.choose_mul_factorial_mul_factorial (n := a+b) (k := a) (by omega)
  rw [show a+b-a=b by omega] at h
  rw [← mul_assoc]
  exact_mod_cast h

/-- Choose two marked subsets by their colors, or by their membership in
each of two equally sized blocks. -/
theorem paired_binomials (a b : ℕ) :
    (((2*(a+b)).choose (2*a) : ℕ) : ℚ) * ((2*a).choose a : ℕ) * ((2*b).choose b : ℕ) =
      ((2*(a+b)).choose (a+b) : ℕ) * (((a+b).choose a : ℕ) : ℚ)^2 := by
  have h₀ := choose_ratio (2*a) (2*b)
  have h₁ := choose_ratio a a
  have h₂ := choose_ratio b b
  have h₃ := choose_ratio (a+b) (a+b)
  rw [← Nat.mul_add] at h₀
  rw [← two_mul] at h₁ h₂ h₃
  rw [h₀, h₁, h₂, h₃, choose_ratio]
  field_simp

private theorem next_row (a b : ℕ) : (((a+b).choose a : ℕ) : ℚ) *
    ((a+b : ℕ)+1 : ℚ) / (b+1 : ℚ) = ((a+b+1).choose a : ℕ) := by
  apply (div_eq_iff (by positivity)).mpr
  have h := Nat.choose_mul_succ_eq (a+b) a
  rw [show a+b+1-a = b+1 by omega] at h
  exact_mod_cast h

theorem odd_sum (t : ℕ) :
    (∑ p ∈ antidiagonal t, (((2*t).choose (2*p.1) : ℕ) : ℚ) *
      ((2*p.1).choose p.1 : ℕ) * ((2*p.2).choose p.2 : ℕ) *
      (t+1 : ℚ)/(p.2+1 : ℚ)) =
      ((2*t).choose t : ℕ) * (((2*t+1).choose t : ℕ) : ℚ) := by
  have hv := Nat.add_choose_eq (t+1) t t
  rw [show t+1+t=2*t+1 by omega] at hv
  rw [hv, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hh : a+b=t := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  subst t
  push_cast
  rw [paired_binomials, ← next_row a b, ← Nat.choose_symm_add (a := a) (b := b)]
  push_cast
  ring

/-- The rational convolution arising in the even case after the paired
binomial factor is taken out. -/
theorem even_sum (u : ℕ) :
    (∑ p ∈ antidiagonal u, (((u.choose p.1 : ℕ) : ℚ)^2 /
      ((p.1+1 : ℚ)*(p.2+1 : ℚ)))) =
      (((2*(u+1)).choose u : ℕ) : ℚ)/(u+1 : ℚ)^2 := by
  have hv := Nat.add_choose_eq (u+1) (u+1) u
  rw [← two_mul] at hv
  rw [hv, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hh : a+b=u := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  subst u
  push_cast
  have hn := next_row b a
  rw [Nat.add_comm b a] at hn
  rw [← next_row a b, ← hn, ← Nat.choose_symm_add (a := a) (b := b)]
  push_cast
  field_simp

end Elizalde.SeparationSums
