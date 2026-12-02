import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic

/-! Uniform estimates for the central binomial masses in the closed first
moment. All estimates in this module are over the real numbers. -/

namespace Elizalde.CentralBounds

noncomputable section

def mass (t : ℕ) : ℝ := (t.centralBinom : ℝ) / 4^t

theorem mass_nonneg (t : ℕ) : 0 ≤ mass t := by unfold mass; positivity

theorem mass_succ (t : ℕ) :
    mass (t+1) = ((2*(t : ℝ)+1)/(2*(t+1))) * mass t := by
  have h : ((t : ℝ)+1) * ((t+1).centralBinom : ℝ) =
      2 * (2*(t : ℝ)+1) * (t.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ t
  unfold mass
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

theorem wallis_upper (t : ℕ) : ((t : ℝ)+1) * mass t^2 ≤ 1 := by
  induction t with
  | zero => norm_num [mass, Nat.centralBinom_zero]
  | succ t ih =>
    rw [mass_succ, Nat.cast_succ, mul_pow, div_pow]
    calc
      _ ≤ ((t : ℝ)+1) * mass t^2 := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      _ ≤ 1 := ih

theorem wallis_lower (t : ℕ) (ht : 1 ≤ t) : 1/4 ≤ (t : ℝ) * mass t^2 := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [mass, Nat.centralBinom, Nat.choose]
  | succ t ht ih =>
    rw [mass_succ, Nat.cast_succ, mul_pow, div_pow]
    apply ih.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith

/-- The unnormalised closed first moment plus twice the Catalan count, after
dividing by 4ⁿ and splitting by parity. -/
def evenMass (t : ℕ) : ℝ := mass t^2

def oddMass (t : ℕ) : ℝ := (2*(t : ℝ)+1)/(2*((t : ℝ)+1)) * mass t^2

theorem even_bounds (t : ℕ) (ht : 1 ≤ t) :
    1/2 ≤ (2*(t : ℝ)) * evenMass t ∧ (2*(t : ℝ)) * evenMass t ≤ 2 := by
  unfold evenMass
  constructor <;> nlinarith [wallis_lower t ht, wallis_upper t, sq_nonneg (mass t)]

theorem odd_bounds (t : ℕ) :
    1/2 ≤ (2*(t : ℝ)+1) * oddMass t ∧ (2*(t : ℝ)+1) * oddMass t ≤ 2 := by
  cases t with
  | zero => norm_num [oddMass, mass, Nat.centralBinom_zero]
  | succ t =>
    let u : ℝ := (t+1 : ℕ)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hlo := wallis_lower (t+1) (by omega)
    have hhi := wallis_upper (t+1)
    change 1/4 ≤ u * mass (t+1)^2 at hlo
    change (u+1) * mass (t+1)^2 ≤ 1 at hhi
    change 1/2 ≤ (2*u+1) * ((2*u+1)/(2*(u+1)) * _) ∧
      (2*u+1) * ((2*u+1)/(2*(u+1)) * _) ≤ 2
    have hc : 2*u ≤ (2*u+1) * ((2*u+1)/(2*(u+1))) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have hd : (2*u+1) * ((2*u+1)/(2*(u+1))) ≤ 2*(u+1) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [← mul_assoc]
    constructor
    · exact le_trans (by linarith [hlo] : 1/2 ≤ 2*u * mass (t+1)^2)
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    · exact le_trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
        (by linarith [hhi] : 2*(u+1)*mass (t+1)^2 ≤ 2)

theorem catalan_mass (n : ℕ) :
    ((n : ℝ)+1) * ((catalan n : ℝ)/4^n) = mass n := by
  rw [← mul_div_assoc, mass]
  congr 1
  exact_mod_cast succ_mul_catalan_eq_centralBinom n

/-- From n = 64 onward, two Catalan error terms cost at most 1/4 in
the quantity n·4⁻ⁿ times the count. -/
theorem catalan_error (n : ℕ) (h : 64 ≤ n) :
    (n : ℝ) * ((catalan n : ℝ)/4^n) ≤ 1/8 := by
  have hn : (64 : ℝ) ≤ n := by exact_mod_cast h
  have hw := wallis_upper n
  have hs : 0 ≤ mass n^2 := sq_nonneg _
  have hb : 64 * mass n^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ)+1-64) hs]
  have hm : mass n ≤ 1/8 := by nlinarith [sq_nonneg (mass n-1/8)]
  have hp : (0 : ℝ) ≤ (catalan n : ℝ)/4^n := by positivity
  nlinarith [catalan_mass n]

end

end Elizalde.CentralBounds
