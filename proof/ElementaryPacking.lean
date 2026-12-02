import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-! Injective evaluation for bounded nonnegative polynomial coefficients.
The two bases can depend on the circuit. No degree bound is needed. -/

namespace Elizalde.ElementaryPacking
open Polynomial

theorem coeff_le_eval_one (p : ℕ[X]) (j : ℕ) : p.coeff j ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  by_cases h : j ∈ p.support
  · simpa using Finset.single_le_sum (f := fun i => p.coeff i * (1 : ℕ)^i)
      (fun _ _ => Nat.zero_le _) h
  · simp [Polynomial.notMem_support_iff.mp h]

theorem recover_one (p q : ℕ[X]) (b : ℕ) (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (he : p.eval b = q.eval b) : p=q := by
  have rec' (j : ℕ) (p q : ℕ[X]) (hp : ∀ i, p.coeff i < b) (hq : ∀ i, q.coeff i < b)
      (he : p.eval b = q.eval b) : p.coeff j=q.coeff j := by
    induction j generalizing p q with
    | zero =>
      have e := congrArg (fun x => x%b) he
      conv at e => lhs; rw [← p.divX_mul_X_add]
      conv at e => rhs; rw [← q.divX_mul_X_add]
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using e
    | succ j ih =>
      have h0 : p.coeff 0 = q.coeff 0 := by
        have e := congrArg (fun x => x%b) he
        conv at e => lhs; rw [← p.divX_mul_X_add]
        conv at e => rhs; rw [← q.divX_mul_X_add]
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using e
      have he' : p.divX.eval b = q.divX.eval b := by
        conv at he => lhs; rw [← p.divX_mul_X_add]
        conv at he => rhs; rw [← q.divX_mul_X_add]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h0,
          Nat.add_left_inj] at he
        exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hp 0)) he
      simpa only [Polynomial.coeff_divX] using ih p.divX q.divX
        (fun i => by rw [Polynomial.coeff_divX]; exact hp _) (fun i => by rw [Polynomial.coeff_divX]; exact hq _) he'
  exact Polynomial.ext fun j => rec' j p q
    (fun i => (coeff_le_eval_one p i).trans_lt hp) (fun i => (coeff_le_eval_one q i).trans_lt hq) he

abbrev Poly₂ := Polynomial (Polynomial ℕ)

noncomputable def evaluated (p : Poly₂) (c x : ℕ) : ℕ := (p.map (evalRingHom c)).eval x

theorem recover_two (p q : Poly₂) (c x : ℕ) (hpc : evaluated p 1 1 < c)
    (hqc : evaluated q 1 1 < c) (hpx : evaluated p c 1 < x) (hqx : evaluated q c 1 < x)
    (he : evaluated p c x = evaluated q c x) : p=q := by
  have hx := recover_one _ _ x hpx hqx he
  apply Polynomial.ext
  intro i
  apply recover_one _ _ c
  · have h := coeff_le_eval_one (p.map (evalRingHom 1)) i
    exact (by simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, evaluated] using h : (p.coeff i).eval 1 ≤ evaluated p 1 1).trans_lt hpc
  · have h := coeff_le_eval_one (q.map (evalRingHom 1)) i
    exact (by simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, evaluated] using h : (q.coeff i).eval 1 ≤ evaluated q 1 1).trans_lt hqc
  · simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using congrArg (fun p : ℕ[X] => p.coeff i) hx

end Elizalde.ElementaryPacking
