import MarkedSpecialization
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! Real evaluation of an algebraic formal power series wherever its series
converges. The polynomial relation is uniform on the convergence set. -/

noncomputable section

open Polynomial Filter
open scoped Topology

namespace DyckMarked

private def HasValue (z : ℝ) (F : PowerSeries ℝ) (v : ℝ) : Prop :=
  HasSum (fun n : ℕ => PowerSeries.coeff n F * z^n) v

private theorem value_add {z a b : ℝ} {F G : PowerSeries ℝ}
    (hf : HasValue z F a) (hg : HasValue z G b) : HasValue z (F+G) (a+b) := by
  simpa [HasValue, add_mul] using (hf.add hg)

private theorem value_mul {z a b : ℝ} {F G : PowerSeries ℝ}
    (hf : HasValue z F a) (hg : HasValue z G b) : HasValue z (F*G) (a*b) := by
  let f (n : ℕ) := PowerSeries.coeff n F * z^n
  let g (n : ℕ) := PowerSeries.coeff n G * z^n
  have hf' : HasSum f a := hf
  have hg' : HasSum g b := hg
  have hfn : Summable (fun n => ‖f n‖) := by simpa only [Real.norm_eq_abs] using hf'.summable.abs
  have hgn : Summable (fun n => ‖g n‖) := by simpa only [Real.norm_eq_abs] using hg'.summable.abs
  have habs := summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [hf'.tsum_eq, hg'.tsum_eq] at ht
  unfold HasValue
  rw [ht]
  apply habs.of_norm.hasSum.congr_fun
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  dsimp [f, g]
  ring

private theorem value_polynomial (z : ℝ) (P : Polynomial ℝ) :
    HasValue z P (P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa using value_add hp hq
  | monomial d c =>
    unfold HasValue
    rw [Polynomial.eval_monomial]
    have h : (fun n : ℕ => PowerSeries.coeff n
        ((Polynomial.monomial d c : Polynomial ℝ) : PowerSeries ℝ) * z^n) =
        fun n => if n=d then c*z^d else 0 := by
      funext n
      by_cases hn : n=d <;> simp [PowerSeries.coeff_monomial, hn]
    rw [h]
    exact hasSum_ite_eq d _

private theorem value_pow {z a : ℝ} {F : PowerSeries ℝ}
    (hf : HasValue z F a) (n : ℕ) : HasValue z (F^n) (a^n) := by
  induction n with
  | zero => simpa using value_polynomial z 1
  | succ n ih => simpa only [pow_succ] using value_mul ih hf

private theorem value_eval {z a : ℝ} {F : PowerSeries ℝ} (hf : HasValue z F a)
    (P : Polynomial (Polynomial ℝ)) :
    HasValue z (P.eval₂ Polynomial.coeToPowerSeries.ringHom F) (P.eval₂ (evalRingHom z) a) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa using value_add hp hq
  | monomial d c =>
    simp only [Polynomial.eval₂_monomial]
    exact value_mul (value_polynomial z c) (value_pow hf d)

/-- A nonzero formal relation for a real series holds for its real sum at every
point of convergence; the same nonzero polynomial works at all such points. -/
theorem relation_at_convergence {F : PowerSeries ℝ} (hF : HasRelation F) :
    ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧ ∀ z : ℝ,
      Summable (fun n : ℕ => PowerSeries.coeff n F * z^n) →
      P.eval₂ (evalRingHom z) (∑' n : ℕ, PowerSeries.coeff n F * z^n) = 0 := by
  obtain ⟨P, hp, he⟩ := hF
  refine ⟨P, hp, ?_⟩
  intro z hs
  have ht := value_eval (show HasValue z F _ from hs.hasSum) P
  rw [he] at ht
  exact HasSum.unique ht (by simp)

/-- The real specialization / convergence implication in H3. The hypotheses
on the statistic are coefficient identities and the elementary all-words bound. -/
theorem marked_relation_near_quarter {F : PowerSeries (Polynomial ℚ)} (A : ℕ → ℕ)
    (hcoeff : ∀ n, ((PowerSeries.coeff n F).derivative).eval 1 = (A n : ℚ))
    (hbound : ∀ n, A n ≤ n * 4^n) (hF : HasRelation F) :
    ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧
      ∀ᶠ z in 𝓝[<] (1/4 : ℝ),
        P.eval₂ (evalRingHom z) (∑' n : ℕ, (A n : ℝ) * z^n) = 0 := by
  let G := PowerSeries.map (Rat.castHom ℝ) (markedAt (1 : ℚ) F)
  have hG : HasRelation G :=
    map_hasRelation (Rat.castHom ℝ) (Rat.castHom ℝ).injective (markedAt_hasRelation 1 hF)
  have hc (n : ℕ) : PowerSeries.coeff n G = (A n : ℝ) := by
    simp [G, PowerSeries.coeff_map, markedAt, hcoeff]
  obtain ⟨P, hp, hev⟩ := relation_at_convergence hG
  refine ⟨P, hp, ?_⟩
  have hlt : ∀ᶠ z in 𝓝[<] (1/4 : ℝ), z < 1/4 := self_mem_nhdsWithin
  have hpos : ∀ᶠ z in 𝓝[<] (1/4 : ℝ), 0 < z :=
    (lt_mem_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt, hpos] with z hz hzpos
  simp only [hc] at hev
  apply hev z
  have hsmall : ‖(4:ℝ)*z‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hmaj : Summable (fun n : ℕ => (n:ℝ)*(4*z)^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hsmall
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hmaj
  intro n
  calc (A n : ℝ)*z^n ≤ ((n : ℝ)*4^n)*z^n := by
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound n) (pow_nonneg hzpos.le _)
       _ = (n:ℝ)*(4*z)^n := by rw [mul_pow, mul_assoc]

end DyckMarked
