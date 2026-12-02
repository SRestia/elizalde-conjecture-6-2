import Folding
import MarkedAnalytic

/-! The full H3 implication of reduction PR 157354, with its two private
definitions (markedEdgeTotal and markedSeries) expanded in the conclusion. -/

open Polynomial Filter OMA.S_arxiv_2002_12874
open scoped BigOperators Topology

namespace Elizalde.Marked

noncomputable def markedEdgeTotal (n : ℕ) : ℝ := by
  classical
  exact ∑ path ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree path : ℝ)

noncomputable def markedSeries (z : ℝ) : ℝ :=
  ∑' n : ℕ, markedEdgeTotal n * z^n

theorem h3 :
    (∃ p : Polynomial (Polynomial Weight), p ≠ 0 ∧
      p.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0) →
    ∃ p : Polynomial (Polynomial ℝ), p ≠ 0 ∧
      ∀ᶠ z in 𝓝[<] (1/4 : ℝ), p.eval₂ (evalRingHom z) (markedSeries z) = 0 := by
  classical
  intro hyp
  obtain ⟨P, hp, he⟩ := DyckMarked.marked_relation_near_quarter Folding.totalMarks
    Folding.marked_coefficient Folding.totalMarks_le hyp
  exact ⟨P, hp, by simpa [markedSeries, markedEdgeTotal, Folding.totalMarks] using he⟩

end Elizalde.Marked
