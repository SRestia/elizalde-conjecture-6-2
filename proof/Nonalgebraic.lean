import Batteries.Tactic.OpenPrivate
import RomechenkoR1
import MarkedH2

/-! The nonalgebraicity conjunct of Elizalde's conjecture, with the analytic
exclusion lemma from the pinned upstream reduction. -/

open Polynomial OMA.S_arxiv_2002_12874

namespace Elizalde.Marked

open private excludes_algebraic from RomechenkoR1 in
theorem nonalgebraic :
    ¬ ∃ p : Polynomial (Polynomial Weight), p ≠ 0 ∧
      p.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0 := by
  have hs : OMA.R_arxiv_2002_12874_R1.H2 := h2
  have hm : OMA.R_arxiv_2002_12874_R1.H3 := h3
  intro hp
  obtain ⟨p, hp0, hzero⟩ := hm hp
  exact excludes_algebraic hs.1 hs.2 p hp0 hzero

end Elizalde.Marked
