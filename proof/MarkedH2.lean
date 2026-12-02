import MarkedH3
import SeparationTransfer
import SeparationMoment
import FirstMomentBounds
import WedgeIdentity

/-! The logarithmic singularity of the official once-marked Dyck series. -/

namespace Elizalde.Marked

open Filter Folding Wedge CentralBounds
open scoped Topology

theorem markedEdgeTotal_eq (n : ℕ) : markedEdgeTotal n = (totalMarks n : ℝ) := by
  classical
  simp [markedEdgeTotal, totalMarks]

private theorem odd_choose (t : ℕ) :
    ((2*t+1).choose t : ℝ) = (t.centralBinom : ℝ) * (2*t+1) / (t+1) := by
  apply (eq_div_iff (by positivity : (t : ℝ)+1 ≠ 0)).mpr
  have h := Nat.choose_mul_succ_eq (2*t) t
  rw [show 2*t+1-t=t+1 by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h.symm

theorem h2_of_identity (hd : SeparationMoment.Identity (fun n => walks n (0,0))) :
    Tendsto markedSeries (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (markedSeries z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  have hj (n : ℕ) : 0 ≤ (totalMarks n : ℝ)-(separationTotal n : ℝ) ∧
      (totalMarks n : ℝ)-(separationTotal n : ℝ) ≤ 4*(catalan n : ℝ) := by
    have hl : (separationTotal n : ℝ) ≤ (totalMarks n : ℝ) := by exact_mod_cast separationTotal_le n
    have hu : (totalMarks n : ℝ) ≤ (separationTotal n : ℝ) + 4*(catalan n : ℝ) := by
      exact_mod_cast totalMarks_le_separation_add n
    constructor <;> linarith
  have he (t : ℕ) (ht : 1 ≤ t) :
      ((separationTotal (2*t) : ℝ)+2*(catalan (2*t) : ℝ))/4^(2*t) = evenMass t := by
    have hr := SeparationMoment.moment_even hd t ht
    change (walks (2*t) (0,0)).derivative.eval 1 + 2*(walks (2*t) (0,0)).eval 1 = _ at hr
    rw [walks_value_origin, walks_slope_origin] at hr
    have h : (separationTotal (2*t) : ℝ)+2*(catalan (2*t) : ℝ)=(t.centralBinom:ℝ)^2 := by
      exact_mod_cast hr
    rw [h, evenMass, mass, div_pow, show 2*t=t*2 by omega, pow_mul]
  have ho (t : ℕ) :
      ((separationTotal (2*t+1) : ℝ)+2*(catalan (2*t+1) : ℝ))/4^(2*t+1) = oddMass t := by
    have hr := SeparationMoment.moment_odd hd t
    change (walks (2*t+1) (0,0)).derivative.eval 1 + 2*(walks (2*t+1) (0,0)).eval 1 = _ at hr
    rw [walks_value_origin, walks_slope_origin] at hr
    have h : (separationTotal (2*t+1) : ℝ)+2*(catalan (2*t+1) : ℝ) =
        2*(t.centralBinom : ℝ)*((2*t+1).choose t:ℝ) := by exact_mod_cast hr
    rw [h, odd_choose, oddMass, mass, pow_succ, show 2*t=t*2 by omega, pow_mul]
    field_simp
    ring
  have hp (k : ℕ) : 0 < (totalMarks (k+1) : ℝ) := by exact_mod_cast totalMarks_pos (Nat.zero_lt_succ k)
  have h := singularity_of_first_moments (fun n => (totalMarks n : ℝ))
    (fun n => (separationTotal n : ℝ)) (by simp) hp hj he ho
  have hs : markedSeries = fun z : ℝ => ∑' n : ℕ, (totalMarks n : ℝ) * z^n := by
    funext z
    simp [markedSeries, markedEdgeTotal_eq]
  rw [hs]
  exact h

theorem h2 :
    Tendsto markedSeries (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (markedSeries z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) :=
  h2_of_identity Wedge.separationIdentity

end Elizalde.Marked
