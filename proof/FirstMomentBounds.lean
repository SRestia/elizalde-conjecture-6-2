import CentralBounds
import MarkedBounds

/-! From the explicit first-moment formula and the signed energy estimate to
the analytic condition H2. The two combinatorial inputs are displayed in the
theorem statement. See first-moment.md for their mathematical proofs. -/

namespace Elizalde.CentralBounds

open Filter Set
open scoped Topology

/-- A parity split of the closed mass gives constants independent of n. -/
theorem parity_bounds (g : ℕ → ℝ)
    (he : ∀ t, 1 ≤ t → g (2*t) = evenMass t)
    (ho : ∀ t, g (2*t+1) = oddMass t) {n : ℕ} (hn : 0 < n) :
    1/2 ≤ (n : ℝ) * g n ∧ (n : ℝ) * g n ≤ 2 := by
  let t := n/2
  have hor : n = 2*t ∨ n = 2*t+1 := by dsimp [t]; omega
  rcases hor with hh | hh
  · have ht : 1 ≤ t := by omega
    rw [hh, he t ht]
    push_cast
    exact even_bounds t ht
  · rw [hh, ho t]
    push_cast
    exact odd_bounds t

/-- The analytic conclusion applies to any positive counts with the stated
finite ballot identities. -/
theorem singularity_of_first_moments (a w : ℕ → ℝ)
    (ha : a 0 = 0) (hp : ∀ k : ℕ, 0 < a (k+1))
    (hj : ∀ n, 0 ≤ a n-w n ∧ a n-w n ≤ 4*(catalan n : ℝ))
    (he : ∀ t, 1 ≤ t → (w (2*t)+2*(catalan (2*t) : ℝ))/4^(2*t) = evenMass t)
    (ho : ∀ t, (w (2*t+1)+2*(catalan (2*t+1) : ℝ))/4^(2*t+1) = oddMass t) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  apply MarkedBounds.counts_singularity_of_eventually (c := 1/4) (C := 3) ha hp (by norm_num)
  filter_upwards [eventually_ge_atTop (64 : ℕ)] with k hk
  let n := k+1
  let q := fun m : ℕ => (w m+2*(catalan m : ℝ))/4^m
  have hn : 64 ≤ n := by dsimp [n]; omega
  have hb := parity_bounds q he ho (n := n) (by omega)
  have hc := catalan_error n hn
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hl := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (show w n ≤ a n by linarith [(hj n).1]) (by positivity : (0 : ℝ) ≤ 4^n)) hnn
  have hu := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (show a n ≤ w n+4*(catalan n : ℝ) by linarith [(hj n).2])
      (by positivity : (0 : ℝ) ≤ 4^n)) hnn
  have hncast : (k : ℝ)+1 = (n : ℝ) := by simp [n]
  rw [hncast]
  change 1/4 ≤ (n : ℝ)*(a n/4^n) ∧ (n : ℝ)*(a n/4^n) ≤ 3
  dsimp [q] at hb
  have hscale (c : ℝ) : (n : ℝ)*((w n+c*(catalan n : ℝ))/4^n) =
      (n : ℝ)*(w n/4^n) + c*((n : ℝ)*((catalan n : ℝ)/4^n)) := by ring
  rw [hscale 2] at hb
  rw [hscale 4] at hu
  constructor <;> linarith [hb.1, hb.2]

end Elizalde.CentralBounds
