import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! Abelian comparison for the marked-edge generating series. The coefficients
are bounded above and below by constant multiples of the harmonic coefficients.
The combinatorial estimate supplying those bounds is a separate input. -/

namespace Elizalde.MarkedBounds

open Filter Set
open scoped Topology

/-- Compare a series term by term with the logarithmic generating series. -/
theorem log_bounds {b : ℕ → ℝ} {c C x : ℝ} (hc : 0 < c)
    (hb : ∀ k : ℕ, c / (k + 1 : ℝ) ≤ b k ∧ b k ≤ C / (k + 1 : ℝ))
    (hx : 0 < x) (hx' : x < 1) :
    c * (-Real.log (1-x)) ≤ ∑' k : ℕ, b k * x^(k+1) ∧
    (∑' k : ℕ, b k * x^(k+1)) ≤ C * (-Real.log (1-x)) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (abs_of_pos hx ▸ hx')
  have hlow (k : ℕ) : c * (x^(k+1) / (k+1 : ℝ)) ≤ b k * x^(k+1) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hb k).1 (pow_nonneg hx.le (k+1))
  have hhigh (k : ℕ) : b k * x^(k+1) ≤ C * (x^(k+1) / (k+1 : ℝ)) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hb k).2 (pow_nonneg hx.le (k+1))
  have hnonneg (k : ℕ) : 0 ≤ b k * x^(k+1) :=
    le_trans (by positivity) (hlow k)
  have hsum := Summable.of_nonneg_of_le hnonneg hhigh (hs.mul_left C).summable
  constructor
  · rw [← (hs.mul_left c).tsum_eq]
    exact (hs.mul_left c).summable.tsum_le_tsum hlow hsum
  · rw [← (hs.mul_left C).tsum_eq]
    exact hsum.tsum_le_tsum hhigh (hs.mul_left C).summable

/-- Every fixed positive power of a logarithm is killed by one power of its
argument at the positive origin. The exponent zero is included. -/
theorem mul_abs_log_pow (j : ℕ) :
    Tendsto (fun y : ℝ => y * |Real.log y| ^ j) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (j : ℝ)
    (show (-1 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
  simpa [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul, mul_comm] using h

/-- The shape of the analytic condition H2 of reduction 157354, for a series
with zero constant term and harmonic bounds after scaling the radius to one. -/
theorem marked_singularity {b : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ k : ℕ, c / (k + 1 : ℝ) ≤ b k ∧ b k ≤ C / (k + 1 : ℝ)) :
    let f := fun z : ℝ => ∑' k : ℕ, b k * (4*z)^(k+1)
    Tendsto f (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z - 1/4) * (f z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  intro f
  have hmem : ∀ᶠ z : ℝ in 𝓝[<] (1/4 : ℝ), z ∈ Ioo 0 (1/4 : ℝ) :=
    Ioo_mem_nhdsLT (by norm_num)
  have hy : Tendsto (fun z : ℝ => 1 - 4*z) (𝓝[<] (1/4 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun z : ℝ => 1 - 4*z) (𝓝 (1/4 : ℝ)) (𝓝 (1-4*(1/4 : ℝ))) :=
        (by fun_prop : Continuous (fun z : ℝ => 1 - 4*z)).continuousAt
      simpa using ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with z hz
      change 0 < 1 - 4*z
      linarith [hz.2]
  have hh : ∀ᶠ z : ℝ in 𝓝[<] (1/4 : ℝ),
      c * (-Real.log (1-4*z)) ≤ f z ∧ f z ≤ C * (-Real.log (1-4*z)) := by
    filter_upwards [hmem] with z hz
    exact log_bounds hc hb (by linarith [hz.1]) (by linarith [hz.2])
  have hbig : Tendsto f (𝓝[<] (1/4 : ℝ)) atTop :=
    tendsto_atTop_mono' _ (hh.mono fun _ h => h.1)
      ((tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hy)).const_mul_atTop hc)
  refine ⟨hbig, fun j => ?_⟩
  have hC : 0 ≤ C := by
    have hk := (hb 0).1.trans (hb 0).2
    simp at hk
    linarith
  have hu : Tendsto (fun z : ℝ => (1-4*z) * |Real.log (1-4*z)| ^ j * C^j)
      (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using ((mul_abs_log_pow j).comp hy).mul_const (C^j)
  have hsq : Tendsto (fun z : ℝ => (1-4*z) * (f z)^j)
      (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hmem, hbig.eventually_ge_atTop 0] with z hz hf
      exact mul_nonneg (by linarith [hz.2]) (pow_nonneg hf _)
    · filter_upwards [hmem, hh, hbig.eventually_ge_atTop 0] with z hz h hf
      have hlog : -Real.log (1-4*z) ≤ |Real.log (1-4*z)| := neg_le_abs _
      have ha := pow_le_pow_left₀ hf (h.2.trans (mul_le_mul_of_nonneg_left hlog hC)) j
      rw [mul_pow] at ha
      calc
        _ ≤ (1-4*z) * (C^j * |Real.log (1-4*z)|^j) :=
          mul_le_mul_of_nonneg_left ha (by linarith [hz.2])
        _ = _ := by ring
  convert hsq.const_mul (-1/4 : ℝ) using 1
  · ext z
    ring
  · ring

/-- An unshifted generating series has exactly the analytic conclusion of the
reduction when its zeroth coefficient vanishes and the scaled counts have
two-sided harmonic bounds. -/
theorem counts_singularity {a : ℕ → ℝ} {c C : ℝ} (ha : a 0 = 0) (hc : 0 < c)
    (hb : ∀ k : ℕ, c / (k+1 : ℝ) ≤ a (k+1) / 4^(k+1) ∧
      a (k+1) / 4^(k+1) ≤ C / (k+1 : ℝ)) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  intro g
  let b := fun k : ℕ => a (k+1) / 4^(k+1)
  let f := fun z : ℝ => ∑' k : ℕ, b k * (4*z)^(k+1)
  have hf := marked_singularity (b := b) hc hb
  change Tendsto f _ _ ∧ ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (f z)^j) _ _ at hf
  have heq : g =ᶠ[𝓝[<] (1/4 : ℝ)] f := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1/4 by norm_num)] with z hz
    have hx : |4*z| < 1 := by rw [abs_of_pos (by linarith [hz.1])]; linarith [hz.2]
    have hn (k : ℕ) : b k * (4*z)^(k+1) = a (k+1) * z^(k+1) := by
      dsimp [b]
      rw [mul_pow]
      field_simp
    have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left C
    have hpos (k : ℕ) : 0 ≤ b k := (by positivity : 0 ≤ c / (k+1 : ℝ)).trans (hb k).1
    have hsum : Summable (fun k : ℕ => b k * (4*z)^(k+1)) := by
      apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hpos k) (pow_nonneg (by linarith [hz.1]) _)) _ hs.summable
      intro k
      simpa [b, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right (hb k).2 (pow_nonneg (show 0 ≤ 4*z by linarith [hz.1]) (k+1))
    have hsum' : HasSum (fun k : ℕ => b k * (4*z)^(k+1)) (f z) := hsum.hasSum
    have ht : HasSum (fun k : ℕ => a (k+1) * z^(k+1)) (f z) := by
      simpa only [hn] using hsum'
    have hall := (hasSum_nat_add_iff 1 (f := fun k => a k * z^k) (g := f z)).mp ht
    simpa [g, ha] using hall.tsum_eq
  refine ⟨hf.1.congr' heq.symm, fun j => (hf.2 j).congr' ?_⟩
  filter_upwards [heq] with z hz
  rw [hz]

/-- Positivity at the finite initial indices upgrades eventual coefficient
bounds to uniform bounds at all positive indices. -/
theorem counts_singularity_of_eventually {a : ℕ → ℝ} {c C : ℝ} (ha : a 0 = 0)
    (hp : ∀ k : ℕ, 0 < a (k+1)) (hc : 0 < c)
    (h : ∀ᶠ k : ℕ in atTop, c ≤ (k+1 : ℝ) * (a (k+1) / 4^(k+1)) ∧
      (k+1 : ℝ) * (a (k+1) / 4^(k+1)) ≤ C) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  let w := fun k : ℕ => (k+1 : ℝ) * (a (k+1) / 4^(k+1))
  have hw : ∀ k, 0 < w k := fun k =>
    mul_pos (by positivity) (div_pos (hp k) (by positivity))
  have hupper : ∀ᶠ k : ℕ in atTop, w k ≤ C := h.mono fun _ hx => hx.2
  have hinv : ∀ᶠ k : ℕ in atTop, (w k)⁻¹ ≤ c⁻¹ :=
    h.mono fun _ hx => inv_anti₀ hc hx.1
  obtain ⟨M, hM⟩ := (isBoundedUnder_of_eventually_le hupper).bddAbove_range
  obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le hinv).bddAbove_range
  have htB (k : ℕ) : (w k)⁻¹ ≤ B := hB (Set.mem_range_self k)
  have hposB : 0 < B := (inv_pos.mpr (hw 0)).trans_le (htB 0)
  apply counts_singularity (c := 1/B) (C := M) ha (one_div_pos.mpr hposB)
  intro k
  constructor
  · rw [div_le_iff₀ (show 0 < (k+1 : ℝ) by positivity)]
    have hv := one_div_le_one_div_of_le (inv_pos.mpr (hw k)) (htB k)
    simpa [w, one_div, mul_comm] using hv
  · rw [le_div_iff₀ (show 0 < (k+1 : ℝ) by positivity)]
    simpa [w, mul_comm] using hM (Set.mem_range_self k)

/-- A positive limit of the rescaled coefficients is sufficient as well. -/
theorem counts_singularity_of_limit {a : ℕ → ℝ} {L : ℝ} (ha : a 0 = 0)
    (hp : ∀ k : ℕ, 0 < a (k+1)) (hL : 0 < L)
    (h : Tendsto (fun k : ℕ => (k+1 : ℝ) * (a (k+1) / 4^(k+1))) atTop (𝓝 L)) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  apply counts_singularity_of_eventually (c := L/2) (C := 2*L) ha hp (by positivity)
  filter_upwards [h.eventually_const_lt (show L/2 < L by linarith),
    h.eventually_lt_const (show L < 2*L by linarith)] with k lo hi
  exact ⟨lo.le, hi.le⟩

end Elizalde.MarkedBounds
