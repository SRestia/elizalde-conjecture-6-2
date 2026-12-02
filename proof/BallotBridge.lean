import MarkedTransfer
import ReflectionEnergy

/-! The finite ballot-kernel bound for the official first marked moment. -/

namespace Elizalde.Folding

open Elizalde.Reflection
open scoped BigOperators

theorem heat_eq_ballot (l : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    heat l h y = (ballotCount l h y : ℚ) := by
  induction l generalizing h with
  | zero =>
    rw [ballotCount_zero h y hh hy]
    by_cases e : h=y <;> simp [heat, e]
  | succ l ih =>
    rw [ballotCount_succ]
    have hu : 0 ≤ h+1 := by omega
    by_cases hd : 0 ≤ h-1
    · simp only [heat, if_pos hu, if_pos hd, Finsupp.add_apply, Int.cast_add, ih _ hu, ih _ hd]
    · have hzero : h=0 := by omega
      subst h
      simp [heat, ballotCount_minus_one, ih 1 (by decide)]

theorem rowOrZero_eq_ballot (l : ℕ) (h y : ℤ) (hh : -1 ≤ h) (hy : 0 ≤ y) :
    rowOrZero l h y = (ballotCount l h y : ℚ) := by
  by_cases hpos : 0 ≤ h
  · simp [rowOrZero, hpos, heat_eq_ballot l h y hpos hy]
  · have hneg : h = -1 := by omega
    subst h
    simp [rowOrZero, ballotCount_minus_one]

theorem heat_neg_endpoint (l : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : y < 0) :
    heat l h y = 0 := by
  induction l generalizing h with
  | zero =>
    have he : h ≠ y := by omega
    simp [heat, he]
  | succ l ih =>
    have hu : 0 ≤ h+1 := by omega
    by_cases hd : 0 ≤ h-1
    · simp only [heat, if_pos hu, if_pos hd, Finsupp.add_apply, ih _ hu, ih _ hd, zero_add]
    · simp only [heat, if_pos hu, if_neg hd, add_zero, ih _ hu]

theorem rowOrZero_neg_endpoint (l : ℕ) (h y : ℤ) (hy : y < 0) :
    rowOrZero l h y = 0 := by
  by_cases hn : 0 ≤ h
  · simpa only [rowOrZero, if_pos hn] using heat_neg_endpoint l h y hn hy
  · simp [rowOrZero, hn]

theorem heat_support_nonneg {l : ℕ} {h y : ℤ} (hh : 0 ≤ h) (hy : y ∈ (heat l h).support) :
    0 ≤ y := by
  by_contra! hn
  exact (Finsupp.mem_support_iff.mp hy) (heat_neg_endpoint l h y hh hn)

theorem heat_symmetric (l : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    heat l h y = heat l y h := by
  rw [heat_eq_ballot l h y hh hy, heat_eq_ballot l y h hy hh]
  simp only [ballotCount, show h-y = -(y-h) by ring, freeCount_neg,
    show -h-2-y = -y-2-h by ring]

def halfLineStep (f : ℤ → ℚ) (h : ℤ) : ℚ :=
  (if 0 ≤ h+1 then f (h+1) else 0) + (if 0 ≤ h-1 then f (h-1) else 0)

theorem halfLine_iterate (i : ℕ) (f : ℤ → ℚ) (h : ℤ) :
    (halfLineStep^[i] f) h = rowSum (heat i h) f := by
  induction i generalizing h with
  | zero => simp [heat, rowSum]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [halfLineStep, heat, rowSum_add, ih]
    split_ifs <;> simp [rowSum]

theorem rowSum_point (a : Row) (y : ℤ) :
    rowSum a (fun k => if y=k then 1 else 0) = a y := by
  unfold rowSum Finsupp.sum
  by_cases hy : y ∈ a.support
  · rw [Finset.sum_eq_single_of_mem y hy]
    · simp
    · intro j _ hj
      simp [hj.symm]
  · apply Eq.trans _ (Finsupp.notMem_support_iff.mp hy).symm
    apply Finset.sum_eq_zero
    intro j hj
    have he : y ≠ j := fun h => hy (h ▸ hj)
    simp [he]

theorem heat_semigroup (i l : ℕ) (h y : ℤ) :
    heat (i+l) h y = rowSum (heat i h) (fun k => heat l k y) := by
  let f : ℤ → ℚ := fun k => if y=k then 1 else 0
  have hv (m : ℕ) (k : ℤ) : (halfLineStep^[m] f) k = heat m k y :=
    (halfLine_iterate m f k).trans (rowSum_point _ y)
  have hr : halfLineStep^[l] f = fun k => heat l k y := funext (hv l)
  rw [← hv (i+l) h, Function.iterate_add_apply, halfLine_iterate, hr]

/-- Concatenating the two half walks gives an excursion of length 2i. -/
theorem prefix_energy_exact (i : ℕ) :
    ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 = (catalan i : ℚ) := by
  calc
    _ = rowSum (heat i 0) (fun h => heat i h 0) := by
      apply Finset.sum_congr rfl
      intro h hh
      change (heat i 0 h)^2 = heat i 0 h * heat i h 0
      rw [heat_symmetric i h 0 (heat_support_nonneg (by decide) hh) (by decide), pow_two]
    _ = heat (i+i) 0 0 := (heat_semigroup i i 0 0).symm
    _ = _ := by
      rw [show i+i=2*i by omega, heat_eq_ballot _ 0 0 (by decide) (by decide), ballotCount_even_origin]
      simp

theorem prefix_energy_le (i : ℕ) :
    ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 ≤ (catalan i : ℚ) :=
  (prefix_energy_exact i).le

theorem suffix_energy_le (l : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    inner (rowOrZero l (h+1)-rowOrZero l (h-1)) (rowOrZero l (h+1)-rowOrZero l (h-1))
      ≤ 4 * (catalan l : ℚ) := by
  let v := rowOrZero l (h+1)-rowOrZero l (h-1)
  have hp (y) (hy : y ∈ v.support) : 0 ≤ y := by
    by_contra! hn
    apply (Finsupp.mem_support_iff.mp hy)
    simp [v, rowOrZero_neg_endpoint l _ _ hn]
  have hb := ballot_energy_int l h v.support hp
  calc
    _ = ∑ y ∈ v.support, ((ballotCount l (h-1) y : ℚ)-(ballotCount l (h+1) y : ℚ))^2 := by
      apply Finset.sum_congr rfl
      intro y hy
      change v y * v y = _
      simp only [v, Finsupp.sub_apply, rowOrZero_eq_ballot l (h+1) y (by omega) (hp y hy),
        rowOrZero_eq_ballot l (h-1) y (by omega) (hp y hy)]
      ring
    _ ≤ _ := by exact_mod_cast hb

/-- The exact finite-size two-sided comparison used for the marked singularity. -/
theorem totalMarks_le_separation_add (n : ℕ) :
    (totalMarks n : ℚ) ≤ separationTotal n + 4 * (catalan n : ℚ) := by
  cases n with
  | zero => simp [separationTotal]
  | succ n =>
    have h := signed_insertions_energy (n+1)
    change (totalMarks (n+1) : ℚ) - separationTotal (n+1) = _ at h
    have hconv : (∑ i ∈ Finset.range (n+1), (catalan i : ℚ) * catalan (n-i)) =
        (catalan (n+1) : ℚ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact_mod_cast (catalan_succ n).symm
    have hu : (totalMarks (n+1) : ℚ) - separationTotal (n+1) ≤ 4 * (catalan (n+1) : ℚ) := by
      rw [h, ← hconv, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [Nat.add_sub_cancel]
      calc
        _ ≤ ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 * (4*(catalan (n-i) : ℚ)) := by
          apply Finset.sum_le_sum
          intro y hy
          exact mul_le_mul_of_nonneg_left
            (suffix_energy_le (n-i) y (heat_support_nonneg (by decide) hy)) (sq_nonneg _)
        _ = (∑ h ∈ (heat i 0).support, (heat i 0 h)^2) * (4*(catalan (n-i) : ℚ)) :=
          (Finset.sum_mul ..).symm
        _ ≤ (catalan i : ℚ) * (4 * catalan (n-i)) :=
          mul_le_mul_of_nonneg_right (prefix_energy_le i) (by positivity)
        _ = _ := by ring
    linarith

end Elizalde.Folding
