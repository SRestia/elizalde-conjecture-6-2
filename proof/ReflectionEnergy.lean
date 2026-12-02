import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-! Finite difference energy of a Pascal row and its half-line reflection. -/

open Finset
namespace Elizalde.Reflection

/-- The difference between two adjacent translates of a full-line walk kernel. -/
def rowDifference (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => (n.choose (j+1) : ℤ) - (n.choose j : ℤ)

private theorem adjacent_sum (n : ℕ) :
    ∑ j ∈ range (n+1), n.choose (j+1) * n.choose j = (2*n).choose (n+1) := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ' (fun x => n.choose x * n.choose (n+1-x)) (n+1)]
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_sub_add_right, Nat.choose_symm (Finset.mem_range_succ_iff.mp hj)]

private theorem central_split (n : ℕ) :
    (2*n).choose n = (2*n).choose (n+1) + catalan n := by
  have h1 := Nat.add_one_mul_choose_eq (2*n) n
  rw [Nat.choose_succ_succ] at h1
  have h2 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  nlinarith only [h1, h2]

/-- Exact whole-line difference energy, including both endpoints of the row. -/
theorem pascal_energy (n : ℕ) :
    ∑ j ∈ range (n+2), (rowDifference n j)^2 = 2 * (catalan n : ℤ) := by
  let b (j : ℕ) : ℤ := n.choose j
  have hs : ∑ j ∈ range (n+1), (b j)^2 = ((2*n).choose n : ℤ) := by
    dsimp [b]
    exact_mod_cast Nat.sum_range_choose_sq n
  have ht : (∑ j ∈ range (n+1), (b (j+1))^2)+1 = ((2*n).choose n : ℤ) := by
    have hz := Finset.sum_range_succ' (fun j => (b j)^2) (n+1)
    rw [Finset.sum_range_succ] at hz
    simpa [b, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), hs] using hz.symm.trans (by
      simpa [b, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] using hs)
  have hx : ∑ j ∈ range (n+1), b (j+1) * b j = ((2*n).choose (n+1) : ℤ) := by
    dsimp [b]
    exact_mod_cast adjacent_sum n
  have hc : ((2*n).choose n : ℤ) = ((2*n).choose (n+1) : ℤ) + (catalan n : ℤ) := by
    exact_mod_cast central_split n
  rw [Finset.sum_range_succ']
  change (∑ j ∈ range (n+1), (b (j+1)-b j)^2) + 1^2 = _
  have expand (j : ℕ) : (b (j+1)-b j)^2 = (b (j+1))^2 + (b j)^2 - 2*(b (j+1)*b j) := by ring
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- The two reflected samples use disjoint sites of the original integer lattice. -/
theorem reflected_energy_bound (S : Finset ℕ) (T : Finset ℤ) (h : ℤ) (g : ℤ → ℤ)
    (support : ∀ t ∉ T, g t = 0) :
    ∑ y ∈ S, (g ((y : ℤ)-h)-g (-(y : ℤ)-h-2))^2 ≤
      2 * ∑ t ∈ T, (g t)^2 := by
  let a (y : ℕ) : ℤ := (y : ℤ)-h
  let b (y : ℕ) : ℤ := -(y : ℤ)-h-2
  have ha : Function.Injective a := by intro i j hij; dsimp [a] at hij; omega
  have hb : Function.Injective b := by intro i j hij; dsimp [b] at hij; omega
  have disj : Disjoint (S.image a) (S.image b) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
    dsimp [a] at hi
    dsimp [b] at hj
    omega
  let U := S.image a ∪ S.image b
  have hsub : ∑ t ∈ U, (g t)^2 ≤ ∑ t ∈ T, (g t)^2 := by
    calc
      ∑ t ∈ U, (g t)^2 = ∑ t ∈ U ∩ T, (g t)^2 := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left ?_
        intro t ht hn
        have hout : t ∉ T := by simpa [ht] using hn
        simp [support t hout]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun t _ _ => sq_nonneg (g t))
  change ∑ y ∈ S, (g (a y)-g (b y))^2 ≤ _
  calc
    _ ≤ ∑ y ∈ S, 2*((g (a y))^2+(g (b y))^2) := by
      apply Finset.sum_le_sum
      intro y _
      nlinarith only [sq_nonneg (g (a y)+g (b y))]
    _ = 2*∑ t ∈ U, (g t)^2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_union disj,
        Finset.sum_image (fun _ _ _ _ he => ha he), Finset.sum_image (fun _ _ _ _ he => hb he)]
    _ ≤ _ := by linarith

/-- Signed lattice site corresponding to a Pascal column of the difference row. -/
def site (n j : ℕ) : ℤ := 2*(j : ℤ)-(n+1 : ℕ)

private theorem site_injective (n : ℕ) : Function.Injective (site n) := by
  intro i j h
  dsimp [site] at h
  omega

/-- The finite signed full-line kernel in physical (twice Pascal-column) coordinates. -/
def freeGradient (n : ℕ) (t : ℤ) : ℤ :=
  ∑ j ∈ range (n+2), if t = site n j then rowDifference n j else 0

private theorem freeGradient_site {n j : ℕ} (hj : j ∈ range (n+2)) :
    freeGradient n (site n j) = rowDifference n j := by
  unfold freeGradient
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have ne : site n j ≠ site n k := fun he => hk ((site_injective n he).symm)
    rw [if_neg ne]
  · exact fun hn => (hn hj).elim

/-- Ordinary unrestricted nearest-neighbour walk count at a signed displacement. -/
def freeCount (n : ℕ) (t : ℤ) : ℤ :=
  ∑ j ∈ range (n+1), if t = 2*(j : ℤ)-(n : ℤ) then (n.choose j : ℤ) else 0

private def rightTerm (n : ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  if t = site n j then (n.choose j : ℤ) else 0

private def leftTerm (n : ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  if t = site n (j+1) then (n.choose j : ℤ) else 0

private theorem count_plus (n : ℕ) (t : ℤ) :
    freeCount n (t+1) = ∑ j ∈ range (n+2), rightTerm n t j := by
  rw [Finset.sum_range_succ]
  have hend : rightTerm n t (n+1) = 0 := by simp [rightTerm]
  rw [hend, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have he : t + 1 = 2*(j : ℤ)-(n : ℤ) ↔ t = site n j := by dsimp [site]; omega
  simp only [rightTerm, he]

private theorem count_minus (n : ℕ) (t : ℤ) :
    freeCount n (t-1) = ∑ j ∈ range (n+1), leftTerm n t j := by
  apply Finset.sum_congr rfl
  intro j _
  have he : t - 1 = 2*(j : ℤ)-(n : ℤ) ↔ t = site n (j+1) := by dsimp [site]; omega
  simp only [leftTerm, he]

theorem freeCount_zero (t : ℤ) : freeCount 0 t = if t=0 then 1 else 0 := by
  simp [freeCount]

theorem freeCount_at (n j : ℕ) :
    freeCount n (2*(j:ℤ)-n) = (n.choose j : ℤ) := by
  unfold freeCount
  by_cases hj : j≤n
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have ne : 2*(j:ℤ)-n ≠ 2*(k:ℤ)-n := by omega
      simp [ne]
    · exact fun hj' => (hj' (Finset.mem_range_succ_iff.mpr hj)).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<j), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range_succ_iff.mp hk
    simp [show 2*(j:ℤ)-n ≠ 2*(k:ℤ)-n by omega]

theorem freeCount_neg (n : ℕ) (t : ℤ) : freeCount n (-t) = freeCount n t := by
  unfold freeCount
  rw [← Finset.sum_range_reflect (fun j => if t=2*(j : ℤ)-(n : ℤ) then (n.choose j : ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  simp only [Nat.add_sub_cancel, Nat.choose_symm hj', Nat.cast_sub hj']
  have he : -t=2*(j : ℤ)-(n : ℤ) ↔ t=2*((n : ℤ)-(j : ℤ))-(n : ℤ) := by omega
  simp only [he]

theorem freeCount_succ (n : ℕ) (t : ℤ) :
    freeCount (n+1) t = freeCount n (t+1) + freeCount n (t-1) := by
  rw [count_plus, count_minus, Finset.sum_range_succ' (rightTerm n t)]
  change (∑ j ∈ range (n+2), if t=site n j then ((n+1).choose j : ℤ) else 0) = _
  rw [Finset.sum_range_succ']
  have hx (j : ℕ) : (if t=site n (j+1) then ((n+1).choose (j+1) : ℤ) else 0) =
      rightTerm n t (j+1) + leftTerm n t j := by
    by_cases he : t=site n (j+1) <;> simp [he, rightTerm, leftTerm, Nat.choose_succ_succ, add_comm]
  simp_rw [hx]
  rw [Finset.sum_add_distrib]
  have h0 : (if t=site n 0 then ((n+1).choose 0 : ℤ) else 0) = rightTerm n t 0 := by simp [rightTerm]
  rw [h0]
  abel

theorem freeGradient_eq (n : ℕ) (t : ℤ) :
    freeGradient n t = freeCount n (t+1) - freeCount n (t-1) := by
  rw [count_plus, count_minus, Finset.sum_range_succ' (rightTerm n t),
    freeGradient, Finset.sum_range_succ']
  have hd (j : ℕ) : (if t=site n (j+1) then rowDifference n (j+1) else 0) =
      rightTerm n t (j+1) - leftTerm n t j := by
    by_cases he : t=site n (j+1) <;> simp [rightTerm, leftTerm, he, rowDifference]
  simp_rw [hd]
  rw [Finset.sum_sub_distrib]
  have h0 : (if t=site n 0 then rowDifference n 0 else 0) = rightTerm n t 0 := by
    simp [rightTerm, rowDifference]
  rw [h0]
  abel

/-- Reflect the endpoint in the killing site -1. -/
def ballotCount (n : ℕ) (h y : ℤ) : ℤ :=
  freeCount n (y-h) - freeCount n (-y-2-h)

theorem ballotCount_even_origin (n : ℕ) : ballotCount (2*n) 0 0 = (catalan n : ℤ) := by
  have hzero := freeCount_at (2*n) n
  have htwo := freeCount_at (2*n) (n+1)
  rw [show 2*(n:ℤ)-((2*n:ℕ):ℤ)=0 by omega] at hzero
  rw [show 2*((n+1:ℕ):ℤ)-((2*n:ℕ):ℤ)=2 by omega] at htwo
  have hs : ((2*n).choose n : ℤ) = ((2*n).choose (n+1) : ℤ) + (catalan n : ℤ) := by
    exact_mod_cast central_split n
  simpa [ballotCount, freeCount_neg (2*n) 2, hzero, htwo] using (sub_eq_of_eq_add' hs)

theorem ballotCount_minus_one (n : ℕ) (y : ℤ) : ballotCount n (-1) y = 0 := by
  unfold ballotCount
  rw [show -y-2-(-1) = -(y-(-1)) by ring, freeCount_neg, sub_self]

theorem ballotCount_zero (h y : ℤ) (hh : 0≤h) (hy : 0≤y) :
    ballotCount 0 h y = if h=y then 1 else 0 := by
  simp only [ballotCount, freeCount_zero]
  have hneg : -y-2-h ≠ 0 := by omega
  have he : y-h=0 ↔ h=y := by omega
  simp only [hneg, if_false, sub_zero, he]

theorem ballotCount_succ (n : ℕ) (h y : ℤ) :
    ballotCount (n+1) h y = ballotCount n (h+1) y + ballotCount n (h-1) y := by
  simp only [ballotCount, freeCount_succ]
  ring_nf

theorem ballot_row_difference (n : ℕ) (h y : ℤ) :
    ballotCount n (h-1) y - ballotCount n (h+1) y =
      freeGradient n (y-h) - freeGradient n (-y-h-2) := by
  simp only [ballotCount, freeGradient_eq]
  ring_nf

/-- With an explicit row, the reflection bound has no support or norm assumptions. -/
theorem reflected_pascal_energy (n : ℕ) (h : ℤ) (S : Finset ℕ) :
    ∑ y ∈ S, (freeGradient n ((y : ℤ)-h)-freeGradient n (-(y : ℤ)-h-2))^2 ≤
      4*(catalan n : ℤ) := by
  let T := (range (n+2)).image (site n)
  have support (t : ℤ) (ht : t ∉ T) : freeGradient n t = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have ne : t ≠ site n j := fun he => ht (Finset.mem_image.mpr ⟨j,hj,he.symm⟩)
    simp [ne]
  have h := reflected_energy_bound S T h (freeGradient n) support
  have energy : ∑ t ∈ T, (freeGradient n t)^2 = 2*(catalan n : ℤ) := by
    rw [Finset.sum_image (fun _ _ _ _ he => site_injective n he)]
    calc _ = ∑ j ∈ range (n+2), (rowDifference n j)^2 := by
           apply Finset.sum_congr rfl
           intro j hj
           rw [freeGradient_site hj]
         _ = _ := pascal_energy n
  rw [energy] at h
  linarith

/-- Half-line ballot rows at the two neighbours of a height. -/
theorem ballot_energy (n : ℕ) (h : ℤ) (S : Finset ℕ) :
    ∑ y ∈ S, (ballotCount n ((h : ℤ)-1) y - ballotCount n ((h : ℤ)+1) y)^2 ≤
      4*(catalan n : ℤ) := by
  simpa only [ballot_row_difference] using reflected_pascal_energy n h S

theorem freeGradient_neg (n : ℕ) (t : ℤ) : freeGradient n (-t) = -freeGradient n t := by
  simp only [freeGradient_eq]
  rw [show -t+1 = -(t-1) by ring, show -t-1 = -(t+1) by ring, freeCount_neg, freeCount_neg]
  ring

private theorem prefix_gradient (n : ℕ) (y : ℤ) :
    ballotCount n 0 y = -freeGradient n (y+1) := by
  simp only [ballotCount, freeGradient_eq, sub_zero]
  rw [show -y-2 = -(y+1+1) by ring, freeCount_neg, show y+1-1=y by ring]
  ring

/-- The origin ballot row has at most half of the whole-line energy. -/
theorem prefix_energy (n : ℕ) (S : Finset ℕ) :
    ∑ y ∈ S, (ballotCount n 0 y)^2 ≤ (catalan n : ℤ) := by
  have he := reflected_pascal_energy n (-1) S
  have step (y : ℕ) : (freeGradient n ((y : ℤ)-(-1))-freeGradient n (-(y : ℤ)-(-1)-2))^2 =
      4*(ballotCount n 0 y)^2 := by
    rw [show (y : ℤ)-(-1) = y+1 by ring, show -(y : ℤ)-(-1)-2 = -(y+1) by ring,
      freeGradient_neg, prefix_gradient]
    ring
  simp_rw [step] at he
  rw [← Finset.mul_sum] at he
  linarith

private theorem sum_nonnegative_sites (S : Finset ℤ) (hS : ∀ y ∈ S, 0≤y) (f : ℤ → ℤ) :
    (∑ y ∈ S.image Int.toNat, f y) = ∑ y ∈ S, f y := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro y hy
    rw [Int.toNat_of_nonneg (hS y hy)]
  · intro a ha b hb he
    have := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa [Int.toNat_of_nonneg (hS a ha), Int.toNat_of_nonneg (hS b hb)] using this

theorem ballot_energy_int (n : ℕ) (h : ℤ) (S : Finset ℤ) (hS : ∀ y ∈ S, 0≤y) :
    ∑ y ∈ S, (ballotCount n (h-1) y - ballotCount n (h+1) y)^2 ≤
    4*(catalan n : ℤ) := by
  rw [← sum_nonnegative_sites S hS]
  exact ballot_energy n h _

theorem prefix_energy_int (n : ℕ) (S : Finset ℤ) (hS : ∀ y ∈ S, 0≤y) :
    ∑ y ∈ S, (ballotCount n 0 y)^2 ≤ (catalan n : ℤ) := by
  rw [← sum_nonnegative_sites S hS]
  exact prefix_energy n _

/-- The full bounded cut expression: both the prefix and suffix rows are
explicit reflection-principle binomial counts. Cutoffs may depend on the mark. -/
theorem weighted_ballot_convolution (n : ℕ) (H : ℕ × ℕ → Finset ℕ)
    (S : ℕ × ℕ → ℕ → Finset ℕ) :
    ∑ ij ∈ antidiagonal n, ∑ h ∈ H ij, (ballotCount ij.1 0 h)^2 *
        (∑ y ∈ S ij h, (ballotCount ij.2 ((h : ℤ)-1) y-
          ballotCount ij.2 ((h : ℤ)+1) y)^2) ≤ 4*(catalan (n+1) : ℤ) := by
  calc
    _ ≤ ∑ ij ∈ antidiagonal n, 4*(catalan ij.2 : ℤ)*(catalan ij.1 : ℤ) := by
      apply Finset.sum_le_sum
      intro ij _
      calc
        _ ≤ ∑ h ∈ H ij, (4*(catalan ij.2 : ℤ))*(ballotCount ij.1 0 h)^2 := by
          apply Finset.sum_le_sum
          intro h _
          rw [mul_comm (4*_)]
          exact mul_le_mul_of_nonneg_left (ballot_energy ij.2 h _) (sq_nonneg _)
        _ = _ := Finset.mul_sum .. |>.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (prefix_energy ij.1 _) (by positivity)
    _ = 4 * ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ)*(catalan ij.2 : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      ring
    _ = _ := by exact_mod_cast congrArg (fun t : ℕ => 4*t) (catalan_succ' n).symm

/-- Sum the explicit local bound over all possible cut times. -/
theorem reflected_catalan_convolution (n : ℕ) (height : ℕ × ℕ → ℕ)
    (sites : ℕ × ℕ → Finset ℕ) :
    ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ) *
        (∑ y ∈ sites ij, (freeGradient ij.2 ((y : ℤ)-height ij)-
          freeGradient ij.2 (-(y : ℤ)-height ij-2))^2) ≤ 4*(catalan (n+1) : ℤ) := by
  calc
    _ ≤ ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ)*(4*(catalan ij.2 : ℤ)) := by
      apply Finset.sum_le_sum
      intro ij _
      exact mul_le_mul_of_nonneg_left (reflected_pascal_energy _ _ _) (by positivity)
    _ = 4 * ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ)*(catalan ij.2 : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      ring
    _ = _ := by exact_mod_cast congrArg (fun t : ℕ => 4*t) (catalan_succ' n).symm

end Elizalde.Reflection
