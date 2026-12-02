import Folding

/-! First-order insertion of common and separating edges and the exact signed energy. -/

namespace Elizalde.Folding

open OMA.S_arxiv_2002_12874
open scoped BigOperators

abbrev ScalarFamily := Position → ℚ

def unweighted (f : ScalarFamily) (v : Position) : ℚ :=
  ∑ b : Move, if quadrant (next v b) then f (next v b) else 0

def insertMark (f : ScalarFamily) (v : Position) : ℚ :=
  ∑ b : Move, if quadrant (next v b) ∧ diagonal v ∧ diagonal (next v b)
    then f (next v b) else 0

def diagonalIndicator (v : Position) : ℚ := if diagonal v then 1 else 0

noncomputable def value (f : Position → Weight) (v : Position) : ℚ := (f v).eval 1

noncomputable def slope (f : Position → Weight) (v : Position) : ℚ :=
  (f v).derivative.eval 1

theorem value_transfer (f : Position → Weight) :
    value (transfer f) = unweighted (value f) := by
  funext v
  unfold value transfer unweighted
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all

theorem slope_transfer (f : Position → Weight) :
    slope (transfer f) = unweighted (slope f) + insertMark (value f) := by
  funext v
  simp only [slope, transfer, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    unweighted, Pi.add_apply, insertMark, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all [value, Polynomial.derivative_mul, add_comm]

theorem value_iterate (n : ℕ) (f : Position → Weight) :
    value (transfer^[n] f) = unweighted^[n] (value f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', value_transfer, ih]

theorem unweighted_zero : unweighted 0 = 0 := by
  funext v
  simp [unweighted]

theorem unweighted_sum {ι : Type*} (I : Finset ι) (f : ι → ScalarFamily) :
    unweighted (∑ i ∈ I, f i) = ∑ i ∈ I, unweighted (f i) := by
  classical
  funext v
  simp only [unweighted, Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : quadrant (next v b) <;> simp [h]

theorem value_acceptDiagonal : value acceptDiagonal = diagonalIndicator := by
  funext v
  simp only [value, acceptDiagonal, diagonalIndicator]
  split_ifs <;> simp

theorem slope_acceptDiagonal : slope acceptDiagonal = 0 := by
  funext v
  simp only [slope, acceptDiagonal]
  split_ifs <;> simp

/-- Insert the marked edge after an unweighted prefix of length i. -/
theorem slope_iterate_diagonal (n : ℕ) :
    slope (transfer^[n] acceptDiagonal) =
      ∑ i ∈ Finset.range n, unweighted^[i] (insertMark
        (unweighted^[n-1-i] diagonalIndicator)) := by
  induction n with
  | zero => simpa using slope_acceptDiagonal
  | succ n ih =>
    rw [Function.iterate_succ_apply', slope_transfer, ih, unweighted_sum, value_iterate,
      value_acceptDiagonal, Finset.sum_range_succ']
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [Function.iterate_succ_apply']
      have hi : n+1-1-(i+1) = n-1-i := by omega
      rw [hi]

theorem totalMarks_eq_insertions (n : ℕ) :
    (totalMarks n : ℚ) = ∑ i ∈ Finset.range n,
      (unweighted^[i] (insertMark (unweighted^[n-1-i] diagonalIndicator))) (0,0) := by
  rw [← marked_coefficient, coeff_eq_transfer]
  simpa [slope, Finset.sum_apply] using
    congrFun (slope_iterate_diagonal n) (0,0)

abbrev Row := ℤ →₀ ℚ

noncomputable def inner (x y : Row) : ℚ := x.sum (fun j a => a * y j)

theorem inner_of_support {S : Finset ℤ} (x y : Row) (hx : x.support ⊆ S) :
    inner x y = ∑ j ∈ S, x j * y j := by
  apply Finset.sum_subset hx
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]

theorem inner_add_left (a b c : Row) : inner (a+b) c = inner a c + inner b c := by
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

theorem inner_add_right (a b c : Row) : inner a (b+c) = inner a b + inner a c := by
  simp [inner, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem inner_sub_left (a b c : Row) : inner (a-b) c = inner a c - inner b c := by
  apply eq_sub_of_add_eq
  rw [← inner_add_left, sub_add_cancel]

theorem inner_sub_right (a b c : Row) : inner a (b-c) = inner a b - inner a c := by
  apply eq_sub_of_add_eq
  rw [← inner_add_right, sub_add_cancel]

@[simp] theorem inner_zero_left (v : Row) : inner 0 v = 0 := by simp [inner]
@[simp] theorem inner_zero_right (v : Row) : inner v 0 = 0 := by simp [inner]

theorem inner_gate (P Q : Prop) [Decidable P] [Decidable Q] (a b : Row) :
    inner (if P then a else 0) (if Q then b else 0) =
      if P ∧ Q then inner a b else 0 := by split_ifs <;> simp_all

theorem inner_difference_nonneg (a b : Row) :
    0 ≤ inner a a + inner b b - inner a b - inner b a := by
  let s := a.support ∪ b.support
  have ha : a.support ⊆ s := Finset.subset_union_left
  have hb : b.support ⊆ s := Finset.subset_union_right
  rw [inner_of_support a a ha, inner_of_support b b hb,
    inner_of_support a b ha, inner_of_support b a hb, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i _
  nlinarith [sq_nonneg (a i - b i)]

noncomputable def heat : ℕ → ℤ → Row
  | 0, h => Finsupp.single h 1
  | l+1, h =>
    (if 0 ≤ h+1 then heat l (h+1) else 0) +
    (if 0 ≤ h-1 then heat l (h-1) else 0)

theorem kernel_as_inner (l : ℕ) (v : Position) :
    (unweighted^[l] diagonalIndicator) v = inner (heat l v.1) (heat l v.2) := by
  induction l generalizing v with
  | zero =>
    obtain ⟨a,b⟩ := v
    by_cases h : a=b <;> simp [diagonalIndicator, diagonal, inner, heat, Finsupp.single_apply, h]
  | succ l ih =>
    obtain ⟨a,b⟩ := v
    rw [Function.iterate_succ_apply']
    simp only [unweighted, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
      if_false, if_true, ih, heat, quadrant, inner_add_left, inner_add_right, inner_gate,
      sub_eq_add_neg]
    ring

def insertSeparation (f : ScalarFamily) (v : Position) : ℚ :=
  ∑ b : Move, if quadrant (next v b) ∧ diagonal v ∧ ¬ diagonal (next v b)
    then f (next v b) else 0

noncomputable def rowOrZero (l : ℕ) (h : ℤ) : Row := if 0 ≤ h then heat l h else 0

/-- The difference between the two local insertion kernels is the energy
of two adjacent admissible continuations. The lower row at height -1 is zero. -/
theorem signed_insertion_diagonal (l : ℕ) (h : ℤ) :
    insertMark (unweighted^[l] diagonalIndicator) (h,h) -
      insertSeparation (unweighted^[l] diagonalIndicator) (h,h) =
      inner (rowOrZero l (h+1) - rowOrZero l (h-1))
            (rowOrZero l (h+1) - rowOrZero l (h-1)) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [insertSeparation, insertMark, Fintype.sum_prod_type, Fintype.sum_bool,
    next, step, Bool.false_eq_true, if_false, if_true, diagonal, quadrant, kernel_as_inner,
    rowOrZero, sub_eq_add_neg]
  have hne : h+1 ≠ h+(-1) := by omega
  by_cases hu : 0 ≤ h+1 <;> by_cases hd : 0 ≤ h+(-1) <;>
    simp [hu, hd, hne, hne.symm]
  ring

/-- For every starting pair, the signed contribution of matching versus
separating at the next step is a squared norm on the common-height diagonal. -/
theorem insertSeparation_le_insertMark (l : ℕ) (v : Position) :
    insertSeparation (unweighted^[l] diagonalIndicator) v ≤
      insertMark (unweighted^[l] diagonalIndicator) v := by
  obtain ⟨a,b⟩ := v
  by_cases hab : a=b
  · subst b
    rw [← sub_nonneg, signed_insertion_diagonal]
    apply Finset.sum_nonneg
    intro j _
    exact mul_self_nonneg _
  · simp [insertSeparation, insertMark, diagonal, hab]

theorem unweighted_mono {f g : ScalarFamily} (h : f ≤ g) : unweighted f ≤ unweighted g := by
  intro v
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · exact h _
  · exact le_rfl

theorem sum_separation_insertions_le (n : ℕ) :
    (∑ i ∈ Finset.range n, (unweighted^[i] (insertSeparation
      (unweighted^[n-1-i] diagonalIndicator))) (0,0)) ≤ totalMarks n := by
  rw [totalMarks_eq_insertions]
  apply Finset.sum_le_sum
  intro i _
  exact (show Monotone unweighted from fun _ _ h => unweighted_mono h).iterate i
    (insertSeparation_le_insertMark (n-1-i)) (0,0)

noncomputable def rowSum (a : Row) (f : ℤ → ℚ) : ℚ := a.sum (fun i m => m * f i)

noncomputable def contract (a b : Row) (f : ScalarFamily) : ℚ :=
  rowSum a fun i => rowSum b fun j => f (i,j)

theorem rowSum_add (a b : Row) (f : ℤ → ℚ) :
    rowSum (a+b) f = rowSum a f + rowSum b f :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)

theorem rowSum_add_test (a : Row) (f g : ℤ → ℚ) :
    rowSum a (fun i => f i + g i) = rowSum a f + rowSum a g := by
  simp [rowSum, Finsupp.sum, mul_add, Finset.sum_add_distrib]

theorem contract_add_left (a b c : Row) (f : ScalarFamily) :
    contract (a+b) c f = contract a c f + contract b c f := rowSum_add ..

theorem contract_add_right (a b c : Row) (f : ScalarFamily) :
    contract a (b+c) f = contract a b f + contract a c f := by
  simp only [contract, rowSum_add, rowSum_add_test]

theorem contract_gate (P Q : Prop) [Decidable P] [Decidable Q] (a b : Row) (f : ScalarFamily) :
    contract (if P then a else 0) (if Q then b else 0) f =
      if P ∧ Q then contract a b f else 0 := by
  split_ifs <;> simp_all [contract, rowSum]

/-- Separate the two independent prefixes at an arbitrary cut. -/
theorem unweighted_as_contract (l : ℕ) (f : ScalarFamily) (v : Position) :
    (unweighted^[l] f) v = contract (heat l v.1) (heat l v.2) f := by
  induction l generalizing v with
  | zero => simp [contract, rowSum, heat]
  | succ l ih =>
    obtain ⟨a,b⟩ := v
    rw [Function.iterate_succ_apply']
    simp only [unweighted, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
      if_false, if_true, ih, heat, quadrant, contract_add_left, contract_add_right,
      contract_gate, sub_eq_add_neg]
    ring

theorem contract_supported_diagonal (v : Row) (f : ScalarFamily)
    (hf : ∀ a b, a ≠ b → f (a,b) = 0) :
    contract v v f = ∑ h ∈ v.support, v h ^ 2 * f (h,h) := by
  unfold contract rowSum Finsupp.sum
  apply Finset.sum_congr rfl
  intro i hi
  change v i * (∑ j ∈ v.support, v j * f (i,j)) = v i ^ 2 * f (i,i)
  rw [Finset.sum_eq_single_of_mem i hi]
  · ring
  · intro j _ hj
    simp [hf i j hj.symm]

theorem unweighted_sub (f g : ScalarFamily) :
    unweighted (f-g) = unweighted f - unweighted g := by
  funext v
  simp only [unweighted, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp

theorem unweighted_iterate_sub (i : ℕ) (f g : ScalarFamily) :
    unweighted^[i] (f-g) = unweighted^[i] f - unweighted^[i] g := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, unweighted_sub]

/-- Exact signed count as a finite sum of nonnegative kernel energies. -/
theorem signed_insertions_energy (n : ℕ) :
    (totalMarks n : ℚ) - (∑ i ∈ Finset.range n, (unweighted^[i] (insertSeparation
      (unweighted^[n-1-i] diagonalIndicator))) (0,0)) =
    ∑ i ∈ Finset.range n, ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 *
      inner (rowOrZero (n-1-i) (h+1) - rowOrZero (n-1-i) (h-1))
            (rowOrZero (n-1-i) (h+1) - rowOrZero (n-1-i) (h-1)) := by
  rw [totalMarks_eq_insertions, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let f := unweighted^[n-1-i] diagonalIndicator
  change ((unweighted^[i] (insertMark f) - unweighted^[i] (insertSeparation f)) (0,0)) = _
  rw [← unweighted_iterate_sub, unweighted_as_contract]
  have hoff (a b : ℤ) (hab : a ≠ b) : (insertMark f - insertSeparation f) (a,b) = 0 := by
    simp [insertMark, insertSeparation, diagonal, hab]
  rw [contract_supported_diagonal _ _ hoff]
  apply Finset.sum_congr rfl
  intro h _
  rw [Pi.sub_apply, signed_insertion_diagonal]

/-- Total number of insertions of a separating step into a nonnegative pair
of paths which starts at zero and ends on the diagonal. -/
def separationTotal (n : ℕ) : ℚ := ∑ i ∈ Finset.range n,
  (unweighted^[i] (insertSeparation (unweighted^[n-1-i] diagonalIndicator))) (0,0)

theorem separationTotal_le (n : ℕ) : separationTotal n ≤ (totalMarks n : ℚ) :=
  sum_separation_insertions_le n

end Elizalde.Folding
