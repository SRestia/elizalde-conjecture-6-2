import BallotBridge

/-! The weight on a separation at the next step. At weight one the folded
kernel counts Catalan excursions. Its derivative counts marked separations. -/

noncomputable section
namespace Elizalde.Wedge

open OMA.S_arxiv_2002_12874 Elizalde.Folding
open scoped BigOperators

def sepTransfer (f : Position → Weight) (v : Position) : Weight :=
  ∑ b : Move, if quadrant (next v b) then
      (if diagonal v ∧ ¬diagonal (next v b) then Polynomial.X else 1) * f (next v b)
    else 0

def walks (n : ℕ) := sepTransfer^[n] acceptDiagonal

theorem value_sepTransfer (f : Position → Weight) :
    value (sepTransfer f) = unweighted (value f) := by
  funext v
  unfold value sepTransfer unweighted
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all

theorem slope_sepTransfer (f : Position → Weight) :
    Folding.slope (sepTransfer f) = unweighted (Folding.slope f) + insertSeparation (value f) := by
  funext v
  simp only [Folding.slope, sepTransfer, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    unweighted, Pi.add_apply, insertSeparation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all [value, Polynomial.derivative_mul, add_comm]

theorem walks_value (n : ℕ) :
    value (walks n) = unweighted^[n] diagonalIndicator := by
  induction n with
  | zero => exact value_acceptDiagonal
  | succ n ih =>
    rw [walks, Function.iterate_succ_apply']
    change value (sepTransfer (walks n)) = _
    rw [value_sepTransfer, ih, Function.iterate_succ_apply']

theorem walks_value_origin (n : ℕ) : (walks n (0,0)).eval 1 = (catalan n : ℚ) := by
  change value (walks n) (0,0) = _
  rw [walks_value, kernel_as_inner]
  exact (show Folding.inner (heat n 0) (heat n 0) =
    ∑ h ∈ (heat n 0).support, (heat n 0 h)^2 by simp [Folding.inner, Finsupp.sum, pow_two]).trans
    (prefix_energy_exact n)

theorem walks_slope_origin (n : ℕ) :
    (walks n (0,0)).derivative.eval 1 = separationTotal n := by
  have hm (k : ℕ) : Folding.slope (walks k) =
      ∑ i ∈ Finset.range k, unweighted^[i] (insertSeparation
        (unweighted^[k-1-i] diagonalIndicator)) := by
    induction k with
    | zero => simpa [walks] using slope_acceptDiagonal
    | succ k ih =>
      rw [walks, Function.iterate_succ_apply']
      change Folding.slope (sepTransfer (walks k)) = _
      rw [slope_sepTransfer, ih, unweighted_sum, walks_value, Finset.sum_range_succ']
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.iterate_succ_apply']
      have hi : k+1-1-(i+1) = k-1-i := by omega
      rw [hi]
  simpa [Folding.slope, separationTotal, Finset.sum_apply] using congrFun (hm n) (0,0)

end Elizalde.Wedge
