import OMAStatements.S_arxiv_2002_12874

/-!
# Folding a Dyck word at the midpoint

The coefficients of the official series are weighted counts of pairs of
nonnegative walks with a common final height. A common edge requires agreement
at both endpoints.
-/

namespace Elizalde.Folding

open OMA.S_arxiv_2002_12874
open scoped BigOperators

abbrev Word (m : ℕ) := Fin m → Bool
abbrev Pair (n : ℕ) := Word n × Word n

def step (b : Bool) : ℤ := if b then 1 else -1

def altitude {m : ℕ} (w : Word m) (k : ℕ) : ℤ :=
  ∑ i : Fin m, if i.val < k then step (w i) else 0

@[simp] theorem altitude_zero {m : ℕ} (w : Word m) : altitude w 0 = 0 := by
  simp [altitude]

theorem altitude_succ {m k : ℕ} (w : Word m) (hk : k < m) :
    altitude w (k + 1) = altitude w k + step (w ⟨k, hk⟩) := by
  let v : Fin m := ⟨k, hk⟩
  calc
    altitude w (k + 1) = ∑ i : Fin m,
        ((if i.val < k then step (w i) else 0) +
          (if i = v then step (w v) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : i = v
      · subst i
        simp [v]
      · have hv : i.val ≠ k := fun h => he (Fin.ext h)
        by_cases hl : i.val < k
        · simp [he, hl, Nat.lt_succ_of_lt hl]
        · have hn : ¬ i.val < k + 1 := by omega
          simp [he, hl, hn]
    _ = _ := by simp [Finset.sum_add_distrib, altitude, v]

theorem altitude_full {n : ℕ} (w : Word (2 * n)) (k : ℕ) :
    altitude w k = height w k := rfl

/-- Read the left half forwards and read the right half backwards,
interchanging up and down steps. -/
def fold {n : ℕ} (w : Word (2 * n)) : Pair n :=
  (fun i => w ⟨i.val, by omega⟩,
   fun i => !(w ⟨2 * n - (i.val + 1), by omega⟩))

def unfoldPair {n : ℕ} (p : Pair n) (i : Fin (2 * n)) : Bool :=
  if h : i.val < n then p.1 ⟨i.val, h⟩
  else !(p.2 ⟨2 * n - (i.val + 1), by omega⟩)

@[simp] theorem unfold_fold {n : ℕ} (w : Word (2 * n)) :
    unfoldPair (fold w) = w := by
  funext i
  by_cases h : i.val < n
  · simp [unfoldPair, fold, h]
  · have hi : (⟨2*n-(2*n-(i.val+1)+1), by omega⟩ : Fin (2*n)) = i :=
      Fin.ext (by change 2*n-(2*n-(i.val+1)+1) = i.val; omega)
    simp [unfoldPair, fold, h, hi]

@[simp] theorem fold_unfold {n : ℕ} (p : Pair n) :
    fold (unfoldPair p) = p := by
  apply Prod.ext
  · funext i
    simp [fold, unfoldPair]
  · funext i
    have h : ¬ 2 * n - (i.val + 1) < n := by omega
    have hi : (⟨2*n-(2*n-(i.val+1)+1), by omega⟩ : Fin n) = i :=
      Fin.ext (by change 2*n-(2*n-(i.val+1)+1) = i.val; omega)
    simp [fold, unfoldPair, h, hi]

def wordEquiv (n : ℕ) : Word (2 * n) ≃ Pair n where
  toFun := fold
  invFun := unfoldPair
  left_inv := unfold_fold
  right_inv := fold_unfold

theorem left_altitude {n : ℕ} (w : Word (2 * n)) {k : ℕ} (hk : k ≤ n) :
    altitude (fold w).1 k = altitude w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [altitude_succ _ (show k < n by omega), altitude_succ _ (show k < 2*n by omega),
        ih (by omega)]
    rfl

theorem right_altitude {n : ℕ} (w : Word (2 * n)) {k : ℕ} (hk : k ≤ n) :
    altitude (fold w).2 k + altitude w (2*n) = altitude w (2*n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (show k ≤ n by omega)
    have hfull := altitude_succ w (show 2*n-(k+1) < 2*n by omega)
    have hi : 2*n-(k+1)+1 = 2*n-k := by omega
    rw [hi] at hfull
    rw [altitude_succ _ (show k < n by omega)]
    have hstep : step ((fold w).2 ⟨k, by omega⟩) =
        - step (w ⟨2*n-(k+1), by omega⟩) := by
      simp only [fold]
      cases w ⟨2*n-(k+1), by omega⟩ <;> decide
    omega

def Admissible {n : ℕ} (p : Pair n) : Prop :=
  altitude p.1 n = altitude p.2 n ∧
  (∀ k ≤ n, 0 ≤ altitude p.1 k) ∧ (∀ k ≤ n, 0 ≤ altitude p.2 k)

theorem dyck_iff_fold {n : ℕ} (w : Word (2*n)) :
    IsDyck w ↔ Admissible (fold w) := by
  change (altitude w (2*n) = 0 ∧ ∀ k ≤ 2*n, 0 ≤ altitude w k) ↔ _
  have hl := left_altitude w (k := n) (by omega)
  have hr := right_altitude w (k := n) (by omega)
  have hn : 2*n-n = n := by omega
  rw [hn] at hr
  constructor
  · rintro ⟨hclosed, hpos⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      rw [left_altitude w hk]
      exact hpos k (by omega)
    · intro k hk
      have hright := right_altitude w hk
      have hp := hpos (2*n-k) (by omega)
      omega
  · rintro ⟨he, hp, hq⟩
    have hclosed : altitude w (2*n) = 0 := by omega
    refine ⟨hclosed, ?_⟩
    intro k hk
    by_cases h : k ≤ n
    · rw [← left_altitude w h]
      exact hp k h
    · have hkn : 2*n-k ≤ n := by omega
      have hright := right_altitude w hkn
      have hback : 2*n-(2*n-k) = k := by omega
      rw [hback] at hright
      have hpos := hq _ hkn
      omega

/-- The weight for a pair is its number of coincident edges. -/
def commonEdges {n : ℕ} (p : Pair n) : ℕ :=
  ((Finset.range n).filter fun k => altitude p.1 k = altitude p.2 k ∧
    altitude p.1 (k+1) = altitude p.2 (k+1)).card

theorem symmetry_eq_commonEdges {n : ℕ} (w : Word (2*n)) (hw : IsDyck w) :
    symmetryDegree w = commonEdges (fold w) := by
  have hclosed : altitude w (2*n) = 0 := hw.1
  have ham {k : ℕ} (hk : k ≤ n) : altitude (fold w).2 k = altitude w (2*n-k) := by
    simpa [hclosed] using right_altitude w hk
  unfold symmetryDegree commonEdges
  congr 1
  apply Finset.filter_congr
  intro k hk
  have h : k < n := Finset.mem_range.mp hk
  rw [left_altitude w (by omega : k ≤ n), left_altitude w (by omega : k+1 ≤ n),
    ham (by omega : k ≤ n), ham (by omega : k+1 ≤ n)]
  rfl

/-- A weight-preserving equivalence of the two finite combinatorial models. -/
def dyckEquiv (n : ℕ) :
    {w : Word (2*n) // IsDyck w} ≃ {p : Pair n // Admissible p} where
  toFun w := ⟨fold w.val, (dyck_iff_fold w.val).mp w.property⟩
  invFun p := ⟨unfoldPair p.val, (dyck_iff_fold _).mpr (by simp [p.property])⟩
  left_inv w := Subtype.ext (unfold_fold w.val)
  right_inv p := Subtype.ext (fold_unfold p.val)

open Classical in
/-- All coefficients, including semilength zero, are weighted diagonal-endpoint
counts of pairs of nonnegative simple walks. -/
theorem coeff_eq_folded (n : ℕ) :
    PowerSeries.coeff n dyckSeries =
      ∑ p ∈ Finset.univ.filter (Admissible (n := n)),
        (Polynomial.X : Weight) ^ commonEdges p := by
  classical
  rw [dyckSeries, PowerSeries.coeff_mk, Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv (wordEquiv n)
  intro w
  change (if IsDyck w then (Polynomial.X : Weight) ^ symmetryDegree w else 0) =
      (if Admissible (fold w) then (Polynomial.X : Weight) ^ commonEdges (fold w) else 0)
  by_cases hw : IsDyck w
  · simp [hw, (dyck_iff_fold w).mp hw, symmetry_eq_commonEdges w hw]
  · have hp : ¬ Admissible (fold w) := fun h => hw ((dyck_iff_fold w).mpr h)
    simp [hw, hp]

/-- The number of Dyck paths with one distinguished symmetric edge. -/
noncomputable def totalMarks (n : ℕ) : ℕ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (IsDyck (n := n)), symmetryDegree w

theorem marked_coefficient (n : ℕ) :
    (Polynomial.derivative (PowerSeries.coeff n dyckSeries)).eval 1 =
      (totalMarks n : ℚ) := by
  classical
  simp [dyckSeries, totalMarks, Polynomial.derivative_X_pow, Polynomial.eval_finsetSum]

/-- The word consisting of \(n\) up steps followed by \(n\) down steps. -/
def mountain (n : ℕ) : Word (2*n) :=
  unfoldPair ((fun _ => true), (fun _ => true))

theorem mountain_dyck (n : ℕ) : IsDyck (mountain n) := by
  apply (dyck_iff_fold _).mpr
  rw [mountain, fold_unfold]
  have hpos (k : ℕ) : 0 ≤ altitude (fun _ : Fin n => true) k := by
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [step]
  exact ⟨rfl, fun k _ => hpos k, fun k _ => hpos k⟩

theorem mountain_degree (n : ℕ) : symmetryDegree (mountain n) = n := by
  rw [symmetry_eq_commonEdges _ (mountain_dyck n), mountain, fold_unfold]
  simp [commonEdges]

theorem le_totalMarks (n : ℕ) : n ≤ totalMarks n := by
  classical
  have hmem : mountain n ∈ Finset.univ.filter (IsDyck (n := n)) := by
    simp [mountain_dyck]
  calc
    n = symmetryDegree (mountain n) := (mountain_degree n).symm
    _ ≤ totalMarks n := Finset.single_le_sum (f := symmetryDegree) (fun _ _ => Nat.zero_le _) hmem

theorem totalMarks_pos {n : ℕ} (hn : 0 < n) : 0 < totalMarks n :=
  hn.trans_le (le_totalMarks n)

theorem totalMarks_le (n : ℕ) : totalMarks n ≤ n * 4^n := by
  classical
  let S := Finset.univ.filter (IsDyck (n := n))
  have hdeg (w : Word (2*n)) : symmetryDegree w ≤ n := by
    simpa [symmetryDegree] using
      (Finset.card_filter_le (Finset.range n) (fun k =>
        height w k = height w (2*n-k) ∧ height w (k+1) = height w (2*n-(k+1))))
  calc
    totalMarks n ≤ ∑ _w ∈ S, n := Finset.sum_le_sum (fun w _ => hdeg w)
    _ = S.card * n := by simp
    _ ≤ (Finset.univ : Finset (Word (2*n))).card * n :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = 2^(2*n) * n := by simp [Word]
    _ = n * 4^n := by rw [pow_mul]; exact Nat.mul_comm _ _

@[simp] theorem totalMarks_zero : totalMarks 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using totalMarks_le 0)

abbrev Position := ℤ × ℤ
abbrev Move := Bool × Bool

def next (v : Position) (b : Move) : Position :=
  (v.1 + step b.1, v.2 + step b.2)

abbrev quadrant (v : Position) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2

def position {n : ℕ} (p : Pair n) (k : ℕ) : Position :=
  (altitude p.1 k, altitude p.2 k)

def positive {n : ℕ} (p : Pair n) : Prop := ∀ k ≤ n, quadrant (position p k)

def snoc {n : ℕ} (p : Pair n) (b : Move) : Pair (n+1) :=
  (Fin.snoc p.1 b.1, Fin.snoc p.2 b.2)

theorem altitude_snoc_prefix {n k : ℕ} (w : Word n) (b : Bool) (hk : k ≤ n) :
    altitude (Fin.snoc w b : Word (n+1)) k = altitude w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k < n := by omega
    rw [altitude_succ _ (show k < n+1 by omega), altitude_succ _ h, ih (by omega)]
    exact congrArg (fun t => altitude w k + step t)
      (Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Bool) b w ⟨k,h⟩)

theorem position_snoc_prefix {n k : ℕ} (p : Pair n) (b : Move) (hk : k ≤ n) :
    position (snoc p b) k = position p k :=
  Prod.ext (altitude_snoc_prefix _ _ hk) (altitude_snoc_prefix _ _ hk)

theorem position_snoc_last {n : ℕ} (p : Pair n) (b : Move) :
    position (snoc p b) (n+1) = next (position p n) b := by
  apply Prod.ext <;>
    simp [position, snoc, next, altitude_succ _ (Nat.lt_succ_self n),
      altitude_snoc_prefix, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) = Fin.last n from rfl]

theorem positive_snoc_iff {n : ℕ} (p : Pair n) (b : Move) :
    positive (snoc p b) ↔ positive p ∧ quadrant (next (position p n) b) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · simpa [position_snoc_prefix p b hk] using h k (show k ≤ n+1 by omega)
    · simpa [position_snoc_last] using h (n+1) (by omega)
  · rintro ⟨h, hn⟩ k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hl
    · simpa [position_snoc_last] using hn
    · rw [position_snoc_prefix p b (by omega)]
      exact h k (by omega)

abbrev diagonal (v : Position) : Prop := v.1 = v.2

theorem commonEdges_snoc {n : ℕ} (p : Pair n) (b : Move) :
    commonEdges (snoc p b) = commonEdges p +
      (if diagonal (position p n) ∧ diagonal (next (position p n) b) then 1 else 0) := by
  let edge {m : ℕ} (q : Pair m) (k : ℕ) := diagonal (position q k) ∧ diagonal (position q (k+1))
  change ((Finset.range (n+1)).filter (edge (snoc p b))).card =
    ((Finset.range n).filter (edge p)).card + _
  have hprefix : (Finset.range n).filter (edge (snoc p b)) =
      (Finset.range n).filter (edge p) := by
    apply Finset.filter_congr
    intro k hk
    have h : k < n := Finset.mem_range.mp hk
    simp [edge, position_snoc_prefix p b (show k ≤ n by omega),
      position_snoc_prefix p b (show k+1 ≤ n by omega)]
  have hend : edge (snoc p b) n ↔ diagonal (position p n) ∧ diagonal (next (position p n) b) := by
    simp [edge, position_snoc_prefix, position_snoc_last]
  rw [Finset.range_add_one, Finset.filter_insert, hprefix]
  by_cases he : diagonal (position p n) ∧ diagonal (next (position p n) b)
  · simp [hend.mpr he, he]
  · have hno : ¬ edge (snoc p b) n := fun h => he (hend.mp h)
    simp [hno, he]

def extendEquiv (n : ℕ) : Pair n × Move ≃ Pair (n+1) where
  toFun t := snoc t.1 t.2
  invFun q := ((Fin.init q.1, Fin.init q.2), (q.1 (Fin.last n), q.2 (Fin.last n)))
  left_inv := by rintro ⟨⟨l,r⟩,⟨b,c⟩⟩; simp [snoc]
  right_inv := by rintro ⟨l,r⟩; simp [snoc]

/-- Four possible pairs of steps, with killing at a boundary and a factor
of the weight variable on each common edge. -/
noncomputable def transfer (f : Position → Weight) (v : Position) : Weight :=
  ∑ b : Move, if quadrant (next v b) then
      (if diagonal v ∧ diagonal (next v b) then Polynomial.X else 1) * f (next v b)
    else 0

noncomputable def openSum (n : ℕ) (f : Position → Weight) : Weight := by
  classical
  exact ∑ p : Pair n, if positive p then Polynomial.X ^ commonEdges p * f (position p n) else 0

theorem openSum_succ (n : ℕ) (f : Position → Weight) :
    openSum (n+1) f = openSum n (transfer f) := by
  classical
  unfold openSum
  rw [← (extendEquiv n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ b : Move, if positive (snoc p b) then
      Polynomial.X ^ commonEdges (snoc p b) * f (position (snoc p b) (n+1)) else 0) = _
  by_cases hp : positive p
  · rw [if_pos hp, transfer, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hq : quadrant (next (position p n) b)
    · have hg : positive (snoc p b) := (positive_snoc_iff _ _).mpr ⟨hp,hq⟩
      rw [if_pos hg, if_pos hq, position_snoc_last, commonEdges_snoc, pow_add, mul_assoc]
      by_cases hd : diagonal (position p n) ∧ diagonal (next (position p n) b) <;> simp [hd]
    · have hg : ¬ positive (snoc p b) := fun h => hq ((positive_snoc_iff _ _).mp h).2
      simp [hg, hq]
  · have hg (b : Move) : ¬ positive (snoc p b) := fun h => hp ((positive_snoc_iff _ _).mp h).1
    simp [hp, hg]

theorem openSum_zero (f : Position → Weight) : openSum 0 f = f (0,0) := by
  classical
  simp [openSum, positive, position, quadrant, commonEdges]

noncomputable def acceptDiagonal (v : Position) : Weight := if diagonal v then 1 else 0

theorem coeff_eq_openSum (n : ℕ) : PowerSeries.coeff n dyckSeries = openSum n acceptDiagonal := by
  classical
  rw [coeff_eq_folded, Finset.sum_filter, openSum]
  apply Finset.sum_congr rfl
  intro p _
  have h : Admissible p ↔ positive p ∧ diagonal (position p n) := by
    constructor
    · rintro ⟨he,hl,hr⟩
      exact ⟨fun k hk => ⟨hl k hk, hr k hk⟩, he⟩
    · rintro ⟨hp,he⟩
      exact ⟨he,fun k hk => (hp k hk).1, fun k hk => (hp k hk).2⟩
  by_cases hp : positive p <;> by_cases hd : diagonal (position p n) <;> simp [h, hp, hd, acceptDiagonal]

theorem openSum_eq_iterate (n : ℕ) (f : Position → Weight) :
    openSum n f = (transfer^[n] f) (0,0) := by
  induction n generalizing f with
  | zero => exact openSum_zero f
  | succ n ih =>
    rw [openSum_succ, ih, Function.iterate_succ_apply]

/-- A finite four-branch computation of each official coefficient from (0,0). -/
theorem coeff_eq_transfer (n : ℕ) :
    PowerSeries.coeff n dyckSeries = (transfer^[n] acceptDiagonal) (0,0) :=
  (coeff_eq_openSum n).trans (openSum_eq_iterate n _)

end Elizalde.Folding
