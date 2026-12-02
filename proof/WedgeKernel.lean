import SeparationTransfer
import Mathlib.Data.Nat.Choose.Sum

/-! The separating-edge kernel is an antisymmetric extension of the sum
of two independent one-dimensional operators. This module uses integer
coordinates in the original folded walks and natural coordinates in the
extended quadrant. -/

noncomputable section
namespace Elizalde.Wedge

open OMA.S_arxiv_2002_12874 Elizalde.Folding
open scoped BigOperators

def axis (f : ℕ → Weight) : ℕ → Weight
  | 0 => 2*Polynomial.X*f 1
  | h+1 => f h + f (h+2)

def planes (f : ℕ → ℕ → Weight) (c d : ℕ) : Weight :=
  axis (fun u => f u d) c + axis (fun v => f c v) d

def base (c d : ℕ) : Weight :=
  (if d = 0 then 1 else 0) - (if c = 0 then 1 else 0)

def kernel (n : ℕ) := planes^[n] base

private theorem axis_neg (f : ℕ → Weight) (h : ℕ) :
    axis (fun u => -f u) h = -axis f h := by
  cases h <;> simp [axis, add_comm]

theorem kernel_skew (n c d : ℕ) : kernel n c d = -kernel n d c := by
  induction n generalizing c d with
  | zero => simp [kernel, base]
  | succ n ih =>
    simp only [kernel, Function.iterate_succ_apply']
    change planes (kernel n) c d = -planes (kernel n) d c
    have hl : (fun u => kernel n u d) = (fun u => -kernel n d u) := funext fun u => ih u d
    have hr : (fun v => kernel n c v) = (fun v => -kernel n v c) := funext fun v => ih c v
    unfold planes
    rw [hl, hr, axis_neg, axis_neg]
    abel

def pos (c d : ℕ) : Position := ((c : ℤ)+d-1,(c : ℤ)-d-1)

private theorem walks_succ (n : ℕ) : walks (n+1) = sepTransfer (walks n) := by
  simp only [walks, Function.iterate_succ_apply']

theorem walks_swap (n : ℕ) (x y : ℤ) : walks n (x,y) = walks n (y,x) := by
  induction n generalizing x y with
  | zero =>
    simp [walks, acceptDiagonal, diagonal, eq_comm]
  | succ n ih =>
    rw [walks_succ]
    unfold sepTransfer
    conv_rhs => rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool)]
    apply Finset.sum_congr rfl
    rintro ⟨b,c⟩ _
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, next, quadrant, diagonal]
    rw [ih (x+step b) (y+step c)]
    have q : (0 ≤ x+step b ∧ 0 ≤ y+step c) ↔ (0 ≤ y+step c ∧ 0 ≤ x+step b) := and_comm
    have d : x+step b = y+step c ↔ y+step c = x+step b := eq_comm
    simp only [q, d, eq_comm (a := x) (b := y)]
    congr 1

theorem kernel_diag (n c : ℕ) : kernel n c c = 0 :=
  CharZero.eq_neg_self_iff.mp (kernel_skew n c c)

private theorem walks_at_zero (n : ℕ) : walks (n+1) (0,0) = walks n (1,1) := by
  rw [walks_succ]
  norm_num [sepTransfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, quadrant, diagonal]

private theorem walks_at_equal (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,x) = walks n (x-1,x-1) + walks n (x+1,x+1) +
      2*Polynomial.X * walks n (x+1,x-1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x+1 ≠ x+(-1) := by omega
  simp only [sepTransfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
    if_false, if_true, quadrant, diagonal, hh, hk, hd, Ne.symm hd, and_self, not_true_eq_false,
    and_false, not_false_eq_true, and_true, one_mul]
  rw [walks_swap n (x+(-1)) (x+1)]
  ring

private theorem walks_at_wall (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,0) = walks n (x-1,1) + walks n (x+1,1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x ≠ 0 := by omega
  simp [sepTransfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hh, hk, hd, sub_eq_add_neg, add_comm]

private theorem walks_inside (n : ℕ) (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    walks (n+1) (x,y) = walks n (x-1,y-1) + walks n (x+1,y+1) +
      (walks n (x-1,y+1) + walks n (x+1,y-1)) := by
  rw [walks_succ]
  have hx' : 0 ≤ x+(-1) := by omega
  have hy' : 0 ≤ y+(-1) := by omega
  have hx'' : 0 ≤ x+1 := by omega
  have hy'' : 0 ≤ y+1 := by omega
  simp [sepTransfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hx', hy', hx'', hy'', hxy, sub_eq_add_neg]
  abel

private theorem kernel_succ (n c d : ℕ) : kernel (n+1) c d = planes (kernel n) c d := by
  simp [kernel, Function.iterate_succ_apply']

/-- Evaluation in the open wedge recovers the original pair of constrained
walks. The lower of their two heights is the gap from the absorbing wall. -/
theorem kernel_at (n g d : ℕ) :
    kernel n (d+g+1) d = walks n (2*(d : ℤ)+g,g) := by
  induction n generalizing d g with
  | zero =>
    have h : 2*(d : ℤ)+g = g ↔ d=0 := by omega
    simp [kernel, walks, base, acceptDiagonal, diagonal, h]
  | succ n ih =>
    have ev (c d g : ℕ) (h : c = d+g+1) :
        kernel n c d = walks n (2*(d : ℤ)+g,g) := h ▸ ih g d
    cases d with
    | zero =>
      cases g with
      | zero =>
        simp [kernel_succ, planes, axis, kernel_diag, walks_at_zero, ev 2 0 1 (by decide)]
      | succ g =>
        simp only [Nat.cast_zero, mul_zero, zero_add, kernel_succ, planes, axis]
        rw [walks_at_equal _ _ (by positivity)]
        rw [ev (g+1) 0 g (by omega), ev (g+1+2) 0 (g+2) (by omega),
          ev (g+1+1) 1 g (by omega)]
        push_cast
        ring_nf
    | succ d =>
      cases g with
      | zero =>
        simp only [Nat.cast_zero, add_zero, kernel_succ, planes, axis, kernel_diag, zero_add]
        rw [walks_at_wall _ _ (by positivity), ev (d+1+2) (d+1) 1 (by omega),
          ev (d+1+1) d 1 (by omega)]
        push_cast
        ring_nf
      | succ g =>
        simp only [kernel_succ, planes, axis]
        rw [walks_inside _ _ _ (by positivity) (by positivity) (by push_cast; omega)]
        rw [ev (d+1+(g+1)) (d+1) g (by omega),
          ev (d+1+(g+1)+2) (d+1) (g+2) (by omega),
          ev (d+1+(g+1)+1) d (g+2) (by omega),
          ev (d+1+(g+1)+1) (d+2) g (by omega)]
        push_cast
        ring_nf

theorem kernel_origin (n : ℕ) : kernel n 1 0 = walks n (0,0) := by
  simpa using kernel_at n 0 0

end Elizalde.Wedge
