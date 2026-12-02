import Folding

/-! The weighted common-edge walks in the full quadrant with an antisymmetric
terminal function. The boundary at zero doubles an outgoing nearest-neighbor
step and multiplies a stationary coordinate by the symmetry weight. -/

noncomputable section
namespace Elizalde.CommonKernel

open OMA.S_arxiv_2002_12874 Elizalde.Folding
open scoped BigOperators

def T (f : ℕ → Weight) : ℕ → Weight
  | 0 => 2 * f 1
  | h+1 => f h + f (h+2)

def V (f : ℕ → Weight) : ℕ → Weight
  | 0 => Polynomial.X * f 0
  | h+1 => f (h+1)

/-- The operator T ⊗ V + V ⊗ T. -/
def H (f : ℕ → ℕ → Weight) (c d : ℕ) : Weight :=
  V (fun v => T (fun u => f u v) c) d + V (fun u => T (fun v => f u v) d) c

def base (c d : ℕ) : Weight :=
  (if d = 0 then 1 else 0) - (if c = 0 then 1 else 0)

def kernel (n : ℕ) := H^[n] base

def walks (n : ℕ) := transfer^[n] acceptDiagonal

theorem H_neg (f : ℕ → ℕ → Weight) (c d : ℕ) :
    H (fun u v => -f u v) c d = -H f c d := by
  cases c <;> cases d <;> simp [H, T, V] <;> ring

theorem kernel_skew (n c d : ℕ) : kernel n c d = -kernel n d c := by
  induction n generalizing c d with
  | zero => simp [kernel, base]
  | succ n ih =>
    simp only [kernel, Function.iterate_succ_apply']
    change H (kernel n) c d = -H (kernel n) d c
    have hs : (fun u v => kernel n v u) = (fun u v => -kernel n u v) :=
      funext fun u => funext fun v => ih v u
    calc
      _ = H (fun u v => kernel n v u) d c := add_comm _ _
      _ = _ := by rw [hs, H_neg]

private theorem walks_succ (n : ℕ) : walks (n+1) = transfer (walks n) := by
  simp only [walks, Function.iterate_succ_apply']

theorem walks_swap (n : ℕ) (x y : ℤ) : walks n (x,y) = walks n (y,x) := by
  induction n generalizing x y with
  | zero =>
    simp [walks, acceptDiagonal, diagonal, eq_comm]
  | succ n ih =>
    rw [walks_succ]
    unfold transfer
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

private theorem walks_at_zero (n : ℕ) : walks (n+1) (0,0) = Polynomial.X * walks n (1,1) := by
  rw [walks_succ]
  norm_num [transfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, quadrant, diagonal]

private theorem walks_at_equal (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,x) = Polynomial.X * walks n (x-1,x-1) + Polynomial.X * walks n (x+1,x+1) +
      2 * walks n (x+1,x-1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x+1 ≠ x+(-1) := by omega
  simp only [transfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
    if_false, if_true, quadrant, diagonal, hh, hk, hd, Ne.symm hd, and_self,
    and_false, and_true, one_mul]
  rw [walks_swap n (x+(-1)) (x+1)]
  ring

private theorem walks_at_wall (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,0) = walks n (x-1,1) + walks n (x+1,1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x ≠ 0 := by omega
  simp [transfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hh, hk, hd, sub_eq_add_neg, add_comm]

private theorem walks_inside (n : ℕ) (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    walks (n+1) (x,y) = walks n (x-1,y-1) + walks n (x+1,y+1) +
      (walks n (x-1,y+1) + walks n (x+1,y-1)) := by
  rw [walks_succ]
  have hx' : 0 ≤ x+(-1) := by omega
  have hy' : 0 ≤ y+(-1) := by omega
  have hx'' : 0 ≤ x+1 := by omega
  have hy'' : 0 ≤ y+1 := by omega
  simp [transfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hx', hy', hx'', hy'', hxy, sub_eq_add_neg]
  abel

private theorem kernel_succ (n c d : ℕ) : kernel (n+1) c d = H (kernel n) c d := by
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
        simp [kernel_succ, H, T, V, kernel_diag, walks_at_zero, ev 2 0 1 (by decide)]
      | succ g =>
        simp only [Nat.cast_zero, mul_zero, zero_add, kernel_succ, H, T, V]
        rw [walks_at_equal _ _ (by positivity)]
        rw [ev (g+1) 0 g (by omega), ev (g+1+2) 0 (g+2) (by omega),
          ev (g+1+1) 1 g (by omega)]
        push_cast
        ring_nf
    | succ d =>
      cases g with
      | zero =>
        simp only [Nat.cast_zero, add_zero, kernel_succ, H, T, V, kernel_diag, zero_add]
        rw [walks_at_wall _ _ (by positivity), ev (d+1+2) (d+1) 1 (by omega),
          ev (d+1+1) d 1 (by omega)]
        push_cast
        ring_nf
      | succ g =>
        simp only [kernel_succ, H, T, V]
        rw [walks_inside _ _ _ (by positivity) (by positivity) (by push_cast; omega)]
        rw [ev (d+1+(g+1)) (d+1) g (by omega),
          ev (d+1+(g+1)+2) (d+1) (g+2) (by omega),
          ev (d+1+(g+1)+1) d (g+2) (by omega),
          ev (d+1+(g+1)+1) (d+2) g (by omega)]
        push_cast
        ring_nf

theorem kernel_origin (n : ℕ) : kernel n 1 0 = walks n (0,0) := by
  simpa using kernel_at n 0 0

theorem coeff_eq_quadrant (n : ℕ) :
    PowerSeries.coeff n dyckSeries = (H^[n] base) 1 0 :=
  (coeff_eq_transfer n).trans (kernel_origin n).symm

end Elizalde.CommonKernel
