import OneDim
import Mathlib.Data.Nat.Choose.Sum

/-! Exact tensor-product binomial formula for the antisymmetric wedge kernel.
All assertions use only the one-dimensional transfer and polynomial algebra. -/

noncomputable section
open Finset Polynomial Elizalde.OneDim
namespace Elizalde.WedgeTensor

abbrev R := Polynomial ℚ
abbrev Plane := ℕ → ℕ → R

def planes (f : Plane) (c d : ℕ) : R :=
  step (fun u => f u d) c + step (fun v => f c v) d

def base (c d : ℕ) : R := (if d=0 then 1 else 0) - (if c=0 then 1 else 0)

private def first : Module.End R Plane where
  toFun f c d := step (fun u => f u d) c
  map_add' f g := by funext c d; cases c <;> simp [step, mul_add]; ring
  map_smul' a f := by funext c d; cases c <;> simp [step, smul_eq_mul] <;> ring

private def second : Module.End R Plane where
  toFun f c d := step (fun v => f c v) d
  map_add' f g := by funext c d; cases d <;> simp [step, mul_add]; ring
  map_smul' a f := by funext c d; cases d <;> simp [step, smul_eq_mul] <;> ring

private theorem commute : Commute first second := by
  apply LinearMap.ext
  intro f
  funext c d
  change step (fun u => step (f u) d) c = step (fun v => step (fun u => f u v) c) d
  cases c <;> cases d <;> simp only [step] <;> ring

private def tensor (f g : Family) (c d : ℕ) : R := f c*g d

private theorem first_tensor (f g : Family) : first (tensor f g)=tensor (step f) g := by
  funext c d
  change step (fun u => f u*g d) c = step f c*g d
  cases c <;> simp only [step] <;> ring

private theorem second_tensor (f g : Family) : second (tensor f g)=tensor f (step g) := by
  funext c d
  change step (fun v => f c*g v) d = f c*step g d
  cases d <;> simp only [step] <;> ring

private theorem first_pow_tensor (m : ℕ) (f g : Family) :
    (first^m) (tensor f g)=tensor (step^[m] f) g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, first_tensor, Function.iterate_succ_apply']

private theorem second_pow_tensor (m : ℕ) (f g : Family) :
    (second^m) (tensor f g)=tensor f (step^[m] g) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, second_tensor, Function.iterate_succ_apply']

private theorem base_eq : base=tensor one atZero-tensor atZero one := by
  funext c d
  simp [base, tensor, one, atZero]

theorem expansion (n c d : ℕ) :
    (planes^[n] base) c d =
      ∑ p ∈ antidiagonal n, (n.choose p.1:R)*
        ((step^[p.1] one) c*(step^[p.2] atZero) d-(step^[p.1] atZero) c*(step^[p.2] one) d) := by
  change ((⇑(first+second : Module.End R Plane))^[n] base) c d = _
  rw [← Module.End.pow_apply, commute.add_pow', LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [LinearMap.smul_apply, Module.End.mul_apply, base_eq, map_sub, map_sub,
    second_pow_tensor, second_pow_tensor, first_pow_tensor, first_pow_tensor]
  simp [tensor, nsmul_eq_mul]

private theorem step_neg (f : Family) (h : ℕ) :
    step (fun j => -f j) h = -step f h := by
  cases h <;> simp [step, add_comm]

private theorem skew (n c d : ℕ) : (planes^[n] base) c d = -(planes^[n] base) d c := by
  induction n generalizing c d with
  | zero => simp [base]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let f := planes^[n] base
    change planes f c d = -planes f d c
    have h₁ : (fun u => f u d) = fun u => -f d u := funext fun u => ih u d
    have h₂ : (fun v => f c v) = fun v => -f v c := funext fun v => ih c v
    unfold planes
    rw [h₁, h₂, step_neg, step_neg]
    abel

private theorem on_diagonal (n d : ℕ) : (planes^[n] base) d d=0 := by
  have h := skew n d d
  apply (mul_eq_zero.mp (show (2:R)*((planes^[n] base) d d)=0 by linear_combination h)).resolve_left
  norm_num

private theorem axis_two (m : ℕ) (f : Family) :
    2*X*(step^[m] f) 2=(step^[m+2] f) 0-2*X*(step^[m] f) 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp only [step]
  ring

private theorem weighted_swap (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ p ∈ antidiagonal n, (n.choose p.1:R)*f p.2 p.1) =
      ∑ p ∈ antidiagonal n, (n.choose p.1:R)*f p.1 p.2 := by
  have hs := Finset.Nat.sum_antidiagonal_swap (n:=n)
    (f:=fun p : ℕ × ℕ => (n.choose p.1:R)*f p.1 p.2)
  rw [← hs]
  apply Finset.sum_congr rfl
  intro p hp
  have h : n=p.1+p.2 := (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
  simp [Prod.swap, Nat.choose_symm_of_eq_add h]

/-- The double-step polynomial identity used by the first-moment calculation. -/
theorem departure_identity (n : ℕ) :
    2*X*(planes^[n+1] base) 1 0 =
      ∑ p ∈ antidiagonal n, (n.choose p.1:R)*
        (A (p.1+2)*B p.2-A p.1*B (p.2+2)) := by
  have hnext : (planes^[n+1] base) 1 0=(planes^[n] base) 2 0 := by
    rw [Function.iterate_succ_apply']
    change ((planes^[n] base) 0 0+(planes^[n] base) 2 0)+2*X*(planes^[n] base) 1 1=_
    rw [on_diagonal, on_diagonal n 1]
    ring
  rw [hnext, expansion, Finset.mul_sum]
  let term (i j : ℕ) := (A (i+2)-2*X*A i)*B j
  let other (i j : ℕ) := (B (i+2)-2*X*B i)*A j
  have replace (p : ℕ × ℕ) :
      2*X*((n.choose p.1:R)*((step^[p.1] one) 2*(step^[p.2] atZero) 0-
        (step^[p.1] atZero) 2*(step^[p.2] one) 0)) =
        (n.choose p.1:R)*term p.1 p.2 - (n.choose p.1:R)*other p.1 p.2 := by
    calc _ = (n.choose p.1:R)*((2*X*(step^[p.1] one) 2)*B p.2) -
           (n.choose p.1:R)*((2*X*(step^[p.1] atZero) 2)*A p.2) := by
             unfold A B
             ring
         _ = _ := by rw [axis_two, axis_two]; rfl
  simp_rw [replace]
  rw [Finset.sum_sub_distrib, ← weighted_swap n other, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [term, other]
  ring

end Elizalde.WedgeTensor
