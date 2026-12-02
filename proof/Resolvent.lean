import Mathlib.Tactic

/-! The one-dimensional algebraic resolvents for the symmetric-edge kernel.
These are field identities, so they can also be instantiated in a Laurent
series field. The branch of the quadratic root is selected separately. -/

noncomputable section
namespace Elizalde.Resolvent

variable {K : Type*} [Field K] [CharZero K]

def shift (s : K) := 1-1/s

def line (z s : K) (f : ℕ → K) : ℕ → K
  | 0 => shift s * f 0 + (2*z/s) * f 1
  | h+1 => z * (f h + f (h+2))

def delta (h : ℕ) : K := if h=0 then 1 else 0

def ret (z s w r : K) (h : ℕ) : K :=
  r^h/(w-shift s-2*z/s*r)

def free (z s w r : K) (h : ℕ) : K :=
  (1+shift s*(1-2*z)*ret z s w r h)/(w-2*z)

theorem root_identity {z w A : K} (hz : z ≠ 0) (hA : A^2=w^2-4*z^2) :
    let r := (w-A)/(2*z)
    z*r^2-w*r+z = 0 := by
  dsimp
  field_simp
  linear_combination hA

theorem return_denominator {z s w A : K} (hs : s≠0) (hz : z≠0) :
    s*(w-shift s-2*z/s*((w-A)/(2*z))) = A+(s-1)*(w-1) := by
  unfold shift
  field_simp
  ring

theorem ret_equation {z s w r : K} (hr : z*r^2-w*r+z=0)
    (hd : w-shift s-2*z/s*r ≠ 0) (h : ℕ) :
    w * ret z s w r h - line z s (ret z s w r) h = delta h := by
  cases h with
  | zero =>
    simp only [ret, line, delta, pow_zero, pow_one, if_true]
    calc
      _ = (w-shift s-2*z/s*r)/(w-shift s-2*z/s*r) := by ring
      _ = 1 := div_self hd
  | succ h =>
    simp only [ret, line, delta, Nat.succ_ne_zero, if_false, pow_succ]
    linear_combination -(r^h/(w-shift s-2*z/s*r))*hr

theorem free_equation {z s w r : K} (hs : s ≠ 0) (hw : w-2*z ≠ 0)
    (hr : z*r^2-w*r+z=0) (hd : w-shift s-2*z/s*r ≠ 0) (h : ℕ) :
    w * free z s w r h - line z s (free z s w r) h = 1 := by
  have hret := ret_equation hr hd h
  cases h with
  | zero =>
    simp only [line, delta, if_true] at hret
    simp only [free, line]
    field_simp [hw] at *
    unfold shift at *
    field_simp [hs] at *
    linear_combination (s-1)*(1-2*z)*hret
  | succ h =>
    simp only [line, delta, Nat.succ_ne_zero, if_false] at hret
    simp only [free, line]
    field_simp [hw]
    linear_combination shift s*(1-2*z)*hret

private theorem line_pair (z s a b : K) (f g : ℕ → K) (h : ℕ) :
    line z s (fun k => a*f k-b*g k) h = a*line z s f h-b*line z s g h := by
  cases h <;> simp only [line] <;> ring

def plane (z s : K) (B : ℕ → ℕ → K) (c d : ℕ) : K :=
  line z s (fun u => B u d) c + line z s (fun v => B c v) d

/-- The integrand for the convolution of two resolvents satisfies the
inhomogeneous separated equation before taking any residue. -/
theorem convolution_equation
    (z s w v : K) (hwv : w+v=1) (U F T G : ℕ → K)
    (hU : ∀ h, w*U h-line z s U h=1) (hF : ∀ h, w*F h-line z s F h=delta h)
    (hT : ∀ h, v*T h-line z s T h=1) (hG : ∀ h, v*G h-line z s G h=delta h)
    (c d : ℕ) :
    let B := fun i j => U i * G j-F i*T j
    B c d - plane z s B c d = G d - delta c*T d + U c*delta d - F c := by
  dsimp only
  unfold plane
  have hx : (fun u => U u*G d-F u*T d) = (fun u => G d*U u-T d*F u) := by
    funext u; ring
  rw [hx, line_pair, line_pair]
  linear_combination G d*(hU c)-T d*(hF c)+U c*(hG d)-F c*(hT d) -
    (U c*G d-F c*T d)*hwv

end Elizalde.Resolvent
