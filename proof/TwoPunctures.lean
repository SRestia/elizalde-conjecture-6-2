import Mathlib.Tactic

/-! Algebraic partial fractions for the affine line punctured at 0 and 1.
The three generators are w, its inverse, and the inverse of 1-w. -/
namespace Elizalde.TwoPunctures

variable {K A : Type*} [CommRing K] [CommRing A]
variable (ι : K →+* A) (w p q : A)

inductive Parts : A → Prop
  | wpow (n : ℕ) : Parts (w^n)
  | ppow (n : ℕ) : Parts (p^n)
  | qpow (n : ℕ) : Parts (q^n)
  | add {f g} : Parts f → Parts g → Parts (f+g)
  | scale (a : K) {f} : Parts f → Parts (ι a*f)

variable {ι w p q}
local notation "P" => Parts ι w p q

theorem Parts.sub {f g : A} (hf : P f) (hg : P g) : P (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

variable (hp : w*p=1) (hq : w*q=q-1)

include hp hq in
theorem parts_w {f : A} (hf : P f) : P (w*f) := by
  induction hf with
  | wpow n => simpa [pow_succ'] using (Parts.wpow (ι := ι) (w := w) (p := p) (q := q) (n+1))
  | ppow n =>
    cases n with
    | zero => simpa using (Parts.wpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n => simpa [pow_succ', ← mul_assoc, hp] using (Parts.ppow (ι := ι) (w := w) (p := p) (q := q) n)
  | qpow n =>
    cases n with
    | zero => simpa using (Parts.wpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n =>
      rw [pow_succ', ← mul_assoc, hq, sub_mul, one_mul, ← pow_succ']
      exact (Parts.qpow (n+1)).sub (Parts.qpow n)
  | add hf hg ih jh => rw [mul_add]; exact ih.add jh
  | scale a hf ih => rw [mul_left_comm]; exact ih.scale a

include hp hq in
theorem product_poles : p*q=p+q := by
  linear_combination q*hp - p*hq

include hp hq in
theorem parts_p {f : A} (hf : P f) : P (p*f) := by
  induction hf with
  | wpow n =>
    cases n with
    | zero => simpa using (Parts.ppow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n =>
      rw [pow_succ', ← mul_assoc, mul_comm p w, hp, one_mul]
      exact Parts.wpow n
  | ppow n => rw [← pow_succ']; exact Parts.ppow _
  | qpow n =>
    induction n with
    | zero => simpa using (Parts.ppow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, product_poles hp hq, add_mul, ← pow_succ']
      exact ih.add (Parts.qpow _)
  | add hf hg ih jh => rw [mul_add]; exact ih.add jh
  | scale a hf ih => rw [mul_left_comm]; exact ih.scale a

include hp hq in
theorem parts_q {f : A} (hf : P f) : P (q*f) := by
  induction hf with
  | wpow n =>
    induction n with
    | zero => simpa using (Parts.qpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, mul_comm q w, hq, sub_mul, one_mul]
      exact ih.sub (Parts.wpow _)
  | ppow n =>
    induction n with
    | zero => simpa using (Parts.qpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, mul_comm q p, product_poles hp hq, add_mul, ← pow_succ']
      exact (Parts.ppow _).add ih
  | qpow n => rw [← pow_succ']; exact Parts.qpow _
  | add hf hg ih jh => rw [mul_add]; exact ih.add jh
  | scale a hf ih => rw [mul_left_comm]; exact ih.scale a

private theorem parts_power (a : A) (h : ∀ {b}, P b → P (a*b)) {f : A} (hf : P f) (n : ℕ) :
    P (a^n*f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ', mul_assoc]; exact h ih

include hp hq in
theorem Parts.mul {f g : A} (hf : P f) (hg : P g) : P (f*g) := by
  induction hf with
  | wpow n => exact parts_power _ (parts_w hp hq) hg n
  | ppow n => exact parts_power _ (parts_p hp hq) hg n
  | qpow n => exact parts_power _ (parts_q hp hq) hg n
  | add hf hk ih jh => rw [add_mul]; exact ih.add jh
  | scale a hf ih => rw [mul_assoc]; exact ih.scale a

end Elizalde.TwoPunctures
