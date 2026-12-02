import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Relative derivative of the certified Hermite primitive on Y² = V. -/

namespace Elizalde.EllipticHermite

variable {A K : Type*} [CommRing A] [Field K] [CharZero K] [Algebra A K]

theorem primitive_derivative (W : Derivation A K K) (b z r v y : K)
    (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0) (hw : W z = 0) (curve : y^2=v) :
    W (b / (z^6*r^5*v^4*y)) =
      (2*r*v*W b-(10*W r*v+9*r*W v)*b) / (2*z^6*r^6*v^5*y) := by
  subst v
  simp only [W.leibniz_div, W.leibniz, W.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    hw, mul_zero, add_zero]
  field_simp
  ring

set_option linter.unusedSimpArgs false in
/-- Logarithmic derivative after clearing all factors. This remains a
polynomial identity, including at parameter values where a denominator vanishes. -/
theorem denominator_step (D : Derivation A K K) (n : Nat) (z r y : K) (hz : D z = 1) :
    (2*z*r*y^2) * D (z^(n+1)*r^(n+1)*(y^2)^n*y) =
      (2*(n+1:K)*r*y^2+2*(n+1:K)*z*D r*y^2+(2*n+1:K)*z*r*D (y^2)) *
      (z^(n+1)*r^(n+1)*(y^2)^n*y) := by
  cases n with
  | zero =>
    simp [D.leibniz_pow, D.leibniz, smul_eq_mul, hz]
    ring
  | succ n =>
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hz,
      Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.cast_succ,
      pow_succ, pow_zero, mul_one, one_mul]
    cases n <;> simp [pow_succ] <;> ring

omit [CharZero K] in
private theorem quotient_step (D : Derivation A K K) (a e g p : K)
    (ha : a ≠ 0) (he : e ≠ 0) (h : a*D e = g*e) :
    D (p/e) = (a*D p-g*p)/(a*e) := by
  have hd : D e = g*e/a := (eq_div_iff ha).2 (by simpa [mul_comm] using h)
  rw [D.leibniz_div, hd]
  simp only [smul_eq_mul]
  field_simp

/-- One differentiated numerator of the actual elliptic differential form,
with the integer factors of two used by the coefficient certificate. -/
theorem numerator_step (D : Derivation A K K) (n : Nat) (b z r y : K)
    (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0) (dz : D z = 1) :
    D (b / (z^(n+1)*r^(n+1)*(y^2)^n*y)) =
    (2*z*r*y^2*D b -
      (2*(n+1:K)*r*y^2+2*(n+1:K)*z*D r*y^2+(2*n+1:K)*z*r*D (y^2))*b) /
    (2*z*r*y^2*(z^(n+1)*r^(n+1)*(y^2)^n*y)) :=
  quotient_step D _ _ _ _ (by simp [hz,hr,hy]) (by simp [hz,hr,hy])
    (denominator_step D n z r y dz)

def base (z r y : K) := z*r*y
def factor (z r y : K) := 2*z*r*y^2
def drift (D : Derivation A K K) (n : Nat) (z r y : K) :=
  2*(n+1:K)*r*y^2+2*(n+1:K)*z*D r*y^2+(2*n+1:K)*z*r*D (y^2)

omit [CharZero K] in
private theorem expanded_denominator (n : Nat) (z r y : K) :
    factor z r y ^ n * base z r y = (2:K)^n*(z^(n+1)*r^(n+1)*(y^2)^n*y) := by
  simp only [factor, base, mul_pow, pow_succ]
  ring

theorem derivatives_of_recurrence (D : Derivation A K K) {N : Nat}
    (p : Nat → K) (z r y : K) (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0) (dz : D z = 1)
    (hn : ∀ n < N, p (n+1) = factor z r y * D (p n) - drift D n z r y * p n)
    (n : Nat) (bound : n ≤ N) :
    D^[n] (p 0 / base z r y) = p n / (factor z r y ^ n * base z r y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le bound), hn n (Nat.lt_of_succ_le bound)]
    have hd := denominator_step D n z r y dz
    have hf : factor z r y ≠ 0 := by simp [factor,hz,hr,hy]
    have he : factor z r y ^ n * base z r y ≠ 0 := by simp [hf,base,hz,hr,hy]
    have ht : D (2:K)=0 := D.map_natCast 2
    have hpow : D ((2:K)^n)=0 := by simp [D.leibniz_pow, ht]
    have hcomp : factor z r y * D (factor z r y ^ n * base z r y) =
        drift D n z r y * (factor z r y ^ n * base z r y) := by
      rw [expanded_denominator, D.leibniz, hpow]
      simp only [smul_eq_mul,mul_zero,add_zero]
      change (2*z*r*y^2)*((2:K)^n*_) = _*(_*_)
      rw [mul_left_comm, hd]
      unfold drift
      ring
    rw [quotient_step D _ _ _ _ hf he hcomp]
    rw [pow_succ]
    ring

/-- Convert the six integer numerator formulas and the Hermite identity into
one exact differential equation in the original function field. -/
theorem exact_of_hermite (D W : Derivation A K K) (p op : Nat → K)
    (z r y b : K) (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0)
    (dz : D z=1) (wz : W z=0)
    (recurrence : ∀ n < 5, p (n+1) = factor z r y * D (p n) - drift D n z r y * p n)
    (hermite : (∑ i ∈ Finset.range 6, op i*p i*factor z r y^(5-i)) =
      32*r*y^2*W b-(160*W r*y^2+144*r*W (y^2))*b) :
    (∑ i ∈ Finset.range 6, op i * D^[i] (p 0/base z r y)) =
      W (b / (z^6*r^5*(y^2)^4*y)) := by
  have hf : factor z r y ≠ 0 := by simp [factor,hz,hr,hy]
  have hb : base z r y ≠ 0 := by simp [base,hz,hr,hy]
  trans (∑ i ∈ Finset.range 6, op i*p i*factor z r y^(5-i)) /
    (factor z r y^5*base z r y)
  · conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have le : i ≤ 5 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [derivatives_of_recurrence D p z r y hz hr hy dz recurrence i le]
    have hp : factor z r y^5 = factor z r y^i * factor z r y^(5-i) := by
      rw [←pow_add, Nat.add_sub_of_le le]
    rw [hp, ← div_eq_mul_inv]
    field_simp
  · rw [hermite, primitive_derivative W b z r (y^2) y hz hr hy wz rfl]
    unfold factor base
    field_simp
    ring

end Elizalde.EllipticHermite
