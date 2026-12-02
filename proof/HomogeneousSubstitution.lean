import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-! The formal substitution `s = 1 + t X, z = t` on polynomial-valued
power series. A coefficient of bidegree (n+j,j) records the j-th Taylor
coefficient of the original coefficient of z^n. -/

noncomputable section
namespace Elizalde.Homogeneous

open scoped BigOperators
open Polynomial

variable {R : Type*} [CommRing R]

abbrev Series (R : Type*) [CommRing R] := PowerSeries (Polynomial R)

/-- Taylor expansion at one, then multiplication of the j-th Taylor
coefficient by t^j X^j, followed by summation over powers of z=t. -/
def substitute (f : Series R) : Series R :=
  PowerSeries.mk fun k => ∑ j ∈ Finset.range (k+1),
    Polynomial.monomial j ((taylor 1 (PowerSeries.coeff (k-j) f)).coeff j)

theorem double_coeff (f : Series R) (k j : ℕ) :
    (PowerSeries.coeff k (substitute f)).coeff j =
      if j ≤ k then (taylor 1 (PowerSeries.coeff (k-j) f)).coeff j else 0 := by
  simp [substitute, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']

theorem recover (f : Series R) (n j : ℕ) :
    (PowerSeries.coeff (n+j) (substitute f)).coeff j =
      (taylor 1 (PowerSeries.coeff n f)).coeff j := by
  simp [double_coeff]

theorem substitute_injective : Function.Injective (substitute (R := R)) := by
  intro f g he
  apply PowerSeries.ext
  intro n
  apply Polynomial.taylor_injective 1
  apply Polynomial.ext
  intro j
  rw [← recover, he, recover]

@[simp] theorem substitute_zero : substitute (0 : Series R) = 0 := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  simp [double_coeff]

theorem substitute_add (f g : Series R) :
    substitute (f+g) = substitute f + substitute g := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  by_cases hj : j ≤ k <;> simp [double_coeff, hj]

theorem substitute_X_mul (f : Series R) :
    substitute (PowerSeries.X*f) = PowerSeries.X*substitute f := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  cases k with
  | zero => rw [double_coeff]; cases j <;> simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, double_coeff, double_coeff]
    by_cases hj : j ≤ k
    · rw [if_pos hj, if_pos (by omega : j ≤ k+1)]
      have he : k+1-j = (k-j)+1 := by omega
      rw [he, PowerSeries.coeff_succ_X_mul]
    · by_cases he : j = k+1
      · subst j
        simp
      · simp [hj, show ¬ j ≤ k+1 by omega]

theorem substitute_shifted_weight_mul (f : Series R) :
    substitute (PowerSeries.C (Polynomial.X-1)*f) =
      PowerSeries.X*(PowerSeries.C Polynomial.X*substitute f) := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  have hs : taylor (1 : R) (Polynomial.X-1) = Polynomial.X := by
    simp [Polynomial.taylor_apply]
  cases k with
  | zero =>
    rw [double_coeff]
    simp only [PowerSeries.coeff_C_mul, Polynomial.taylor_mul, hs]
    cases j <;> simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, double_coeff]
    simp only [PowerSeries.coeff_C_mul, Polynomial.taylor_mul, hs]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Polynomial.coeff_X_mul, double_coeff, Nat.succ_le_succ_iff,
        Nat.succ_sub_succ_eq_sub]

def weightEval : Polynomial R →+* Series R :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp Polynomial.C)
    (1 + PowerSeries.X * PowerSeries.C Polynomial.X)

@[simp] theorem weightEval_C (a : R) :
    weightEval (Polynomial.C a) = PowerSeries.C (Polynomial.C a) := by simp [weightEval]

@[simp] theorem weightEval_X :
    weightEval (Polynomial.X : Polynomial R) =
      1 + PowerSeries.X * PowerSeries.C Polynomial.X := by simp [weightEval]

theorem substitute_weight_mul (f : Series R) :
    substitute (PowerSeries.C Polynomial.X*f) = weightEval Polynomial.X*substitute f := by
  have he : PowerSeries.C Polynomial.X*f = PowerSeries.C (Polynomial.X-1)*f+f := by
    rw [map_sub, map_one]
    ring
  rw [he, substitute_add, substitute_shifted_weight_mul, weightEval_X]
  ring

theorem substitute_scalar_mul (a : R) (f : Series R) :
    substitute (PowerSeries.C (Polynomial.C a)*f) =
      PowerSeries.C (Polynomial.C a)*substitute f := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  simp only [double_coeff, PowerSeries.coeff_C_mul, Polynomial.taylor_mul,
    Polynomial.taylor_C, Polynomial.coeff_C_mul]
  by_cases hj : j ≤ k <;> simp [hj]

theorem substitute_C_mul (p : Polynomial R) (f : Series R) :
    substitute (PowerSeries.C p*f) = weightEval p*substitute f := by
  induction p using Polynomial.induction_on generalizing f with
  | C a => rw [weightEval_C, substitute_scalar_mul]
  | add p q hp hq =>
    rw [map_add, add_mul, substitute_add, hp, hq, map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, mul_assoc, ih, substitute_weight_mul]
    simp only [map_mul, mul_assoc]

@[simp] theorem substitute_one : substitute (1 : Series R) = 1 := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  rw [double_coeff]
  cases k with
  | zero => cases j <;> simp [Polynomial.coeff_one]
  | succ k =>
    by_cases hj : j ≤ k+1
    · rw [if_pos hj]
      by_cases he : j = k+1
      · subst j
        simp [Polynomial.coeff_one]
      · have hp : k+1-j ≠ 0 := by omega
        simp [PowerSeries.coeff_one, hp]
    · simp [hj]

theorem substitute_C (p : Polynomial R) : substitute (PowerSeries.C p) = weightEval p := by
  simpa using substitute_C_mul p (1 : Series R)

theorem substitute_mul (f g : Series R) : substitute (f*g) = substitute f*substitute g := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f with
  | zero =>
    have h := PowerSeries.eq_X_mul_shift_add_const f
    conv_lhs => rw [h, add_mul, mul_assoc, substitute_add, substitute_X_mul, substitute_C_mul]
    conv_rhs => rw [h, substitute_add, substitute_X_mul, substitute_C, add_mul, mul_assoc]
    simp
  | succ n ih =>
    have h := PowerSeries.eq_X_mul_shift_add_const f
    conv_lhs => rw [h, add_mul, mul_assoc, substitute_add, substitute_X_mul, substitute_C_mul]
    conv_rhs => rw [h, substitute_add, substitute_X_mul, substitute_C, add_mul, mul_assoc]
    simp only [map_add, PowerSeries.coeff_succ_X_mul, ih]

/-- The injective substitution as a ring homomorphism; it maps z to t and
the constant coefficient s to 1+tX. -/
def substituteHom : Series R →+* Series R where
  toFun := substitute
  map_zero' := substitute_zero
  map_add' := substitute_add
  map_one' := substitute_one
  map_mul' := substitute_mul

theorem substitute_X : substitute (PowerSeries.X : Series R) = PowerSeries.X := by
  simpa using substitute_X_mul (1 : Series R)

def eulerT (f : Series R) : Series R :=
  PowerSeries.X * PowerSeries.derivative (Polynomial R) f

def eulerX (f : Series R) : Series R :=
  PowerSeries.mk fun n => Polynomial.X * (PowerSeries.coeff n f).derivative

theorem coeff_eulerT (f : Series R) (k : ℕ) :
    PowerSeries.coeff k (eulerT f) = (k : Polynomial R) * PowerSeries.coeff k f := by
  cases k with
  | zero => simp [eulerT]
  | succ k => simp [eulerT, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

theorem coeff_eulerX (f : Series R) (k j : ℕ) :
    (PowerSeries.coeff k (eulerX f)).coeff j =
      (j : R) * (PowerSeries.coeff k f).coeff j := by
  cases j with
  | zero => simp [eulerX]
  | succ j => simp [eulerX, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]

private theorem poly_nat_mul_coeff (k j : ℕ) (p : Polynomial R) :
    ((k : Polynomial R) * p).coeff j = (k : R) * p.coeff j := by
  rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]

/-- The original z-Euler derivative becomes the t-Euler derivative minus
the coefficient-variable X-Euler derivative. -/
theorem substitute_euler (f : Series R) :
    substitute (eulerT f) = eulerT (substitute f) - eulerX (substitute f) := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  simp only [map_sub, Polynomial.coeff_sub, coeff_eulerT, coeff_eulerX, double_coeff,
    poly_nat_mul_coeff]
  by_cases hj : j ≤ k
  · rw [if_pos hj, if_pos hj, Polynomial.taylor_mul]
    have hn (v : ℕ) : taylor (1 : R) (v : Polynomial R) = v := by
      exact map_natCast (taylorAlgHom (1 : R)) v
    rw [hn, poly_nat_mul_coeff, Nat.cast_sub hj]
    ring
  · simp [hj]

theorem substitute_derivative (f : Series R) :
    PowerSeries.X * substitute (PowerSeries.derivative (Polynomial R) f) =
      eulerT (substitute f) - eulerX (substitute f) := by
  rw [← substitute_X_mul]
  exact substitute_euler f

end Elizalde.Homogeneous
