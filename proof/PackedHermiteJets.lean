import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-! Truncated normalized Taylor jets in one variable. The defect is the
difference between differentiating the coefficients and the jet variable. -/
namespace Elizalde.PackedJets
open Polynomial
open scoped Differential

noncomputable section
variable {K : Type*} [CommRing K] [Differential K]

def defect : Derivation ℤ K[X] K[X] :=
  Differential.mapCoeffs - Polynomial.derivative'.restrictScalars ℤ

def Correct (n : Nat) (p : K[X]) : Prop := X^n ∣ defect p

theorem defect_coeff (p : K[X]) (i : Nat) :
    (defect p).coeff i = (p.coeff i)′ - p.coeff (i+1) * (i+1) := by
  change (Differential.mapCoeffs p - derivative p).coeff i = _
  simp only [coeff_sub,Differential.coeff_mapCoeffs,coeff_derivative]

theorem correct_iff (p : K[X]) (n : Nat) :
    Correct n p ↔ ∀ i < n, (p.coeff i)′ = p.coeff (i+1) * (i+1) := by
  simp only [Correct,X_pow_dvd_iff,defect_coeff,sub_eq_zero]

theorem Correct.weaken {p : K[X]} {m n : Nat} (hp : Correct n p) (h : m ≤ n) :
    Correct m p := by
  exact (correct_iff _ _).2 fun i hi => (correct_iff _ _).1 hp i (by omega)

theorem Correct.add {p q : K[X]} {n : Nat} (hp : Correct n p) (hq : Correct n q) :
    Correct n (p+q) := by
  unfold Correct at *
  rw [map_add]
  exact dvd_add hp hq

theorem Correct.mul {p q : K[X]} {n : Nat} (hp : Correct n p) (hq : Correct n q) :
    Correct n (p*q) := by
  unfold Correct at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _)

theorem Correct.congr {p q : K[X]} {n : Nat} (hp : Correct n p)
    (h : ∀ i ≤ n, p.coeff i = q.coeff i) : Correct n q := by
  apply (correct_iff _ _).2
  intro i hi
  rw [← h i (by omega), ← h (i+1) (by omega)]
  exact (correct_iff _ _).1 hp i hi

theorem Correct.differentiate {p : K[X]} {n : Nat} (hp : Correct (n+1) p) :
    Correct n (derivative p) := by
  apply (correct_iff _ _).2
  intro i hi
  rw [coeff_derivative,coeff_derivative,Derivation.leibniz]
  have hv := (correct_iff _ _).1 hp (i+1) (by omega)
  simp only [smul_eq_mul,map_add,Derivation.map_natCast,Derivation.map_one_eq_zero,add_zero,
    zero_add,mul_zero,hv,Nat.cast_add,Nat.cast_one]
  ring

theorem Correct.constant {c : K} (hc : c′ = 0) (n : Nat) : Correct n (C c) := by
  unfold Correct
  change X^n ∣ Differential.mapCoeffs (C c) - derivative (C c)
  simp [hc]

theorem Correct.coordinate {z : K} (hz : z′ = 1) (n : Nat) : Correct n (C z + X) := by
  unfold Correct
  change X^n ∣ Differential.mapCoeffs (C z + X) - derivative (C z + X)
  simp [hz]

theorem Correct.first {p : K[X]} {n : Nat} (hp : Correct n p) (hn : 0 < n) :
    (p.coeff 0)′ = (derivative p).coeff 0 := by
  simpa [coeff_derivative] using (correct_iff _ _).1 hp 0 hn

end
end Elizalde.PackedJets
