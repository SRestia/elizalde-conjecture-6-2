import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic identities for the conic summand in the repaired Dyck kernel. -/

noncomputable section
namespace Elizalde.KernelConic

variable {K : Type*} [Field K]

def pole (c z w : K) : K := w^2 - c^2*(1-w)^2 - 4*z^2

def divided (c z w : K) : K := (1-c^2)*(w+2*z)+2*c^2

theorem divided_difference (c z w : K) :
    (w-2*z)*divided c z w = pole c z w + c^2*(1-2*z)^2 := by
  unfold divided pole
  ring

/-- Rational factor in the difference of the two residues at a moving pole. -/
def residueFactor (c z w : K) : K :=
  -(c^2*(c+1)*(1-2*z)*(1-2*w)*(1-w)) /
    (2*z*(1+c^2)*(w-2*z)*((1-w)-2*z)*(w+c^2*(1-w)))

/-- Representative before polynomial remainder modulo the pole quadratic. -/
def representative (c z w : K) : K :=
  -((c+1)*(1-2*w)*(1-w)*((1-w)+2*z)*divided c z w) /
    (2*z*(1+c^2)*(1-2*z))

/-- At a pole this numerator yields precisely the desired radical residue.
Only the displayed denominators have to be nonzero. -/
theorem representative_at_pole (c z w : K) (hp : pole c z w = 0)
    (hz : 2*z*(1+c^2) ≠ 0) (hone : 1-2*z ≠ 0)
    (hw : w-2*z ≠ 0) (hv : (1-w)-2*z ≠ 0) (hd : w+c^2*(1-w) ≠ 0) :
    representative c z w =
      (w+c^2*(1-w))*((1-w)^2-4*z^2)*residueFactor c z w := by
  have h := divided_difference c z w
  rw [hp, zero_add] at h
  have hf : (1-w)^2-4*z^2 = ((1-w)-2*z)*((1-w)+2*z) := by ring
  unfold representative residueFactor
  rw [hf]
  apply (div_eq_iff (mul_ne_zero hz hone)).2
  rw [mul_div_assoc', mul_comm (_ / _) _, ← mul_div_assoc']
  simp only [← mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hz hw) hv) hd)).2
  linear_combination -((c+1)*(1-2*w)*(1-w)*((1-w)+2*z)*
    (2*z*(1+c^2))*((1-w)-2*z)*(w+c^2*(1-w)))*h

def leftCoordinate (z r : K) : K := 1-z*(r+r⁻¹)

def radical (z r : K) : K := z*(r⁻¹-r)

def quartic (c z r : K) : K :=
  (r-z*(r^2+1))^2-c^2*z^2*(r^2+1)^2-4*z^2*r^2

theorem radical_squared (z r : K) (hr : r ≠ 0) :
    radical z r ^ 2 = (1-leftCoordinate z r)^2 - 4*z^2 := by
  unfold radical leftCoordinate
  field_simp
  ring

theorem quartic_eq (c z r : K) (hr : r ≠ 0) :
    quartic c z r = r^2 * pole c z (leftCoordinate z r) := by
  unfold quartic pole leftCoordinate
  field_simp
  ring

theorem conic_fraction (c z r n : K) (hr : r ≠ 0)
    (hb : radical z r ≠ 0) :
    (n/(radical z r * pole c z (leftCoordinate z r))) * (radical z r/r) =
      r*n/quartic c z r := by
  rw [quartic_eq c z r hr]
  by_cases hp : pole c z (leftCoordinate z r) = 0
  · simp [hp]
  · field_simp

end Elizalde.KernelConic
