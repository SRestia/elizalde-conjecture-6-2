import HomogeneousSubstitution

/-! Restoring an ordinary differential equation from the homogeneous
specialization. The powers of time remove every division by t. -/

noncomputable section
namespace Elizalde.Homogeneous

variable {R : Type*} [CommRing R]

def transformedEuler (g : Series R) := eulerT g - eulerX g

/-- The falling factorial of the transformed Euler operator. -/
def fallingEuler : ℕ → Series R → Series R
  | 0, g => g
  | r+1, g => transformedEuler (fallingEuler r g) - (r : Series R) * fallingEuler r g

private theorem weighted_derivative_step (r : ℕ) (g : Series R) :
    eulerT (PowerSeries.X^r * g) - (r : Series R) * (PowerSeries.X^r * g) =
      PowerSeries.X^(r+1) * PowerSeries.derivative (Polynomial R) g := by
  apply PowerSeries.ext
  intro k
  have hcast : (r : Series R) = PowerSeries.C (r : Polynomial R) := (map_natCast PowerSeries.C r).symm
  rw [map_sub, coeff_eulerT, hcast, PowerSeries.coeff_C_mul]
  simp only [PowerSeries.coeff_X_pow_mul']
  by_cases h : r < k
  · rw [if_pos h.le, if_pos (by omega : r+1 ≤ k), PowerSeries.coeff_derivative]
    have hk : k-(r+1)+1 = k-r := by omega
    have hq : ((k-(r+1) : ℕ) : Polynomial R) + 1 = (k : Polynomial R) - r := by
      rw [← Nat.cast_one (R := Polynomial R), ← Nat.cast_add, hk, Nat.cast_sub h.le]
    rw [hk, hq]
    ring
  · by_cases he : r=k
    · subst k
      simp
    · simp [show ¬r ≤ k by omega, show ¬r+1 ≤ k by omega]
theorem fallingEuler_substitute (r : ℕ) (f : Series R) :
    fallingEuler r (substitute f) =
      PowerSeries.X^r * substitute ((PowerSeries.derivative (Polynomial R))^[r] f) := by
  induction r with
  | zero => simp [fallingEuler]
  | succ r ih =>
    let g := (PowerSeries.derivative (Polynomial R))^[r] f
    have hm (i : ℕ) (h : Series R) :
        substitute (PowerSeries.X^i * h) = PowerSeries.X^i * substitute h := by
      change substituteHom (PowerSeries.X^i * h) = _
      rw [map_mul, map_pow]
      change substitute PowerSeries.X ^ i * substitute h = _
      rw [substitute_X]
    have hstep := congrArg (substituteHom (R := R)) (weighted_derivative_step r g)
    rw [map_sub, map_mul, map_natCast] at hstep
    change substitute (eulerT (PowerSeries.X^r * g)) - (r : Series R) * substitute (PowerSeries.X^r * g) =
      substitute (PowerSeries.X^(r+1) * PowerSeries.derivative _ g) at hstep
    rw [substitute_euler, hm, hm] at hstep
    simpa only [fallingEuler, ih, transformedEuler, Function.iterate_succ_apply', g] using hstep

/-- For an operator of order at most m, the transformed equation is obtained
by multiplying through by t^m. Its vanishing implies the original equation
over any commutative coefficient ring. -/
theorem ode_of_transformed (m : ℕ) (p : Fin (m+1) → Series R) (f : Series R)
    (h : ∑ i, substitute (p i) * (PowerSeries.X^(m-i.val) *
      fallingEuler i.val (substitute f)) = 0) :
    ∑ i, p i * (PowerSeries.derivative (Polynomial R))^[i.val] f = 0 := by
  have term (i : Fin (m+1)) :
      substitute (p i) * (PowerSeries.X^(m-i.val) * fallingEuler i.val (substitute f)) =
        PowerSeries.X^m * substitute (p i * (PowerSeries.derivative (Polynomial R))^[i.val] f) := by
    rw [fallingEuler_substitute, substitute_mul]
    have hh : (PowerSeries.X : Series R)^(m-i.val) * PowerSeries.X^i.val = PowerSeries.X^m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : i.val ≤ m)]
    linear_combination substitute (p i) * substitute ((PowerSeries.derivative (Polynomial R))^[i.val] f) * hh
  simp_rw [term] at h
  rw [← Finset.mul_sum] at h
  have hzero := PowerSeries.X_pow_mul_cancel (show PowerSeries.X^m *
      (∑ i, substitute (p i * (PowerSeries.derivative (Polynomial R))^[i.val] f)) =
      PowerSeries.X^m * 0 by simpa using h)
  apply substitute_injective
  change substituteHom _ = substituteHom (0 : Series R)
  rw [map_sum, map_zero]
  exact hzero

end Elizalde.Homogeneous
