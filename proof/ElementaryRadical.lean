import Mathlib.Tactic
import Mathlib.RingTheory.Derivation.Basic

/-! The radical-residue differential recurrence before the integer
certificate is applied. Parameter differentiation is performed at fixed c. -/

namespace Elizalde.ElementaryRadical

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

theorem root_log (D : Derivation ℚ K K) (r g : K) (hr : r^2=g) (hg : g≠0) :
    D r = r*(D g/(2*g)) := by
  have he := congrArg D hr
  simp only [Derivation.leibniz_pow, smul_eq_mul, Nat.reduceSub,
    pow_one] at he
  field_simp
  linear_combination r*he - 2*D r*hr

theorem pow_log (D : Derivation ℚ K K) (m : K) (hm : m≠0) (i : ℕ) :
    D (m^i) = m^i*((i : K)*D m / m) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp

theorem quotient_log (D : Derivation ℚ K K) (r g h m n : K) (i : ℕ)
    (hr : r^2=g) (hg : g≠0) (hh : h≠0) (hm : m≠0) :
    D (r*n/(h*m^i)) = r/(h*m^i) *
      (D n + n*(D g/(2*g)-D h/h-(i:K)*D m/m)) := by
  rw [D.leibniz_div, D.leibniz r n, D.leibniz h (m^i), root_log D r g hr hg, pow_log D m hm i]
  simp only [smul_eq_mul]
  field_simp
  ring

def kfun (c x : K) := x^2+1+2*c*x
def dfun (c x : K) := 2*x+c*(x^2+1)
def tfun (c x : K) := c*(1-x^2)
def gfun (c x : K) := 4*x^2-(tfun c x)^2
def hfun (c x : K) := (1-x^2)*(2*x-tfun c x)*kfun c x
def n0 (c x : K) := (1+c*x)*(2*x-c*(x^2+1))

def jfun (k h g : K) := k*h*g
def mfun (c k h g : K) := c*k*jfun k h g

def next (D : Derivation ℚ K K) (d k h g n : K) (i : ℕ) :=
  -d^2 * (jfun k h g * D n +
    (-((i:K)+1)*k*g*D h + (1/2-(i:K))*k*h*D g - 2*i*h*g*D k)*n)

theorem jacobian (D : Derivation ℚ K K) (c x : K) (hc : D c=0) (hx : D x=1)
    (hd : dfun c x ≠ 0) :
    D (tfun c x/(2*dfun c x)) = -c*kfun c x/(dfun c x)^2 := by
  have htwo : D 2=0 := D.map_natCast 2
  simp [tfun, dfun, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hx, hc, htwo]
  unfold kfun
  change 2*x+c*(x^2+1) ≠ 0 at hd
  field_simp
  ring

theorem residue_step (D : Derivation ℚ K K) (c d k h g r n : K) (i : ℕ)
    (hc : c≠0) (hDc : D c=0) (hk : k≠0) (hh : h≠0) (hg : g≠0) (hr : r^2=g) :
    let m := mfun c k h g
    (-d^2/(c*k)) * D (r*n/(h*m^i)) = r * next D d k h g n i /(h*m^(i+1)) := by
  let m := mfun c k h g
  have hm : m ≠ 0 := by dsimp [m, mfun, jfun]; positivity
  change (-d^2/(c*k)) * D (r*n/(h*m^i)) = _ / (h*m^(i+1))
  rw [quotient_log D r g h m n i hr hg hh hm, pow_succ m i]
  have hlog : D m/m = 2*D k/k+D h/h+D g/g := by
    dsimp [m,mfun,jfun]
    simp only [D.leibniz, hDc, smul_eq_mul, mul_zero, add_zero]
    field_simp
    ring
  rw [show (i:K)*D m/m = (i:K)*(D m/m) by ring, hlog]
  unfold next jfun
  have hm' : m = c*k*(k*h*g) := rfl
  generalize m^i = mi at *
  by_cases hmi : mi=0
  · simp [hmi]
  · rw [hm']
    field_simp
    ring

end Elizalde.ElementaryRadical
