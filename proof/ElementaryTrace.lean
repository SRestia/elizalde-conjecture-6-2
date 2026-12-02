import EllipticData
import Mathlib.Tactic
import Mathlib.RingTheory.Derivation.Basic

/-! Exact dense-polynomial arithmetic for the elementary trace certificate.
The numerical equality is reduced by Lean's kernel. -/

namespace Elizalde.Elementary
open Elizalde.EllipticData

def horner {A K : Type*} [Semiring K] (φ : A → K) (x : K) : List A → K
  | [] => 0
  | a::q => φ a + x * horner φ x q

def addWith {A : Type*} (f : A → A → A) : List A → List A → List A
  | [], q => q
  | p, [] => p
  | a::p,b::q => f a b :: addWith f p q

theorem horner_add {A K : Type*} [CommRing K] (φ : A → K) (add : A → A → A)
    (ha : ∀ a b, φ (add a b) = φ a + φ b) (x : K) (p q : List A) :
    horner φ x (addWith add p q) = horner φ x p + horner φ x q := by
  induction p generalizing q with
  | nil => simp [addWith, horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addWith, horner]
    | cons b q => simp only [addWith, horner, ha, ih]; ring

def pad {A : Type*} (zero : A) (n : ℕ) (p : List A) := List.replicate n zero ++ p

theorem horner_pad {A K : Type*} [CommRing K] (φ : A → K) (zero : A)
    (hz : φ zero = 0) (x : K) (n : ℕ) (p : List A) :
    horner φ x (pad zero n p) = x^n * horner φ x p := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    simp only [pad, List.replicate_succ, List.cons_append, horner, hz, zero_add] at *
    rw [ih, pow_succ]; ring

def intPoly {K : Type*} [CommRing K] (s : K) := horner (fun a : ℤ => (a : K)) s

def mulPoly (p q : List Int) : List Int :=
  match p with
  | [] => []
  | a::r => addWith (·+·) (q.map (a*·)) (0 :: mulPoly r q)

theorem horner_map_mul {A K : Type*} [CommRing K] (φ : A → K) (g : A → A)
    (h : K) (hg : ∀ a, φ (g a) = h*φ a) (x : K) (p : List A) :
    horner φ x (p.map g) = h * horner φ x p := by
  induction p with
  | nil => simp [horner]
  | cons a p ih => simp only [List.map_cons, horner, ih, hg]; ring

theorem eval_mulPoly {K : Type*} [CommRing K] (s : K) (p q : List Int) :
    intPoly s (mulPoly p q) = intPoly s p * intPoly s q := by
  induction p with
  | nil => simp [mulPoly, intPoly, horner]
  | cons a p ih =>
    change horner _ _ (addWith _ _ _) = _
    rw [horner_add _ _ (fun a b => Int.cast_add a b), horner_map_mul _ _ _ (fun b => Int.cast_mul a b)]
    change (a : K) * intPoly s q + ((0 : ℤ) + s * intPoly s (mulPoly p q)) =
      ((a : K) + s * intPoly s p) * intPoly s q
    rw [ih]; push_cast; ring

abbrev Square := List (List Int)

def plane {K : Type*} [CommRing K] (s z : K) := horner (intPoly s) z

def squareAdd : Square → Square → Square := addWith (addWith (·+·))

def scaled (p : List Int) (n : ℕ) (q : Square) : Square := pad [] n (q.map (mulPoly p))

theorem plane_add {K : Type*} [CommRing K] (s z : K) (p q : Square) :
    plane s z (squareAdd p q) = plane s z p + plane s z q :=
  horner_add _ _ (horner_add _ _ (fun a b => Int.cast_add a b) _) _ _ _

theorem plane_scaled {K : Type*} [CommRing K] (s z : K) (p : List Int) (n : ℕ) (q : Square) :
    plane s z (scaled p n q) = z^n * (intPoly s p * plane s z q) := by
  unfold plane scaled
  rw [horner_pad (intPoly s) [] rfl z n _, horner_map_mul (intPoly s) _ _ (eval_mulPoly s p)]

def testZero (p : Square) := p.all (fun row => row.all (· == 0))

theorem plane_eq_zero {K : Type*} [CommRing K] (s z : K) (p : Square) (h : testZero p = true) :
    plane s z p = 0 := by
  have hrow (q : List Int) (hq : q.all (· == 0) = true) : intPoly s q = 0 := by
    induction q with
    | nil => rfl
    | cons a q ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hq
      change (a : K) + s*intPoly s q = 0
      simp [hq.1, ih hq.2]
  induction p with
  | nil => rfl
  | cons q p ih =>
    change (q.all (· == 0) && testZero p) = true at h
    rw [Bool.and_eq_true] at h
    change intPoly s q + z*plane s z p = 0
    simp [hrow q h.1, ih h.2]

def traceSquare : Square :=
  let y := [-3,3,-1]
  squareAdd (scaled [-2,2] 6 operator_0)
    (squareAdd (scaled y 5 operator_0)
    (squareAdd (scaled (y.map (-1*·)) 4 operator_1)
    (squareAdd (scaled (y.map (2*·)) 3 operator_2)
    (squareAdd (scaled (y.map (-6*·)) 2 operator_3)
    (squareAdd (scaled (y.map (24*·)) 1 operator_4)
      (scaled (y.map (-120*·)) 0 operator_5))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trace_verified : testZero traceSquare = true := by decide +kernel

def traceNumerator {K : Type*} [CommRing K] (s z : K) :=
  let y := -(s-1)^2+(s-1)-1
  (2*(s-1)*z+y)*z^5 * plane s z operator_0 -
    y*z^4 * plane s z operator_1 + 2*y*z^3 * plane s z operator_2 -
    6*y*z^2 * plane s z operator_3 + 24*y*z * plane s z operator_4 -
    120*y * plane s z operator_5

theorem traceNumerator_zero {K : Type*} [CommRing K] (s z : K) : traceNumerator s z = 0 := by
  have h := plane_eq_zero s z traceSquare trace_verified
  simp only [traceSquare, plane_add, plane_scaled] at h
  norm_num [intPoly, horner] at h
  unfold traceNumerator
  linear_combination h

/-- The even trace produced by the rational poles of the formal kernel. -/
def rationalTrace {K : Type*} [Field K] (s z : K) :=
  let c := s-1
  (-(c^2)+2*c*z+c-1) / (2*z*(c-1)*(1+c^2))

/-- The six rows of the published operator acting through a derivation. -/
def operatorApply {K : Type*} [Field K] (D : K → K) (s z f : K) :=
  plane s z operator_0 * f + plane s z operator_1 * D f +
  plane s z operator_2 * D (D f) + plane s z operator_3 * D (D (D f)) +
  plane s z operator_4 * D (D (D (D f))) + plane s z operator_5 * D (D (D (D (D f))))

theorem rationalTrace_annihilated {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (D : Derivation ℚ K K) (s z : K) (hs : D s = 0) (hz : D z = 1)
    (hne : z ≠ 0) (hd : s-1-1 ≠ 0) (hu : 1+(s-1)^2 ≠ 0) :
    operatorApply D s z (rationalTrace s z) = 0 := by
  let c := s-1
  let y := -(c^2)+c-1
  let a := c/((c-1)*(1+c^2))
  let b := y/(2*(c-1)*(1+c^2))
  let v := z⁻¹
  have hc : D c = 0 := by simp [c, hs]
  have hy : D y = 0 := by simp [y, Derivation.leibniz_pow, hc]
  have ha : D a = 0 := by simp [a, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hc]
  have htwo : D 2 = 0 := D.map_natCast 2
  have hb : D b = 0 := by simp [b, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hc, hy, htwo]
  have hv : D v = -v^2 := by simp [v, D.leibniz_inv, hz]
  have hrep : rationalTrace s z = a + b*v := by
    dsimp [rationalTrace, a, b, c, y, v]
    field_simp
    ring
  have d1 : D (a+b*v) = -(b*v^2) := by
    simp [D.leibniz, ha, hb, hv, mul_comm]
  have step (n : ℕ) (m : ℤ) : D ((m : K)*(b*v^n)) = -(m : K)*n*(b*v^(n-1)*v^2) := by
    simp [D.leibniz, Derivation.leibniz_pow, hv, hb]; ring
  have d2 : D (-(b*v^2)) = 2*(b*v^3) := by
    convert! step 2 (-1) using 1 <;> norm_num
    ring
  have d3 : D (2*(b*v^3)) = -6*(b*v^4) := by
    convert! step 3 2 using 1 <;> norm_num
    ring
  have d4 : D (-6*(b*v^4)) = 24*(b*v^5) := by
    convert! step 4 (-6) using 1 <;> norm_num
    ring
  have d5 : D (24*(b*v^5)) = -120*(b*v^6) := by
    convert! step 5 24 using 1 <;> norm_num
    ring
  simp only [operatorApply, hrep, d1, d2, d3, d4, d5]
  dsimp [a,b,v,y,c]
  have he := traceNumerator_zero s z
  dsimp only [traceNumerator] at he
  field_simp
  linear_combination he
end Elizalde.Elementary
