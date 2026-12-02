import ElementaryCircuit
import ElementaryData
import ElementaryRadical
import EllipticData

namespace Elizalde.ElementaryQ
open Elizalde.ElementaryPacking Elizalde.ElementaryData Elizalde.EllipticData

instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨.sub⟩
instance : Mul Expr := ⟨.mul⟩
instance : HPow Expr ℕ Expr := ⟨.pow⟩
instance (n : ℕ) : OfNat Expr n := ⟨.lit n⟩

def plus : Expr → Expr → Expr
  | .lit 0,b => b
  | a,.lit 0 => a
  | a,b => a+b

def times' : Expr → Expr → Expr
  | .lit 0,_ | _,.lit 0 => 0
  | .lit 1,b => b
  | a,.lit 1 => a
  | a,b => a*b

def dx : Expr → Expr
  | .lit _ | .c => .lit 0
  | .x => .lit 1
  | .add p q => plus (dx p) (dx q)
  | .sub p q => plus (dx p) (times' (.lit (-1)) (dx q))
  | .mul p q => plus (times' (dx p) q) (times' p (dx q))
  | .pow p n => times' (dx p) (times' (.lit n) (.pow p (n-1)))

theorem plus_eval {K : Type*} [CommRing K] (c x : K) (p q : Expr) :
    (plus p q).eval c x = p.eval c x + q.eval c x := by
  unfold plus; split <;> simp [Expr.eval]

theorem times_eval {K : Type*} [CommRing K] (c x : K) (p q : Expr) :
    (times' p q).eval c x = p.eval c x * q.eval c x := by
  unfold times'; split <;> simp [Expr.eval]

theorem deriv_eval {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (D : Derivation ℚ K K) (c x : K) (hc : D c=0) (hx : D x=1) (p : Expr) :
    D (p.eval c x) = (dx p).eval c x := by
  induction p with
  | lit a => simp [Expr.eval, dx]
  | c => simpa [Expr.eval,dx] using hc
  | x => simpa [Expr.eval,dx] using hx
  | add p q hp hq => simp only [Expr.eval, dx, plus_eval, map_add, hp, hq]
  | sub p q hp hq =>
    simp only [Expr.eval, dx, plus_eval, times_eval, Int.cast_neg, Int.cast_one, map_sub,hp,hq]; ring
  | mul p q hp hq => simp only [Expr.eval, dx, plus_eval, times_eval, D.leibniz, smul_eq_mul,hp,hq]; ring
  | pow p n hp =>
    simp only [Expr.eval, dx, times_eval, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hp]
    simp only [Int.cast_natCast]
    ring

def hor (arg : Expr) : List Expr → Expr
  | [] => 0
  | [a] => a
  | a::b::r => plus a (times' arg (hor arg (b::r)))

def square (p : List (List Int)) : Expr :=
  hor .x (p.map fun row => hor .c (row.map .lit))

def U : ℕ → Expr
  | 0 => square n0
  | 1 => square n1
  | 2 => square n2
  | 3 => square n3
  | 4 => square n4
  | _ => square n5

def c : Expr := .c
def x : Expr := .x
def d := 2*x+c*(x^2+1)
def t := c*(1-x^2)
def k := x^2+1+2*c*x
def g := 4*x^2-t^2
def h := (1-x^2)*(2*x-t)*k
def j := k*h*g
def m := c*k*j

def initial := U 0 - (1+c*x)*(2*x-c*(x^2+1))

def residual (i : ℕ) : Expr :=
  let v := Expr.lit i
  let l := (0-2*(v+1))*k*g*dx h + (1-2*v)*k*h*dx g - 4*v*h*g*dx k
  U (i+1) + d^2*(2*j*dx (U i)+l*U i)

def homog (p : List (List Int)) : Expr :=
  ((p.zipIdx.map fun entry =>
    times' (hor (c+1) (entry.1.map .lit)) (times' (t^entry.2) ((2*d)^(27-entry.2))))).foldr plus 0

def lastResidue : Expr :=
  ((operator.zipIdx.map fun entry =>
    times' (homog entry.1) (times' (U entry.2) ((2*m)^(5-entry.2))))).foldr plus 0

def passed (e : Expr) : Bool :=
  let b := e.mass 1 1+1
  let v := e.mass b 1+1
  e.eval (b:ℤ) (v:ℤ) == 0

theorem sound {K : Type*} [CommRing K] (e : Expr) (he : passed e=true) (c x : K) : e.eval c x = 0 := by
  exact expr_zero _ _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _) (beq_iff_eq.mp he) _ _

end Elizalde.ElementaryQ
