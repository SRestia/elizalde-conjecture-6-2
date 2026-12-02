import EllipticExpr

/-! The seven explicit cleared polynomial identities for the elliptic certificate.
The first six identify the numerator derivatives, and the seventh is the Hermite
primitive identity for the five-order operator. -/

namespace Elizalde.EllipticIdentities
open Elizalde.EllipticExpr Elizalde.EllipticGrid
open Elizalde.EllipticData

local instance (n : Nat) : OfNat E n := ⟨E.const n⟩
local instance : Add E := ⟨E.add⟩
local instance : Sub E := ⟨E.sub⟩
local instance : Mul E := ⟨E.mul⟩
local instance : Pow E Nat := ⟨E.pow⟩

private abbrev U := E.var .u
private abbrev S := E.var .s
private abbrev Z := E.var .z

structure CurveE where
  r : E
  rz : E
  ru : E
  v : E
  vz : E
  vu : E

def model : CurveE :=
  let t := (S-1)^2
  let a := 1-t
  let b := 2*t
  let e := (0-t)-4*Z^2
  let mid := a*b-2*a*e+b^2
  let inner := (U+4*Z^2)^2-4*Z^2
  ⟨a^2*U^2+mid*U+e*(a+b+e), (0-8*Z)*((0-2*a)*U+a+b+2*e), 2*a^2*U+mid,
   (1-4*U)*inner, (1-4*U)*(16*Z*(U+4*Z^2)-8*Z),
   (0-4)*inner+(1-4*U)*2*(U+4*Z^2)⟩

def next (i : Nat) (p : Cube) : E :=
  2*Z*model.r*model.v*table .dz p -
  (E.const (2*(i+1))*model.r*model.v+E.const (2*(i+1))*Z*model.rz*model.v+
   E.const (2*i+1)*Z*model.r*model.vz)*table .plain p

/-- The upstream coefficient table has a common width in z. Removing empty
terminal rows keeps the actual degree of each individual operator coefficient. -/
def trimOperator : Square → Square
  | [] => []
  | a::t =>
    match trimOperator t with
    | [] => if a.isEmpty then [] else [a]
    | b::rest => a::b::rest

private theorem trim_eval (op : Square) (s z : Int) :
    eval z ((trimOperator op).map (eval s)) = eval z (op.map (eval s)) := by
  induction op with
  | nil => rfl
  | cons a t ih =>
    cases h : trimOperator t with
    | nil =>
      simp [h, eval] at ih
      cases a <;> simp [trimOperator, h, eval, ← ih]
    | cons b rest =>
      simp only [trimOperator, h, List.map_cons, eval]
      simp only [h, List.map_cons, eval] at ih
      rw [ih]

def equationsWith (o0 o1 o2 o3 o4 o5 : Square) (b p0 p1 p2 p3 p4 p5 : Cube) : List E :=
  let q := 2*Z*model.r*model.v
  let term := fun op num => table .plain [trimOperator op]*table .plain num
  let lhs := (((((term o0 p0*q+term o1 p1)*q+term o2 p2)*q+term o3 p3)*q+
    term o4 p4)*q+term o5 p5)
  [table .plain p0 - (1-2*Z)*(1-4*U)*(U+2*Z+4*Z^2),
   table .plain p1-next 0 p0, table .plain p2-next 1 p1,
   table .plain p3-next 2 p2, table .plain p4-next 3 p3, table .plain p5-next 4 p4,
   lhs-(32*model.r*model.v*table .du b -
    (160*model.ru*model.v+144*model.r*model.vu)*table .plain b)]

def equations := equationsWith operator_0 operator_1 operator_2 operator_3
  operator_4 operator_5 witness num0 num1 num2 num3 num4 num5

private theorem value_add (u s z : Int) (a b : E) :
  (a+b).value u s z = a.value u s z + b.value u s z := rfl
private theorem value_sub (u s z : Int) (a b : E) :
  (a-b).value u s z = a.value u s z - b.value u s z := rfl
private theorem value_mul (u s z : Int) (a b : E) :
  (a*b).value u s z = a.value u s z * b.value u s z := rfl
private theorem value_pow (u s z : Int) (a : E) (n : Nat) :
  (a^n).value u s z = a.value u s z ^ n := rfl
private theorem value_num (u s z : Int) (n : Nat) :
  (OfNat.ofNat n : E).value u s z = (n : Int) := rfl

private theorem model_values (u s z : Int) :
    model.r.value u s z = (curve u s z).r ∧
    model.rz.value u s z = (curve u s z).rz ∧
    model.ru.value u s z = (curve u s z).ru ∧
    model.v.value u s z = (curve u s z).v ∧
    model.vz.value u s z = (curve u s z).vz ∧
    model.vu.value u s z = (curve u s z).vu := by
  simp [model, curve, value_add, value_sub, value_mul, value_pow, U, S, Z, E.value,
    neg_mul]

private theorem table_plain_paired (cube : Cube) (u s z : Int) :
    (table .plain cube).value u s z =
    (paired u ((atS s cube).map (withDerivative z))).1 := by
  simp [table_plain, paired_components, List.map_map, Function.comp_def, withDerivative_fst]

private theorem table_operator (op : Square) (u s z : Int) :
    (table .plain [trimOperator op]).value u s z = eval z (op.map (eval s)) := by
  simp [table_plain, atS, eval, trim_eval]

private def numericalRows (s z : Int) (ops : List Square) (b : Cube) (ps : List Cube) : ZData :=
  ⟨ops.map (fun op => eval z (op.map (eval s))),
   (atS s b).map (eval z),
   ps.map (fun p => (atS s p).map (withDerivative z))⟩

set_option linter.unusedSimpArgs false in
private theorem equationsWith_iff (u s z : Int)
    (o0 o1 o2 o3 o4 o5 : Square) (b p0 p1 p2 p3 p4 p5 : Cube) :
    checkAt u s z (numericalRows s z [o0,o1,o2,o3,o4,o5] b [p0,p1,p2,p3,p4,p5]) = true ↔
    ∀ e ∈ equationsWith o0 o1 o2 o3 o4 o5 b p0 p1 p2 p3 p4 p5, e.value u s z = 0 := by
  obtain ⟨hr,hrz,hru,hv,hvz,hvu⟩ := model_values u s z
  simp only [checkAt, numericalRows, List.map_cons, List.map_nil, List.head!_cons,
    List.zip_cons_cons, List.zip_nil_left, List.foldl_cons, List.foldl_nil,
    recurrence, Bool.and_eq_true, beq_iff_eq, equationsWith, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, true_and, and_true,
    next, value_add, value_sub, value_mul, value_pow, value_num, table_operator,
    table_du, table_dz, table_plain_paired, hr, hrz, hru, hv, hvz, hvu,
    E.value, zero_add, mul_zero, sub_eq_zero]
  simp only [U, Z, E.value, Nat.cast_ofNat, Nat.cast_add, Nat.cast_mul,
    withDerivative_fst, paired_components, List.map_map, Function.comp_def, mul_comm]
  norm_num
  simp only [atS, List.map_cons, List.map_nil, eval, List.map_map, Function.comp_def,
    zero_mul, mul_zero, add_zero, withDerivative_fst, not_false_eq_true, trim_eval,
    and_true]
  tauto

theorem equations_iff (u s z : Int) :
    checkAt u s z (specializeZ z (specializeS s)) = true ↔
    ∀ e ∈ equations, e.value u s z = 0 := by
  exact equationsWith_iff u s z _ _ _ _ _ _ _ _ _ _ _ _ _

end Elizalde.EllipticIdentities
