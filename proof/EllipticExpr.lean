import EllipticGrid
import PolynomialGrid

/-! Degree certificates for expression trees and nested Horner polynomial data.
All semantic values are integers; this module uses no native decision procedure. -/

namespace Elizalde.EllipticExpr
open Elizalde.PolynomialGrid
open Elizalde.EllipticGrid

inductive Axis | u | s | z
  deriving DecidableEq

inductive E
  | const (v : Int)
  | var (axis : Axis)
  | add (a b : E)
  | sub (a b : E)
  | mul (a b : E)
  | pow (a : E) (n : Nat)

def E.value (u s z : Int) : E → Int
  | .const c => c
  | .var .u => u
  | .var .s => s
  | .var .z => z
  | .add a b => a.value u s z + b.value u s z
  | .sub a b => a.value u s z - b.value u s z
  | .mul a b => a.value u s z * b.value u s z
  | .pow a n => a.value u s z ^ n

def E.degree (i : Axis) : E → Nat
  | .const _ => 0
  | .var j => if i=j then 1 else 0
  | .add a b | .sub a b => max (a.degree i) (b.degree i)
  | .mul a b => a.degree i + b.degree i
  | .pow a n => n*a.degree i

def line (i : Axis) (u s z t : Int) (e : E) : Int :=
  match i with
  | .u => e.value t s z
  | .s => e.value u t z
  | .z => e.value u s t

theorem E.slice (e : E) (i : Axis) (u s z : Int) :
    Slice (e.degree i) (fun t => line i u s z t e) := by
  induction e with
  | const c => cases i <;> exact Slice.const c
  | var j =>
    cases i <;> cases j <;>
      first | exact Slice.var | exact Slice.const u | exact Slice.const s | exact Slice.const z
  | add a b ha hb => cases i <;> exact ha.add hb
  | sub a b ha hb => cases i <;> exact ha.sub hb
  | mul a b ha hb => cases i <;> exact ha.mul hb
  | pow a n ha => cases i <;> exact ha.pow n

/-- Avoid a fictitious extra degree from multiplying an empty tail by X. -/
def horner (x : E) : List E → E
  | [] => .const 0
  | [h] => h
  | h::j::rest => .add h (.mul x (horner x (j::rest)))

theorem horner_value (x : E) (xs : List E) (u s z : Int) :
    (horner x xs).value u s z =
      eval (x.value u s z) (xs.map (E.value u s z)) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [horner, eval]
    | cons b t =>
      change a.value u s z + x.value u s z*(horner x (b::t)).value u s z =
        a.value u s z + x.value u s z*eval (x.value u s z) ((b::t).map (E.value u s z))
      rw [ih]

def weighted (n : Nat) : List E → List E
  | [] => []
  | a::t => .mul (.const n) a :: weighted (n+1) t

theorem withDerivative_fst (x : Int) (xs : List Int) :
    (withDerivative x xs).1 = eval x xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [withDerivative, eval, ih]

private theorem weighted_value (x : E) (xs : List E) (u s z : Int) (n : Nat) :
    eval (x.value u s z) ((weighted n xs).map (E.value u s z)) =
      (n : Int)*eval (x.value u s z) (xs.map (E.value u s z))
      + x.value u s z*(withDerivative (x.value u s z) (xs.map (E.value u s z))).2 := by
  induction xs generalizing n with
  | nil => simp [eval, weighted, withDerivative]
  | cons a t ih =>
    simp only [weighted, List.map_cons, eval, E.value, withDerivative, ih, Nat.cast_add,
      Nat.cast_one, withDerivative_fst]
    ring

def diffHorner (x : E) (xs : List E) : E :=
  horner x (weighted 1 xs.tail)

theorem diffHorner_value (x : E) (xs : List E) (u s z : Int) :
    (diffHorner x xs).value u s z =
      (withDerivative (x.value u s z) (xs.map (E.value u s z))).2 := by
  cases xs with
  | nil => rfl
  | cons a t =>
    simp only [diffHorner, List.tail_cons, horner_value, weighted_value,
      Nat.cast_one, one_mul, List.map_cons, withDerivative, withDerivative_fst]

theorem paired_components (x : Int) (vs : List (Int × Int)) :
    paired x vs = (eval x (vs.map Prod.fst), eval x (vs.map Prod.snd)) := by
  induction vs with
  | nil => rfl
  | cons a t ih => simp [paired, eval, ih]

inductive Mode | plain | du | dz

def table (kind : Mode) (cube : Cube) : E :=
  let S := fun row : List Int => horner (.var .s) (row.map E.const)
  let Z := match kind with | .dz => diffHorner (.var .z) | _ => horner (.var .z)
  let U := match kind with | .du => diffHorner (.var .u) | _ => horner (.var .u)
  U (cube.map fun square => Z (square.map S))

theorem table_plain (cube : Cube) (u s z : Int) :
    (table .plain cube).value u s z = eval u ((atS s cube).map (eval z)) := by
  simp [table, horner_value, E.value, atS, List.map_map, Function.comp_def]

theorem table_du (cube : Cube) (u s z : Int) :
    (table .du cube).value u s z = (withDerivative u ((atS s cube).map (eval z))).2 := by
  simp [table, diffHorner_value, horner_value, E.value, atS, List.map_map, Function.comp_def]

theorem table_dz (cube : Cube) (u s z : Int) :
    (table .dz cube).value u s z = (paired u ((atS s cube).map (withDerivative z))).2 := by
  simp [table, diffHorner_value, horner_value, E.value, atS, List.map_map,
    Function.comp_def, paired_components]

end Elizalde.EllipticExpr
