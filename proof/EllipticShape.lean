import EllipticExpr

/-! Computing expression degree bounds from array lengths before expanding any monomial. -/

namespace Elizalde.EllipticExpr
open Elizalde.EllipticGrid

def hDegree (x : Nat) : List Nat → Nat
  | [] => 0
  | [h] => h
  | h::j::rest => max h (x+hDegree x (j::rest))

theorem horner_degree (x : E) (xs : List E) (i : Axis) :
    (horner x xs).degree i = hDegree (x.degree i) (xs.map (E.degree i)) := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t =>
      change max (a.degree i) (x.degree i + (horner x (b::t)).degree i) =
        max (a.degree i) (x.degree i+hDegree (x.degree i) ((b::t).map (E.degree i)))
      rw [ih]

theorem weighted_degree (xs : List E) (n : Nat) (i : Axis) :
    (weighted n xs).map (E.degree i) = xs.map (E.degree i) := by
  induction xs generalizing n with
  | nil => rfl
  | cons a t ih => simp [weighted, E.degree, ih]

private theorem hDegree_zeros (x : Nat) (xs : List Int) :
    hDegree x (xs.map (fun _ => 0)) = x*(xs.length-1) := by
  induction xs with
  | nil => simp [hDegree]
  | cons a t ih =>
    cases t with
    | nil => simp [hDegree]
    | cons b t =>
      change max 0 (x+hDegree x ((b::t).map (fun _ => 0))) = x*((a::b::t).length-1)
      rw [ih]
      simp [Nat.mul_add, Nat.add_comm]

private theorem degree_replicate (x n : Nat) :
    hDegree x (List.replicate n 0) = x*(n-1) := by
  simpa using hDegree_zeros x (List.replicate n (0 : Int))

def fastDegree (kind : Mode) (cube : Cube) (axis : Axis) : Nat :=
  let d (j : Axis) := if axis=j then 1 else 0
  let s := fun row : List Int => d .s*(row.length-1)
  let z := fun square : Square =>
    let rows := square.map s
    hDegree (d .z) (match kind with | .dz => rows.tail | _ => rows)
  let squares := cube.map z
  hDegree (d .u) (match kind with | .du => squares.tail | _ => squares)

theorem table_degree (kind : Mode) (cube : Cube) (axis : Axis) :
    (table kind cube).degree axis = fastDegree kind cube axis := by
  cases kind <;>
    simp [table, fastDegree, diffHorner, horner_degree, weighted_degree,
      List.map_map, Function.comp_def, E.degree, degree_replicate]

end Elizalde.EllipticExpr
