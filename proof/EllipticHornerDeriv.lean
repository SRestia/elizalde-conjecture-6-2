import EllipticLift
import Mathlib.RingTheory.Derivation.Basic

/-! Ordinary derivations on the integer coefficient tables of the elliptic certificate. -/

namespace Elizalde.EllipticHornerDeriv
open Elizalde.EllipticExpr Elizalde.EllipticGrid

variable {K : Type*} [CommRing K]

def h (x : K) : List K → K
  | [] => 0
  | a::t => a+x*h x t

def hd (x : K) : List K → K
  | [] => 0
  | _::t => h x t+x*hd x t

private theorem ihorner (p : E) (xs : List E) (u s z : K) :
    (horner p xs).interpret u s z = h (p.interpret u s z) (xs.map (E.interpret u s z)) := by
  induction xs with
  | nil => simp [horner, E.interpret, h]
  | cons a t ih =>
    cases t with
    | nil => simp [horner, h]
    | cons b t =>
      change a.interpret u s z + p.interpret u s z * (horner p (b::t)).interpret u s z =
        a.interpret u s z+p.interpret u s z*h (p.interpret u s z) ((b::t).map (E.interpret u s z))
      rw [ih]

private theorem weight_h (p : E) (xs : List E) (u s z : K) (n : Nat) :
    h (p.interpret u s z) ((weighted n xs).map (E.interpret u s z)) =
      (n:K)*h (p.interpret u s z) (xs.map (E.interpret u s z))+
      p.interpret u s z * hd (p.interpret u s z) (xs.map (E.interpret u s z)) := by
  induction xs generalizing n with
  | nil => simp [weighted,h,hd]
  | cons a t ih =>
    simp only [weighted, List.map_cons, h, hd, E.interpret, ih, Int.cast_natCast,
      Nat.cast_add, Nat.cast_one]
    ring

private theorem idiff (p : E) (xs : List E) (u s z : K) :
    (diffHorner p xs).interpret u s z =
      hd (p.interpret u s z) (xs.map (E.interpret u s z)) := by
  cases xs with
  | nil => simp [diffHorner, horner, E.interpret, weighted, hd]
  | cons a t => simp [diffHorner, ihorner, weight_h, hd]

def vals (cube : Cube) (s z : K) : List K :=
  cube.map (fun square => h z (square.map (fun row => h s (row.map Int.cast))))

def zVals (cube : Cube) (s z : K) : List K :=
  cube.map (fun square => hd z (square.map (fun row => h s (row.map Int.cast))))

theorem table_i (cube : Cube) (u s z : K) :
    (table .plain cube).interpret u s z = h u (vals cube s z) := by
  simp [table, ihorner, E.interpret, vals, List.map_map, Function.comp_def]

theorem table_u (cube : Cube) (u s z : K) :
    (table .du cube).interpret u s z = hd u (vals cube s z) := by
  simp [table, ihorner, idiff, E.interpret, vals, List.map_map, Function.comp_def]

theorem table_z (cube : Cube) (u s z : K) :
    (table .dz cube).interpret u s z = h u (zVals cube s z) := by
  simp [table, ihorner, idiff, E.interpret, zVals, List.map_map, Function.comp_def]

theorem derive_h (D : Derivation ℤ K K) (x : K) (vs : List K) :
    D (h x vs) = D x*hd x vs + h x (vs.map D) := by
  induction vs with
  | nil => simp [h,hd]
  | cons a t ih =>
    simp only [h,hd,List.map_cons,map_add,D.leibniz,smul_eq_mul,ih]
    ring

private theorem h_zeros (x : K) (n : Nat) : h x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, h, ih]

private theorem derive_row (D : Derivation ℤ K K) (s : K) (hs : D s=0) (row : List Int) :
    D (h s (row.map Int.cast)) = 0 := by
  simp [derive_h, hs, List.map_map, Function.comp_def, D.map_intCast, h_zeros]

theorem derives_u (D : Derivation ℤ K K) (cube : Cube) (u s z : K)
    (hu : D u=1) (hs : D s=0) (hz : D z=0) :
    D ((table .plain cube).interpret u s z) = (table .du cube).interpret u s z := by
  rw [table_i, table_u, derive_h]
  simp [hu, hz, vals, derive_h, derive_row D s hs, List.map_map, Function.comp_def, h_zeros]

theorem derives_z (D : Derivation ℤ K K) (cube : Cube) (u s z : K)
    (hu : D u=0) (hs : D s=0) (hz : D z=1) :
    D ((table .plain cube).interpret u s z) = (table .dz cube).interpret u s z := by
  rw [table_i, table_z, derive_h]
  simp [hu, hz, vals, zVals, derive_h, derive_row D s hs, List.map_map, Function.comp_def, h_zeros]

end Elizalde.EllipticHornerDeriv
