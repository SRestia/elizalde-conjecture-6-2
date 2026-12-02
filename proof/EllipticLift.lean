import EllipticExpr

/-! Transport checked integer grid values to any characteristic-zero domain,
including rational function fields and polynomial rings in independent variables. -/

namespace Elizalde.EllipticExpr
open Elizalde.PolynomialGrid

variable {K : Type*} [CommRing K]

def E.interpret (u s z : K) : E → K
  | .const n => (n : K)
  | .var .u => u
  | .var .s => s
  | .var .z => z
  | .add a b => a.interpret u s z + b.interpret u s z
  | .sub a b => a.interpret u s z - b.interpret u s z
  | .mul a b => a.interpret u s z * b.interpret u s z
  | .pow a n => a.interpret u s z ^ n

def axisLine (i : Axis) (u s z t : K) (e : E) : K :=
  match i with
  | .u => e.interpret t s z
  | .s => e.interpret u t z
  | .z => e.interpret u s t

theorem E.interpret_slice (e : E) (i : Axis) (u s z : K) :
    Slice (e.degree i) (fun t => axisLine i u s z t e) := by
  induction e with
  | const c => cases i <;> exact Slice.const (c : K)
  | var j =>
    cases i <;> cases j <;>
      first | exact Slice.var | exact Slice.const u | exact Slice.const s | exact Slice.const z
  | add a b ha hb => cases i <;> exact ha.add hb
  | sub a b ha hb => cases i <;> exact ha.sub hb
  | mul a b ha hb => cases i <;> exact ha.mul hb
  | pow a n ha => cases i <;> exact ha.pow n

theorem E.interpret_cast (e : E) (u s z : Int) :
    e.interpret (u : K) (s : K) (z : K) = (e.value u s z : K) := by
  induction e with
  | const c => rfl
  | var i => cases i <;> rfl
  | add a b ha hb => simp [E.interpret, E.value, ha, hb]
  | sub a b ha hb => simp [E.interpret, E.value, ha, hb]
  | mul a b ha hb => simp [E.interpret, E.value, ha, hb]
  | pow a n ha => simp [E.interpret, E.value, ha]

theorem E.zero_of_box [IsDomain K] [CharZero K] {e : E} {du ds dz : Nat}
    (hu : e.degree .u ≤ du) (hs : e.degree .s ≤ ds) (hz : e.degree .z ≤ dz)
    (grid : ∀ i j k : Nat, i ≤ du → j ≤ ds → k ≤ dz → e.value i j k = 0) :
    ∀ u s z : K, e.interpret u s z = 0 := by
  apply on_box (du:=du) (ds:=ds) (dz:=dz) (f:=fun u s z => e.interpret u s z)
  · intro s z; exact (e.interpret_slice .u 0 s z).mono hu
  · intro u z; exact (e.interpret_slice .s u 0 z).mono hs
  · intro u s; exact (e.interpret_slice .z u s 0).mono hz
  · intro i j k hi hj hk
    simpa only [Int.cast_natCast, grid i j k hi hj hk, Int.cast_zero] using
      (e.interpret_cast (K:=K) (i:Int) (j:Int) (k:Int))

end Elizalde.EllipticExpr
