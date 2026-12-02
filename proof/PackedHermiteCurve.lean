import PackedHermiteImage
import PackedHermiteMap

namespace Elizalde.PackedHermite
open Polynomial
set_option linter.unusedSimpArgs false
noncomputable section
variable {K : Type} [Field K]

def curveR (u s z : K) : K :=
  let t := (s-1)^2
  let a := 1-t
  let b := 2*t
  let e := -4*z^2-t
  a^2*u^2+(a*b-2*a*e+b^2)*u+e*(a+b+e)

def curveV (u z : K) : K := (1-4*u)*((u+4*z^2)^2-4*z^2)

def rowR (s z : K) : K[X] := polynomial (atZero (pc scalar) (initial scalar s z).r)
def rowV (s z : K) : K[X] := polynomial (atZero (pc scalar) (initial scalar s z).v)

def evalRow (u : K) (row : Poly K) : K := (polynomial row).eval u

theorem evalRow_respects (u : K) : Respects (pc scalar) scalar (evalRow u) := by
  constructor
  · intro k; simp [evalRow,pc,scalar,polynomial]
  · intro x y; simp [evalRow,pc,scalar,polynomial_plus]
  · intro x y; simp [evalRow,pc,scalar,polynomial_times]

private theorem first_respects (o : Ops α) (hz : o.add (o.lit 0) (o.lit 0) = o.lit 0)
    (h0 : ∀ x, o.add x (o.lit 0) = x) (h0' : ∀ x, o.add (o.lit 0) x = x)
    (hm : ∀ x, o.mul x (o.lit 0) = o.lit 0)
    (hm' : ∀ x, o.mul (o.lit 0) x = o.lit 0) :
    Respects (jc o) o (atZero o) := by
  constructor
  · intro i; rfl
  · intro x y; cases x <;> cases y <;> simp [jc,plus,atZero,hz,h0,h0']
  · intro x y; cases x <;> cases y <;> simp [jc,times,plus,atZero,hm,hm',h0,h0']

/-- Evaluate both coefficient lists at their geometric value. -/
def initialValue (u : K) (j : Jet K) := evalRow u (atZero (pc scalar) j)

theorem initialValue_respects (u : K) :
    Respects (jc (pc scalar)) scalar (initialValue u) := by
  let ev := evalRow u
  have h := evalRow_respects u
  have h0 : Respects (jc (scalar : Ops K)) scalar (atZero scalar) :=
    first_respects (scalar : Ops K) (by simp [scalar]) (by simp [scalar]) (by simp [scalar])
      (by simp [scalar]) (by simp [scalar])
  have hfirst (x : Jet K) : initialValue u x = atZero scalar (x.map ev) :=
    h.zeroCoeff x
  exact ⟨fun k => (hfirst _).trans ((congrArg _ (h.jc.lit k)).trans (h0.lit k)),
    fun x y => by rw [hfirst,h.jc.add,h0.add,← hfirst,← hfirst],
    fun x y => by rw [hfirst,h.jc.mul,h0.mul,← hfirst,← hfirst]⟩

private theorem atomic (u : K) (x : K) : initialValue u [[x]] = x := by
  simp [initialValue,evalRow,atZero,polynomial]
private theorem atomicU (u : K) : initialValue u [[0,1]] = u := by
  simp [initialValue,evalRow,atZero,polynomial]
private theorem atomicZ (u z : K) : initialValue u [[z],[1]] = z := by
  simp [initialValue,evalRow,atZero,polynomial]

set_option linter.unusedSimpArgs false in
theorem eval_rowR (u s z : K) : (rowR s z).eval u = curveR u s z := by
  change initialValue u (initial scalar s z).r = _
  have h := initialValue_respects u
  simp only [initial,Id.run,pure,h.lit,h.mul,h.add,atomic,atomicU,atomicZ]
  simp only [scalar,atomic,atomicU,atomicZ,curveR,
    Int.cast_one,Int.cast_neg,Int.cast_ofNat]
  simp [initialValue,evalRow,atZero,polynomial]
  ring

set_option linter.unusedSimpArgs false in
theorem eval_rowV (u s z : K) : (rowV s z).eval u = curveV u z := by
  change initialValue u (initial scalar s z).v = _
  have h := initialValue_respects u
  simp only [initial,Id.run,pure,h.lit,h.mul,h.add,atomic,atomicU,atomicZ]
  simp only [scalar,atomic,atomicU,atomicZ,curveV,
    Int.cast_one,Int.cast_neg,Int.cast_ofNat]
  simp [initialValue,evalRow,atZero,polynomial]
  ring

theorem evalRow_scale (u c : K) (xs : List K) :
    evalRow u (xs.map (c*·)) = c*evalRow u xs := by
  simp [evalRow,polynomial_scale]

theorem evalRow_deriv (u : K) (xs : List K) :
    evalRow u (deriv (fun n v => (n:K)*v) xs) = (derivative (polynomial xs)).eval u := by
  rw [evalRow,polynomial_deriv]

theorem hermite_rows (u s z : K) (input : Input) :
    let rows := build scalar s z input
    evalRow u rows.a = 2*curveR u s z*curveV u z ∧
    evalRow u rows.g = -(10*(derivative (rowR s z)).eval u*curveV u z +
        9*curveR u s z*(derivative (rowV s z)).eval u) := by
  have hrv (a : Jet K) : evalRow u (atZero (pc scalar) a) = initialValue u a := rfl
  have hr : initialValue u (initial scalar s z).r = curveR u s z := eval_rowR u s z
  have hv : initialValue u (initial scalar s z).v = curveV u z := eval_rowV u s z
  have ev := evalRow_respects u
  have scale (k : Int) (x : List K) :
      evalRow u (x.map (scalar.mul (scalar.lit k))) = (k:K)*evalRow u x := evalRow_scale u _ _
  have diff (x : List K) : evalRow u (deriv (fun n => scalar.mul (scalar.lit n)) x) =
      (derivative (polynomial x)).eval u := by simpa [scalar] using evalRow_deriv u x
  simp only [build,Id.run,pure,ev.add,ev.mul,scale,diff,hrv,(initialValue_respects u).mul,
    hr,hv]
  simp only [rowR,rowV,scalar,Int.cast_ofNat,Int.cast_neg]
  constructor <;> ring

end
end Elizalde.PackedHermite
