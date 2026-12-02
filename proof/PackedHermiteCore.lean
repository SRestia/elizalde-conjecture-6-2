/-! The denominator-cleared Hermite remainder. The only external input is
the six polynomials of the proposed operator, ordered by derivative order. -/
namespace Elizalde.PackedHermite

/-- Addition, multiplication and integer literals suffice for both the signed
calculation and the coefficientwise absolute majorant. -/
structure Ops (α : Type) where
  lit : Int → α
  add : α → α → α
  mul : α → α → α

abbrev Poly (α : Type) := List α

def plus (add : α → α → α) : Poly α → Poly α → Poly α
  | [], b => b
  | a, [] => a
  | a::as, b::bs => add a b :: plus add as bs

def times (zero : α) (add mul : α → α → α) : Poly α → Poly α → Poly α
  | [], _ => []
  | a::as, bs => plus add (bs.map (mul a)) (zero :: times zero add mul as bs)

def pc (o : Ops α) : Ops (Poly α) where
  lit k := [o.lit k]
  add := plus o.add
  mul := times (o.lit 0) o.add o.mul

def jc (o : Ops α) : Ops (Poly α) where
  lit k := [o.lit k]
  add := plus o.add
  mul a b := (times (o.lit 0) o.add o.mul a b).take 6

def deriv (scale : Nat → α → α) (a : Poly α) : Poly α :=
  a.tail.zipIdx.map (fun (v,i) => scale (i+1) v)

def atZero (o : Ops α) (p : Poly α) : α := p.headD (o.lit 0)

def coef (o : Ops α) (p : Poly α) (i : Nat) : α := p[i]?.getD (o.lit 0)

def horner (o : Ops α) (f : β → α) (v : α) : List β → α
  | [] => o.lit 0
  | a::as => o.add (f a) (o.mul v (horner o f v as))

abbrev Input := List (List (List Int))

structure Start (α : Type) where
  r : Poly (Poly α)
  v : Poly (Poly α)
  z : Poly (Poly α)
  p : Poly (Poly α)

def initial (o : Ops α) (s z : α) : Start α := Id.run do
  let j := jc (pc o)
  let Z : Poly (Poly α) := [[z],[o.lit 1]]
  let U : Poly (Poly α) := [[o.lit 0,o.lit 1]]
  let scale := fun k v => j.mul (j.lit k) v
  let square := fun v => j.mul v v
  let t := o.mul (o.add s (o.lit (-1))) (o.add s (o.lit (-1)))
  let a : Poly (Poly α) := [[o.add (o.lit 1) (o.mul (o.lit (-1)) t)]]
  let b : Poly (Poly α) := [[o.mul (o.lit 2) t]]
  let e := j.add (scale (-4) (square Z)) [[o.mul (o.lit (-1)) t]]
  let R := j.add (j.add (j.mul (square U) (square a))
    (j.mul U (j.add (j.add (j.mul a b) (scale (-2) (j.mul e a))) (square b))))
    (j.mul e (j.add (j.add a b) e))
  let lin := j.add (j.lit 1) (scale (-4) U)
  let V := j.mul lin (j.add (square (j.add U (scale 4 (square Z)))) (scale (-4) (square Z)))
  let P := j.mul (j.mul (j.add (j.lit 1) (scale (-2) Z)) lin)
    (j.add (j.add U (scale 2 Z)) (scale 4 (square Z)))
  return ⟨R,V,Z,P⟩

structure Rows (α : Type) where
  h : Poly α
  a : Poly α
  g : Poly α
  lead : α

abbrev Jet (α : Type) := Poly (Poly α)

def jscale (o : Ops α) (k : Int) (v : Jet α) := v.map (List.map (o.mul (o.lit k)))

def jderiv (o : Ops α) := deriv (fun n => List.map (o.mul (o.lit n)))

def advance (o : Ops α) (s z : α) (q rv rg vg : Jet α)
    (state : Poly α × Jet α) (item : List (List Int) × Nat) : Poly α × Jet α :=
  let p := pc o
  let j := jc p
  let (h,w) := state
  let (block,i) := item
  let op := horner o (horner o o.lit s) z block
  let next := p.add (p.mul h (atZero p q)) ((atZero p w).map (o.mul op))
  if i < 5 then
    let drift := j.add (jscale o (2*(i+1)) (j.add rv rg)) (jscale o (2*i+1) vg)
    (next, (j.add (j.mul q (jderiv o w)) (jscale o (-1) (j.mul drift w))).take (5-i))
  else (next,w)

def build (o : Ops α) (s z : α) (input : Input) : Rows α := Id.run do
  let p := pc o
  let j := jc p
  let base := initial o s z
  let du := deriv (fun n => o.mul (o.lit n))
  let rv := j.mul base.r base.v
  let q := jscale o 2 (j.mul base.z rv)
  let rg := j.mul base.z (j.mul (jderiv o base.r) base.v)
  let vg := j.mul base.z (j.mul base.r (jderiv o base.v))
  let h := (input.zipIdx.foldl (advance o s z q rv rg vg) ([],base.p)).1
  let r0 := atZero p base.r
  let v0 := atZero p base.v
  let rv0 := atZero p rv
  let g := p.add ((p.mul (du r0) v0).map (o.mul (o.lit (-10))))
                 ((p.mul r0 (du v0)).map (o.mul (o.lit (-9))))
  return ⟨h, rv0.map (o.mul (o.lit 2)), g, coef o rv0 5⟩

/-- One fraction-free triangular elimination removes the coefficient of
`u^(k+4)` of the residual. Bounds on the indices avoid needless zero products. -/
def clear (o : Ops α) (a g : Poly α) (lead : α) (h : Poly α) (k : Nat) : Poly α :=
  let v := o.mul (o.lit ((2*k : Nat) - (47 : Int))) lead
  let top := coef o h (k+4)
  (List.range (k+4)).map fun j =>
    let c := o.mul (coef o h j) v
    if j+1<k then c else
      let b := o.mul (o.lit k) (coef o a (j+1-k))
      let d := if j<k then b else o.add b (coef o g (j-k))
      o.add c (o.mul (o.lit (-1)) (o.mul top d))

def run (o : Ops α) (s z : α) (input : Input) : Poly α :=
  let r := build o s z input
  (List.range 24).reverse.foldl (clear o r.a r.g r.lead) r.h

/-- Apply the entire row operation, including the leading coefficient.
This version gives an image-membership proof without any degree conditions. -/
def clearFull (o : Ops α) (a g : Poly α) (lead : α) (h : Poly α) (k : Nat) : Poly α :=
  let pivot := o.mul (o.lit ((2*k : Nat) - (47 : Int))) lead
  let top := o.mul (o.lit (-1)) (coef o h (k+4))
  let mon := List.replicate k (o.lit 0) ++ g
  let derivMon := List.replicate (k-1) (o.lit 0) ++ a.map (o.mul (o.lit k))
  let col := plus o.add derivMon mon
  plus o.add (h.map (o.mul pivot)) (col.map (o.mul top))

def runFull (o : Ops α) (s z : α) (input : Input) : Poly α :=
  let r := build o s z input
  (List.range 24).reverse.foldl (clearFull o r.a r.g r.lead) r.h

def signed : Ops Int := ⟨id,(· + ·),(· * ·)⟩
def major : Ops Nat := ⟨Int.natAbs,(· + ·),(· * ·)⟩

end Elizalde.PackedHermite
