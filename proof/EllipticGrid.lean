import EllipticData

/-! Executable integer identities for the order-five elliptic certificate.
The table dimensions are ordered by u, then z, then s. `operator` has the
differential order as its first dimension. -/

namespace Elizalde.EllipticGrid
open Elizalde.EllipticData

abbrev Square := List (List Int)
abbrev Cube := List Square

def eval (x : Int) : List Int → Int
  | [] => 0
  | h::t => h + x*eval x t

/-- Horner evaluation and its formal derivative in the same variable. -/
def withDerivative (x : Int) : List Int → Int × Int
  | [] => (0,0)
  | h::t =>
    let (v,d) := withDerivative x t
    (h+x*v, v+x*d)

/-- Horner evaluation of two polynomials with paired coefficients. -/
def paired (x : Int) : List (Int × Int) → Int × Int
  | [] => (0,0)
  | h::t =>
    let (v,d) := paired x t
    (h.1+x*v, h.2+x*d)

def atS (s : Int) (cube : Cube) : Square := cube.map (List.map (eval s))

structure SData where
  ops : Square
  primitive : Square
  nums : List Square
  deriving DecidableEq

def specializeS (s : Int) : SData :=
  ⟨atS s operator, atS s witness, [num0,num1,num2,num3,num4,num5].map (atS s)⟩

structure ZData where
  ops : List Int
  primitive : List Int
  nums : List (List (Int × Int))

def specializeZ (z : Int) (data : SData) : ZData :=
  ⟨data.ops.map (eval z), data.primitive.map (eval z),
    data.nums.map (List.map (withDerivative z))⟩

structure Curve where
  r : Int
  rz : Int
  ru : Int
  v : Int
  vz : Int
  vu : Int

def curve (u s z : Int) : Curve :=
  let t := (s-1)^2
  let a := 1-t
  let b := 2*t
  let e := -t-4*z^2
  let mid := a*b-2*a*e+b^2
  let inner := (u+4*z^2)^2-4*z^2
  ⟨a^2*u^2+mid*u+e*(a+b+e), (-8*z)*(-2*a*u+a+b+2*e), 2*a^2*u+mid,
   (1-4*u)*inner, (1-4*u)*(16*z*(u+4*z^2)-8*z),
   -4*inner+(1-4*u)*2*(u+4*z^2)⟩

/-- Consecutive powers of two clear the half-integers in the z-derivatives. -/
def recurrence (c : Curve) (z : Int) (i : Nat) : List (Int × Int) → Bool
  | p::q::rest =>
    (q.1 == 2*z*c.r*c.v*p.2 -
      ((2*(i+1):Int)*c.r*c.v + (2*(i+1):Int)*z*c.rz*c.v +
       (2*i+1:Int)*z*c.r*c.vz)*p.1) && recurrence c z (i+1) (q::rest)
  | _ => true

def checkAt (u s z : Int) (data : ZData) : Bool :=
  let c := curve u s z
  let ns := data.nums.map (paired u)
  let (b,bu) := withDerivative u data.primitive
  let q := 2*z*c.r*c.v
  let h := (data.ops.zip ns).foldl (fun acc x => q*acc+x.1*x.2.1) 0
  (ns.head!.1 == (1-2*z)*(1-4*u)*(u+2*z+4*z^2)) && recurrence c z 0 ns &&
    (h == 32*c.r*c.v*bu -(160*c.ru*c.v+144*c.r*c.vu)*b)

def checkUBlock (s z : Int) (start length : Nat) (data : ZData) : Bool :=
  (List.range length).all fun j => checkAt ((start+j:Nat):Int) s z data

def checkBlock (s z : Int) (start length : Nat) : Bool :=
  checkUBlock s z start length (specializeZ z (specializeS s))

def checkZBlock (data : SData) (s : Int) (startZ numberZ numberU : Nat) : Bool :=
  (List.range numberZ).all fun j =>
    let z : Int := (startZ+j : Nat)
    checkUBlock s z 0 numberU (specializeZ z data)

def checkSlab (s : Int) (startZ numberZ numberU : Nat) : Bool :=
  checkZBlock (specializeS s) s startZ numberZ numberU

end Elizalde.EllipticGrid
