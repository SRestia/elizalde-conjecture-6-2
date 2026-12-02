import ElementaryPacking
import Mathlib.Tactic

/-! Signed arithmetic circuits are certified by one exact integer
evaluation, along with positive bounds computed at the preceding bases. -/

namespace Elizalde.ElementaryPacking
open Polynomial

inductive Expr
  | lit (a : Int)
  | c | x
  | add (l r : Expr) | sub (l r : Expr) | mul (l r : Expr) | pow (p : Expr) (n : ℕ)
  deriving Inhabited

def Expr.eval {R : Type*} [CommRing R] (c x : R) : Expr → R
  | .lit a => a
  | .c => c
  | .x => x
  | .add p q => p.eval c x + q.eval c x
  | .sub p q => p.eval c x - q.eval c x
  | .mul p q => p.eval c x * q.eval c x
  | .pow p n => p.eval c x ^ n

def times {R : Type*} [CommSemiring R] (a b : R × R) : R × R :=
  (a.1*b.1+a.2*b.2, a.1*b.2+a.2*b.1)

def pairPow {R : Type*} [CommSemiring R] (p : R × R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => times p (pairPow p n)

def Expr.parts {R : Type*} [CommSemiring R] (c x : R) : Expr → R × R
  | .lit a => (a.toNat, (-a).toNat)
  | .c => (c,0)
  | .x => (x,0)
  | .add p q => let a := p.parts c x; let b := q.parts c x; (a.1+b.1,a.2+b.2)
  | .sub p q => let a := p.parts c x; let b := q.parts c x; (a.1+b.2,a.2+b.1)
  | .mul p q => times (p.parts c x) (q.parts c x)
  | .pow p n => pairPow (p.parts c x) n

theorem map_pairPow {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (p : A×A) (n : ℕ) :
    (φ (pairPow p n).1, φ (pairPow p n).2) = pairPow (φ p.1, φ p.2) n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only [pairPow, times, map_add, map_mul,
      show φ (pairPow p n).1 = _ from h1, show φ (pairPow p n).2 = _ from h2]

theorem map_parts {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (c x : A) (e : Expr) :
    (φ (e.parts c x).1,φ (e.parts c x).2) = e.parts (φ c) (φ x) := by
  induction e with
  | lit a => simp [Expr.parts]
  | c | x => simp [Expr.parts]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    have h3 := congrArg Prod.fst hq
    have h4 := congrArg Prod.snd hq
    dsimp only at h1 h2 h3 h4
    simp only [Expr.parts, times, map_add, map_mul, h1, h2, h3, h4]
  | pow p n hp => rw [Expr.parts, map_pairPow, hp, Expr.parts]

theorem pairPow_sub {R : Type*} [CommRing R] (a : R×R) (n : ℕ) :
    (pairPow a n).1-(pairPow a n).2 = (a.1-a.2)^n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih => simp only [pairPow,times,pow_succ]; linear_combination (a.1-a.2)*ih

theorem parts_sub {R : Type*} [CommRing R] (c x : R) (e : Expr) :
    (e.parts c x).1-(e.parts c x).2=e.eval c x := by
  induction e with
  | lit a =>
    cases a <;> simp [Expr.parts, Expr.eval]
  | c | x => simp [Expr.parts, Expr.eval]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    simp only [Expr.parts, Expr.eval, times, ← hp, ← hq]; ring
  | pow p n hp => simp [Expr.parts, Expr.eval, pairPow_sub, hp]

def Expr.mass (c x : ℕ) : Expr → ℕ
  | .lit a => a.natAbs
  | .c => c
  | .x => x
  | .add p q | .sub p q => p.mass c x + q.mass c x
  | .mul p q => p.mass c x * q.mass c x
  | .pow p n => p.mass c x ^ n

theorem pairPow_add (a : ℕ×ℕ) (n : ℕ) : (pairPow a n).1+(pairPow a n).2=(a.1+a.2)^n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih => simp only [pairPow,times,pow_succ]; rw [← ih]; ring

theorem parts_size (c x : ℕ) (e : Expr) : (e.parts c x).1+(e.parts c x).2=e.mass c x := by
  induction e with
  | lit a => cases a <;> simp [Expr.parts, Expr.mass]
  | c | x => simp [Expr.parts, Expr.mass]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    simp only [Expr.parts, Expr.mass, times, ← hp, ← hq]; ring
  | pow p n hp => simp [Expr.parts, Expr.mass, pairPow_add, hp]

noncomputable def eval₂Hom {K : Type*} [CommSemiring K] (c x : K) : Poly₂ →+* K :=
  (evalRingHom x).comp (mapRingHom (eval₂RingHom (Nat.castRingHom K) c))

theorem map_vars {K : Type*} [CommSemiring K] (c x : K) (e : Expr) :
    (eval₂Hom c x (e.parts (C X : Poly₂) X).1, eval₂Hom c x (e.parts (C X : Poly₂) X).2)
      = e.parts c x := by
  simpa [eval₂Hom] using map_parts (A := Poly₂) (B := K) (eval₂Hom c x) (C X) X e

theorem expr_zero (e : Expr) (b d : ℕ) (hb : e.mass 1 1 < b) (hd : e.mass b 1 < d)
    (he : e.eval (b:ℤ) (d:ℤ) = 0) {K : Type*} [CommRing K] (c x : K) :
    e.eval c x = 0 := by
  let P := e.parts (C X : Poly₂) X
  have hmap (u v : ℕ) : (evaluated P.1 u v,evaluated P.2 u v) = e.parts u v := by
    exact map_vars u v e
  have hbnd (u v : ℕ) : evaluated P.1 u v + evaluated P.2 u v = e.mass u v := by
    rw [← parts_size, ← hmap]
  have hc := map_parts (Nat.castRingHom ℤ) b d e
  have hei := parts_sub (b:ℤ) (d:ℤ) e
  change (((e.parts b d).1 : ℤ), ((e.parts b d).2 : ℤ)) = e.parts (b:ℤ) (d:ℤ) at hc
  rw [he, ← hc, sub_eq_zero] at hei
  change ((e.parts b d).1 : ℤ) = ((e.parts b d).2 : ℤ) at hei
  have hn : (e.parts b d).1=(e.parts b d).2 := by exact_mod_cast hei
  have hpair : P.1=P.2 := by
    apply recover_two _ _ b d
    · have h := hbnd 1 1; omega
    · have h := hbnd 1 1; omega
    · have h := hbnd b 1; omega
    · have h := hbnd b 1; omega
    · rw [← hmap] at hn; exact hn
  have hk := parts_sub c x e
  rw [← map_vars c x e] at hk
  change eval₂Hom c x P.1 - eval₂Hom c x P.2 = _ at hk
  simpa [hpair] using hk.symm

end Elizalde.ElementaryPacking
