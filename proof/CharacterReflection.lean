import ThreeResidues
import RawCharacters

/-! Normalize the B-odd character in the inverses p=1/w and q=1/(1-w).
Its pole at infinity is then read from the first coefficient of q²-q. -/
noncomputable section
namespace Elizalde.CharacterReflection
open PowerSeries Elizalde.ThreeResidues Elizalde.FormalBranch Elizalde.RawCharacters

variable {A B : Type*} [CommRing A] [CommRing B]

def reversedCubic (c h p : A) :=
  oddLead c + p*(-(c+1)*(c^2+c*h-c+3*h-2) +
  p*((h-1)*(2*c^2-3*c*h+c-3*h+1) + p*(-(h-1)*(c^2-c*h+h^2-h))))

theorem cubic_identity (c h w p q : A) (hp : w*p=1) (hq : (1-w)*q=1) :
    p^2*q^2*oddCubic c h w = (q^2-q)*reversedCubic c h p := by
  have hr : q^2-q=w*q^2 := by linear_combination q*hq
  have hv : p^3*oddCubic c h w=reversedCubic c h p := by
    unfold oddCubic reversedCubic
    linear_combination (p^2*((h-1)*(2*c^2-3*c*h+c-3*h+1)) +
      p*(-(c+1)*(c^2+c*h-c+3*h-2))*(w*p+1) +
      oddLead c*((w*p)^2+w*p+1))*hp
  rw [hr, ← hv]
  linear_combination -(p^2*q^2*oddCubic c h w)*hp

def revDen (c h p q : A) := (1-h*q) *
  (1-c^2*(p-1)^2-h^2*p^2) * (1-c^2*(q-1)^2-h^2*q^2)

def den (x p q : A) : PowerSeries A :=
  revDen (X*C x) (2*X) (C p) (C q)

def oddUnit (x p q : A) : PowerSeries A :=
  invOfUnit (den x p q) 1

theorem den_unit (x p q : A) : den x p q * oddUnit x p q=1 := by
  apply mul_invOfUnit
  simp [den, revDen]

def branch (q : A) : PowerSeries A := 1-2*X*C q*root q

def rest (x p q : A) : PowerSeries A :=
  reversedCubic (X*C x) (2*X) (C p) * branch q * oddUnit x p q

def scaled (x p q : A) := C (q^2-q) * rest x p q

theorem map_root (φ : A →+* B) (q : A) : PowerSeries.map φ (root q)=root (φ q) := by
  have hn : map φ (map (Nat.castRingHom A) catalanSeries) = map (Nat.castRingHom B) catalanSeries := by
    ext n
    simp
  simp only [root, map_mul, map_X, map_C]
  congr 1
  change map φ (rescale q (expand 2 (by decide) (map (Nat.castRingHom A) catalanSeries))) =
    rescale (φ q) (expand 2 (by decide) (map (Nat.castRingHom B) catalanSeries))
  rw [← rescale_map, map_expand, hn]

theorem map_den (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (den x p q)=den (φ x) (φ p) (φ q) := by
  simp only [den, revDen, map_sub, map_mul, map_pow, map_one, map_ofNat, map_X, map_C]

theorem map_unit (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (oddUnit x p q)=oddUnit (φ x) (φ p) (φ q) := by
  have he := congrArg (PowerSeries.map φ) (den_unit x p q)
  rw [map_mul, map_den, map_one] at he
  calc
    _ = PowerSeries.map φ (oddUnit x p q) * (den (φ x) (φ p) (φ q) * oddUnit (φ x) (φ p) (φ q)) := by rw [den_unit, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm _ (den _ _ _), he, one_mul]

theorem map_rest (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (rest x p q)=rest (φ x) (φ p) (φ q) := by
  simp only [rest, reversedCubic, oddLead, branch, map_add, map_sub, map_mul, map_neg, map_pow,
    map_one, map_ofNat, map_X, map_C, map_root, map_unit]

theorem map_scaled (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (scaled x p q)=scaled (φ x) (φ p) (φ q) := by
  simp only [scaled, map_mul, map_C, map_sub, map_pow, map_rest]

end Elizalde.CharacterReflection
