import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! A finite grid certifies an integer polynomial identity when each
univariate slice is exhibited with its degree bound. -/

namespace Elizalde.PolynomialGrid

open Polynomial

variable {K : Type*} [CommRing K]

def Slice (d : ℕ) (f : K → K) : Prop :=
  ∃ p : Polynomial K, p.natDegree ≤ d ∧ ∀ t, p.eval t = f t

theorem Slice.const (c : K) : Slice 0 (fun _ => c) :=
  ⟨C c, by simp, fun _ => eval_C⟩

theorem Slice.var : Slice 1 (fun t : K => t) :=
  ⟨X, natDegree_X_le, fun _ => eval_X⟩

theorem Slice.mono {d e : ℕ} {f : K → K} (hf : Slice d f) (h : d ≤ e) : Slice e f := by
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨p, hp.trans h, he⟩

theorem Slice.add {d e : ℕ} {f g : K → K} (hf : Slice d f) (hg : Slice e g) :
    Slice (max d e) (fun t => f t + g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, he'⟩ := hg
  exact ⟨p+q, natDegree_add_le_of_le hp hq, fun t => by simp [he, he']⟩

theorem Slice.sub {d e : ℕ} {f g : K → K} (hf : Slice d f) (hg : Slice e g) :
    Slice (max d e) (fun t => f t - g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, he'⟩ := hg
  exact ⟨p-q, natDegree_sub_le_of_le hp hq, fun t => by simp [he, he']⟩

theorem Slice.mul {d e : ℕ} {f g : K → K} (hf : Slice d f) (hg : Slice e g) :
    Slice (d+e) (fun t => f t * g t) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, he'⟩ := hg
  exact ⟨p*q, natDegree_mul_le_of_le hp hq, fun t => by simp [he, he']⟩

theorem Slice.pow {d : ℕ} {f : K → K} (hf : Slice d f) (n : ℕ) :
    Slice (n*d) (fun t => (f t)^n) := by
  obtain ⟨p, hp, he⟩ := hf
  exact ⟨p^n, natDegree_pow_le_of_le n hp, fun t => by simp [he]⟩

variable [IsDomain K] [CharZero K]

theorem on_line {d : ℕ} {f : K → K} (hp : Slice d f)
    (hgrid : ∀ n : ℕ, n ≤ d → f n = 0) (t : K) : f t = 0 := by
  obtain ⟨p, hd, he⟩ := hp
  have hz : p=0 := by
    by_contra hn
    let e : ℕ ↪ K := ⟨Nat.cast, Nat.cast_injective⟩
    let s := (Finset.range (d+1)).map e
    have hsub : s.val ⊆ p.roots := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (show x ∈ s from hx)
      apply (mem_roots hn).mpr
      change p.eval (i : K) = 0
      rw [he]
      apply hgrid
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsize : d+1 ≤ p.natDegree := by
      simpa [s] using (card_le_degree_of_subset_roots hsub)
    omega
  simpa [hz] using (he t).symm

theorem on_box {du ds dz : ℕ} {f : K → K → K → K}
    (hu : ∀ s z, Slice du (fun u => f u s z))
    (hs : ∀ u z, Slice ds (fun s => f u s z))
    (hz : ∀ u s, Slice dz (fun z => f u s z))
    (grid : ∀ i j k : ℕ, i ≤ du → j ≤ ds → k ≤ dz → f i j k = 0) :
    ∀ u s z, f u s z = 0 := by
  intro u s z
  apply on_line (hu s z) _ u
  intro i hi
  apply on_line (hs i z) _ s
  intro j hj
  apply on_line (hz i j) _ z
  intro k hk
  exact grid i j k hi hj hk

end Elizalde.PolynomialGrid
