import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Algebraic.Integral

/-! Specialization of polynomial-weighted algebraic generating functions. -/

noncomputable section

open Polynomial

namespace DyckMarked

/-- Algebraic dependence in the exact polynomial / series representation of the OMA statement. -/
def HasRelation {R : Type*} [CommRing R] (F : PowerSeries R) : Prop :=
  ∃ P : Polynomial (Polynomial R), P ≠ 0 ∧
    P.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0

variable {K : Type*} [Field K]

private theorem eval_map_series {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (P : Polynomial (Polynomial R)) (F : PowerSeries R) :
    (P.map (Polynomial.mapRingHom g)).eval₂ Polynomial.coeToPowerSeries.ringHom
      (PowerSeries.map g F) =
    PowerSeries.map g (P.eval₂ Polynomial.coeToPowerSeries.ringHom F) := by
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
  have comm : Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom g) =
      (PowerSeries.map g).comp Polynomial.coeToPowerSeries.ringHom := by
    apply RingHom.ext
    intro t
    exact Polynomial.polynomial_map_coe
  rw [comm]

/-- Injective extension of coefficient rings preserves a nonzero formal relation. -/
theorem map_hasRelation {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Function.Injective g) {F : PowerSeries R} (hf : HasRelation F) :
    HasRelation (PowerSeries.map g F) := by
  obtain ⟨P, hp, he⟩ := hf
  refine ⟨P.map (Polynomial.mapRingHom g), ?_, ?_⟩
  · intro hz
    apply hp
    apply Polynomial.map_injective (Polynomial.mapRingHom g) (Polynomial.map_injective g hg)
    simpa using hz
  · rw [eval_map_series, he, map_zero]

private theorem sub_relation {R : Type*} [CommRing R] [IsDomain R] {U V : PowerSeries R}
    (hu : HasRelation U) (hv : HasRelation V) : HasRelation (U-V) := by
  let _ : Algebra (Polynomial R) (PowerSeries R) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
  change IsAlgebraic (Polynomial R) U at hu
  change IsAlgebraic (Polynomial R) V at hv
  exact (hu.sub hv)

private theorem primitiveRelation (a : K) (F : PowerSeries (Polynomial K))
    (P : Polynomial (Polynomial (Polynomial K))) (hp : P ≠ 0)
    (he : P.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0) :
    ∃ Q : Polynomial (Polynomial (Polynomial K)),
      Q.map (Polynomial.mapRingHom (Polynomial.evalRingHom a)) ≠ 0 ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0 := by
  classical
  revert hp he
  refine (wellFounded_dvdNotUnit (α := Polynomial (Polynomial (Polynomial K)))).induction
    (C := fun T => T ≠ 0 → T.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0 →
      ∃ Q : Polynomial (Polynomial (Polynomial K)),
        Q.map (Polynomial.mapRingHom (Polynomial.evalRingHom a)) ≠ 0 ∧
        Q.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0) P ?_
  · intro P ih hp he
    by_cases hmap : P.map (Polynomial.mapRingHom (Polynomial.evalRingHom a)) = 0
    · let p : Polynomial K := X - C a
      have hd : C (C p) ∣ P := by
        apply (C_dvd_iff_dvd_coeff _ _).mpr
        intro i
        apply (C_dvd_iff_dvd_coeff _ _).mpr
        intro j
        apply dvd_iff_isRoot.mpr
        have hz := congrArg (fun k : Polynomial (Polynomial K) => (k.coeff i).coeff j) hmap
        simpa [Polynomial.coeff_map] using hz
      obtain ⟨Q, hQ⟩ := hd
      have hq : Q ≠ 0 := by
        intro hz
        exact hp (by rw [hQ, hz, mul_zero])
      have hu : ¬IsUnit (C (C p) : Polynomial (Polynomial (Polynomial K))) := by
        intro hunit
        have := hunit.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom a)))
        simp [p] at this
      have hproper : DvdNotUnit Q P := ⟨hq, C (C p), hu, hQ.trans (mul_comm (C (C p)) Q)⟩
      apply ih Q hproper hq
      rw [hQ, eval₂_mul, eval₂_C] at he
      apply (mul_eq_zero.mp he).resolve_left
      change (Polynomial.coeToPowerSeries.ringHom (C p) : PowerSeries (Polynomial K)) ≠ 0
      intro hz
      exact Polynomial.X_sub_C_ne_zero a (Polynomial.C_eq_zero.mp (Polynomial.coe_eq_zero_iff.mp hz))
    · exact ⟨P, hmap, he⟩

/-- Even if every coefficient of the original relation vanishes at the specified
weight, a nonzero specialized relation exists after cancelling common factors. -/
theorem specialize (a : K) {F : PowerSeries (Polynomial K)} (hf : HasRelation F) :
    HasRelation (PowerSeries.map (Polynomial.evalRingHom a) F) := by
  obtain ⟨P, hp, he⟩ := hf
  obtain ⟨Q, hq, hz⟩ := primitiveRelation a F P hp he
  refine ⟨_, hq, ?_⟩
  rw [eval_map_series, hz, map_zero]

private theorem coeff_diff_dvd (a : K) (p : Polynomial K) :
    X - C a ∣ p - C (p.eval a) := by
  apply dvd_iff_isRoot.mpr
  simp [Polynomial.IsRoot]

private def dividedCoeff (a : K) (p : Polynomial K) : Polynomial K :=
  Classical.choose (coeff_diff_dvd a p)

private theorem dividedCoeff_spec (a : K) (p : Polynomial K) :
    p - C (p.eval a) = (X-C a) * dividedCoeff a p :=
  Classical.choose_spec (coeff_diff_dvd a p)

private theorem eval_dividedCoeff (a : K) (p : Polynomial K) :
    (dividedCoeff a p).eval a = p.derivative.eval a := by
  have h := congrArg (fun q : Polynomial K => q.derivative.eval a) (dividedCoeff_spec a p)
  simpa [Polynomial.derivative_mul] using h.symm

/-- Mark a polynomial-weighted series by differentiating each coefficient and
evaluating at a fixed weight. This differentiates the weight, not the size variable. -/
def markedAt (a : K) (F : PowerSeries (Polynomial K)) : PowerSeries K :=
  PowerSeries.mk fun n => ((PowerSeries.coeff n F).derivative).eval a

/-- The formal algebraic part of H3 in PR 157354, over any field. -/
theorem markedAt_hasRelation (a : K) {F : PowerSeries (Polynomial K)}
    (hf : HasRelation F) : HasRelation (markedAt a F) := by
  classical
  let E := PowerSeries.map (Polynomial.evalRingHom a) F
  let B := PowerSeries.map (Polynomial.C : K →+* Polynomial K) E
  let G := PowerSeries.mk fun n => dividedCoeff a (PowerSeries.coeff n F)
  let π : Polynomial K := X - C a
  have hB : HasRelation B := map_hasRelation Polynomial.C Polynomial.C_injective (specialize a hf)
  obtain ⟨P, hp, hP⟩ := sub_relation hf hB
  have hdiff : F - B = PowerSeries.C π * G := by
    apply PowerSeries.ext
    intro n
    simp only [B, E, G, map_sub, PowerSeries.coeff_map,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact dividedCoeff_spec a _
  have hg : HasRelation G := by
    let r : Polynomial (Polynomial K) := C π
    have hr : r ≠ 0 := Polynomial.C_ne_zero.mpr (Polynomial.X_sub_C_ne_zero a)
    refine ⟨P.comp (C r * X), ?_, ?_⟩
    · exact fun hz => hp ((Polynomial.comp_C_mul_X_eq_zero_iff
        (mem_nonZeroDivisors_iff_ne_zero.mpr hr)).mp hz)
    · rw [Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [hdiff] at hP
      simpa [r] using hP
  have hmark : PowerSeries.map (Polynomial.evalRingHom a) G = markedAt a F := by
    apply PowerSeries.ext
    intro n
    simpa [G, markedAt, PowerSeries.coeff_map] using eval_dividedCoeff a (PowerSeries.coeff n F)
  rw [← hmark]
  exact specialize a hg

/-- Combinatorial interface: a finite family of objects carrying a natural-valued
statistic has as its once-marked coefficient the sum of the statistic. -/
theorem marked_finite_family (ι : ℕ → Type*) (objects : (n : ℕ) → Finset (ι n))
    (degree : (n : ℕ) → ι n → ℕ) :
    markedAt (1 : K)
        (PowerSeries.mk fun n => ∑ i ∈ objects n, (X : Polynomial K) ^ degree n i) =
      PowerSeries.mk (fun n => ∑ i ∈ objects n, (degree n i : K)) := by
  apply PowerSeries.ext
  intro n
  simp [markedAt, Polynomial.derivative_X_pow, Polynomial.eval_finsetSum]

/-- Taking the first moment preserves algebraicity for finite polynomial-weighted
families, in particular when the objects are the Dyck paths of each semilength. -/
theorem finite_family_marked_hasRelation (ι : ℕ → Type*) (objects : (n : ℕ) → Finset (ι n))
    (degree : (n : ℕ) → ι n → ℕ)
    (h : HasRelation (PowerSeries.mk fun n => ∑ i ∈ objects n, (X : Polynomial K)^degree n i)) :
    HasRelation (PowerSeries.mk fun n => ∑ i ∈ objects n, (degree n i : K)) := by
  rw [← marked_finite_family ι objects degree]
  exact markedAt_hasRelation 1 h

end DyckMarked
