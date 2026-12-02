import PhysicalPoles
import ElementaryOriginal
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! A rational coefficient field containing both physical pole branches, and
their weighted elementary differential equation after an injective map. -/

noncomputable section
namespace Elizalde.PhysicalPoles

open PowerSeries Elizalde.Elementary Elizalde.ElementaryQ

abbrev DirectionField := RatFunc ℚ

def direction : DirectionField := RatFunc.X - RatFunc.X⁻¹
def eigenvalue : DirectionField := RatFunc.X + RatFunc.X⁻¹

local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ

theorem direction_transcendental : Transcendental ℚ direction := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a, ha⟩
  apply (RatFunc.transcendental_X (K := ℚ))
  refine ⟨Polynomial.X^2-Polynomial.C a*Polynomial.X-1, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun p : Polynomial ℚ => p.coeff 2) he
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one] at hh
  · change RatFunc.X - RatFunc.X⁻¹ = RatFunc.C a at ha
    have hn : (RatFunc.X : DirectionField) ≠ 0 := RatFunc.X_ne_zero
    simp only [map_sub,map_mul,map_one,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    rw [RatFunc.algebraMap_eq_C, ← ha]
    field_simp
    ring

def directionMap : Polynomial ℚ →+* DirectionField := (Polynomial.aeval direction).toRingHom

theorem directionMap_injective : Function.Injective directionMap :=
  transcendental_iff_injective.mp direction_transcendental

theorem direction_nonzero : direction ≠ 0 := by
  intro hz
  apply (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℚ)≠0)
  apply directionMap_injective
  change Polynomial.aeval direction Polynomial.X = Polynomial.aeval direction 0
  simpa using hz

theorem eigenvalue_squared : eigenvalue^2=direction^2+4 := by
  have hn : (RatFunc.X : DirectionField) ≠ 0 := RatFunc.X_ne_zero
  unfold eigenvalue direction
  field_simp
  ring

theorem eigenvalue_nonzero : eigenvalue≠0 := by
  intro he
  have hh := eigenvalue_squared
  rw [he,zero_pow (by decide),eq_comm] at hh
  apply direction_transcendental
  refine ⟨Polynomial.X^2+4, ?_, ?_⟩
  · intro h
    have e := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    norm_num [Polynomial.coeff_X_pow] at e
  · simpa only [map_add,map_pow,map_ofNat,Polynomial.aeval_X] using hh

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra ℚ L]

/-- The actual contribution from one moving pole at a chosen signed root. -/
def residue (φ : PowerSeries K →+* L) (q y : K) : L :=
  KernelConic.residueFactor (φ (weight q)) (φ X) (φ (root q y)) * φ (beta q y)

theorem residue_annihilated (φ : PowerSeries K →+* L) (hinj : Function.Injective φ)
    (D : Derivation ℚ L L) (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4)
    (hDc : D (φ (weight q))=0) (hDt : D (φ X)=1) :
    operatorApply D (φ (weight q)+1) (φ X) (residue φ q y)=0 := by
  obtain ⟨hc, hv0, hB, hu, hz, hw, hv, hp⟩ := regularity q y hq hy hy2
  have neq (v : PowerSeries K) (hv : v≠0) : φ v≠0 := fun h => hv (hinj (h.trans (map_zero φ).symm))
  apply moving_residue D _ _ _ _ hDc hDt (neq _ hc)
  · simpa only [map_sub,map_one] using neq _ hv0
  · have he := congrArg φ (root_equation q y hy hy2)
    simpa only [KernelConic.pole,map_zero,map_sub,map_pow,map_mul,map_one,map_ofNat] using he
  · simpa only [map_sub,map_one,map_ofNat,map_mul,map_pow] using congrArg φ (beta_sq q y)
  · exact neq _ hB
  · simpa only [map_add,map_one,map_pow] using neq _ hu
  · exact neq _ hz
  · simpa only [map_sub,map_mul,map_ofNat] using neq _ hw
  · simpa only [map_sub,map_one,map_mul,map_ofNat] using neq _ hv
  · simpa only [map_add,map_mul,map_sub,map_one,map_pow] using neq _ hp

def elementaryPart (φ : PowerSeries K →+* L) (q y : K) : L :=
  rationalTrace (φ (weight q)+1) (φ X) + (residue φ q y+residue φ q (-y))/2

theorem physical_elementary_annihilated (φ : PowerSeries K →+* L) (hinj : Function.Injective φ)
    (D : Derivation ℚ L L) (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4)
    (hDc : D (φ (weight q))=0) (hDt : D (φ X)=1) :
    operatorApply D (φ (weight q)+1) (φ X) (elementaryPart φ q y)=0 := by
  have neq (v : PowerSeries K) (hv : v≠0) : φ v≠0 := fun h => hv (hinj (h.trans (map_zero φ).symm))
  have hc0 : constantCoeff (weight q)=0 := by simp [weight]
  have hconst (v : PowerSeries K) (h : constantCoeff v≠0) : v≠0 := fun e => h (by simp [e])
  apply elementary_annihilated D _ _ _ _ (by simp [hDc]) hDt (neq _ X_ne_zero)
  · simpa only [add_sub_cancel_right,map_sub,map_one] using neq _ (hconst (weight q-1) (by simp [hc0]))
  · have hun : φ (1+(weight q)^2) ≠ 0 := neq _ (hconst (1+(weight q)^2) (by simp [hc0]))
    rw [map_add, map_one, map_pow] at hun
    simpa only [add_sub_cancel_right] using hun
  · exact residue_annihilated φ hinj D q y hq hy hy2 hDc hDt
  · exact residue_annihilated φ hinj D q (-y) hq (neg_ne_zero.mpr hy) (by simpa using hy2) hDc hDt

end Elizalde.PhysicalPoles
