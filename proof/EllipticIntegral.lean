import EllipticPullback
import ContourCoordinates
import RawBranchBridge

/-! The mixed part of the original contour on the physical Laurent-series
branches satisfies the published differential equation. -/

noncomputable section
namespace Elizalde.EllipticIntegral

open Elizalde.PhysicalPoles Elizalde.PhysicalEuler Elizalde.ContourDerivation
open Elizalde.RawBranchBridge Elizalde.RawCharacters Elizalde.Elementary HahnSeries

private theorem mixed_exact_Q {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]
    (c z w a b : L) (D W : Derivation ℚ L L)
    (dc : D c=0) (dz : D z=1) (dw : D w=0) (wc : W c=0) (wz : W z=0) (ww : W w=1)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0) :
    ∃ G, operatorApply D (c+1) z (mixedValue c (2*z) w a b/(4*z))=W G :=
  mixed_exact c z w a b (D.restrictScalars ℤ) (W.restrictScalars ℤ)
    dc dz dw wc wz ww ha hb hz hd hA hB hw hv hp hq

variable {K : Type*} [Field K] [Algebra ℚ K]

omit [Algebra ℚ K] in
private theorem cF_eq (q : K) : cF q=contourC q := by
  change ofPowerSeries ℤ (LaurentSeries K) (PowerSeries.map HahnSeries.C (PowerSeries.X*PowerSeries.C q)) =
    ofPowerSeries ℤ (LaurentSeries K) (PowerSeries.X*PowerSeries.C (HahnSeries.C q))
  rw [map_mul,PowerSeries.map_X,PowerSeries.map_C]

omit [Algebra ℚ K] in
private theorem wF_eq : (wF : TField K)=contourW := by
  exact ofPowerSeries_C _

local instance : Algebra ℚ (LaurentSeries K) := HahnSeries.powerSeriesAlgebra ℤ K
local instance : Algebra ℚ (TField K) := HahnSeries.powerSeriesAlgebra ℤ (LaurentSeries K)

set_option maxRecDepth 4000
set_option maxHeartbeats 600000

theorem mixed_period_of_direction (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    operatorApply (fixedMark E) (embedding (weight q)+1) (embedding PowerSeries.X)
      (integrateLaurent (mixedValue (cF q) (2*zF) wF aF bF / (4*zF)))=0 := by
  obtain ⟨dc,dz,dw,wc,wz,ww⟩ := partials E q h
  have dt : (zF : TField K)=contourT := rfl
  rw [←cF_eq] at dc wc
  rw [←dt] at dz wz
  rw [←wF_eq] at dw ww
  obtain ⟨hz,hd,hA,hB,hw,hv,hp,hq⟩ := mixed_nondegenerate q
  obtain ⟨ha,hb⟩ := ab_squares (K:=K)
  let _ : CharZero (TField K) := charZero_of_injective_ringHom (algebraMap ℚ (TField K)).injective
  obtain ⟨G,he⟩ := mixed_exact_Q (cF q) zF wF aF bF (fixedMark (laurentCoeffs E)) (innerLaurent K)
    dc dz dw wc wz ww ha hb hz hd hA hB hw hv hp hq
  apply operator_of_inner_exact E _ _ _ G
  rw [map_add,map_one,scalarField_weight,scalarField_time,←cF_eq,←dt]
  exact he

local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ

theorem physical_mixed_ode :
    operatorApply (fixedMark directionEuler) (embedding (weight direction)+1) (embedding PowerSeries.X)
      (integrateLaurent (mixedValue (cF direction) (2*zF) wF aF bF / (4*zF)))=0 :=
  mixed_period_of_direction directionEuler direction directionEuler_q

private theorem operator_add {L : Type*} [Field L] [Algebra ℚ L] (D : Derivation ℚ L L) (s z f g : L) :
    operatorApply D s z (f+g)=operatorApply D s z f+operatorApply D s z g := by
  simp only [operatorApply,map_add,mul_add]
  abel

/-- The geometric period identity is the only input to descent to the
unsubstituted generating series. -/
theorem equation_of_period (f : PowerSeries OMA.S_arxiv_2002_12874.Weight)
    (hf : χ f = elementaryPart embedding direction eigenvalue +
      integrateLaurent (mixedValue (cF direction) (2*zF) wF aF bF / (4*zF))) :
    originalOperator f=0 := by
  apply descend
  rw [hf,operator_add,physical_ode,physical_mixed_ode,add_zero]

end Elizalde.EllipticIntegral
