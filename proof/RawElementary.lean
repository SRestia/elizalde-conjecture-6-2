import RawCharts
import ElementaryTrace

/-! The scalar simplification of the three original elementary characters.
The rational trace and two conic values have the form consumed by the
fifth-order elementary differential certificate. -/
noncomputable section
namespace Elizalde.RawLocal
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters Elizalde.FormalContour
open Elizalde.Elementary HahnSeries
variable {K : Type*} [Field K] [CharZero K]

private local instance : CharZero (LaurentSeries K) where
  cast_injective a b h := by
    apply Nat.cast_injective (R := K)
    apply HahnSeries.C_injective (Γ := ℤ)
    simpa only [map_natCast] using h

omit [CharZero K] in
private theorem scalar_neq (a : PowerSeries K) (h : PowerSeries.constantCoeff a ≠ 0) :
    ofPowerSeries ℤ K a ≠ 0 := by
  intro ha
  have h0 := ofPowerSeries_injective (ha.trans (map_zero (ofPowerSeries ℤ K)).symm)
  exact h (by simp [h0])

private theorem trace_identity {L : Type*} [Field L] [CharZero L] (c z e : L)
    (he : (1-c^2)*e=affineSlope c (2*z)) (ha : 1-c^2≠0) (hb : 1+c^2≠0)
    (hc : c-1≠0) (hz : z≠0) :
    e/(1+c^2)-1/(c-1) = 2*(2*z)*rationalTrace (c+1) z := by
  have hh := affine_trace c (2*z)
  rw [← he] at hh
  have htrace : e*(c-1) = 2*(-c^2+c*(2*z)+c-1)+(1+c^2) := by
    apply mul_left_cancel₀ ha
    linear_combination hh
  simp only [rationalTrace,add_sub_cancel_right]
  field_simp
  linear_combination (norm := ring_nf) htrace

theorem even_trace (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    e (integrate (evenScaled q))/(1+c^2)-1/(c-1) = 2*(2*z)*rationalTrace (c+1) z := by
  let e := ofPowerSeries ℤ K
  let c := e (weight q)
  let z := e PowerSeries.X
  have hz : z ≠ 0 := by
    exact fun h => PowerSeries.X_ne_zero (ofPowerSeries_injective (h.trans (map_zero e).symm))
  have ha : 1-c^2≠0 := by
    have hn := scalar_neq (1-(weight q)^2) (by simp [weight])
    simpa only [map_sub,map_one,map_pow] using hn
  have hb : 1+c^2≠0 := by
    have hn := scalar_neq (1+(weight q)^2) (by simp [weight])
    simpa only [map_add,map_one,map_pow] using hn
  have hc : c-1≠0 := by
    have hn := scalar_neq (weight q-1) (by simp [weight])
    simpa only [map_sub,map_one] using hn
  have he := congrArg e (even_integral q y hy hy2)
  have hm : (1-c^2)*e (integrate (evenScaled q)) = affineSlope c (2*z) := by
    simpa only [lead,htime,affineSlope,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat] using he
  exact trace_identity c z _ hm ha hb hc hz

def physicalQ (q y : K) : LaurentSeries K :=
  ofPowerSeries ℤ K (beta q y)*Elizalde.KernelConic.residueFactor
    (ofPowerSeries ℤ K (weight q)) (ofPowerSeries ℤ K PowerSeries.X) (ofPowerSeries ℤ K (root q y))

theorem odd_trace (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    ofPowerSeries ℤ K (integrate (oddScaled q)) =
      (2*ofPowerSeries ℤ K PowerSeries.X)*((physicalQ q y+physicalQ q (-y))/2) := by
  let e := ofPowerSeries ℤ K
  let c := e (weight q)
  let z := e PowerSeries.X
  have hb : 1+c^2≠0 := by
    have hn := scalar_neq (1+(weight q)^2) (by simp [weight])
    simpa only [map_add,map_one,map_pow] using hn
  have h1 : 1-2*z≠0 := by
    have hn := scalar_neq (1-(htime : PowerSeries K)) (by simp [htime])
    simpa only [htime,map_sub,map_one,map_mul,map_ofNat] using hn
  have ho := congrArg e (odd_integral q)
  rw [physical_conic_integral q y hq hy hy2] at ho
  have ho' : ((1+c^2)*(1-2*z))*e (integrate (oddScaled q)) =
      conicScale c z*((physicalQ q y+physicalQ q (-y))/2) := by
    simpa only [map_mul,map_add,map_sub,map_one,map_pow,htime,map_ofNat,c,z,e,physicalQ] using ho
  apply mul_left_cancel₀ (mul_ne_zero hb h1)
  unfold conicScale at ho'
  linear_combination ho'

/-- The coefficient of infinity, once multiplied by 2h, is 1/(c-1).
The remaining scalar expression is 2h times the certified elementary part. -/
theorem elementary_character_sum (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    e (integrate (evenScaled q))/(1+c^2) + 2*e (integrate (oddScaled q))-1/(c-1) =
      2*(2*z)*(rationalTrace (c+1) z + (physicalQ q y+physicalQ q (-y))/2) := by
  dsimp only
  rw [odd_trace q y hq hy hy2]
  have ht := even_trace q y hy hy2
  dsimp only at ht
  linear_combination ht

end Elizalde.RawLocal
