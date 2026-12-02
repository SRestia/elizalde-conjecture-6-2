import RawReflection
import PhysicalRaw
import PhysicalResidue

noncomputable section
namespace Elizalde.IntegralCharacters
open Elizalde.RawBranchBridge Elizalde.RawCharacters Elizalde.RawLocal Elizalde.RawReflection
open Elizalde.CharacterReflection Elizalde.PhysicalPeriod Elizalde.PhysicalPoles
open Elizalde.FormalBranch Elizalde.MovingPole Elizalde.FormalContour Elizalde.ContourDerivation
open Elizalde.CommonKernel OMA.S_arxiv_2002_12874 HahnSeries PowerSeries
open scoped LaurentSeries

variable {K : Type*} [Field K]
attribute [local instance] laurentCharZero

abbrev eK : PowerSeries K →+* LaurentSeries K := ofPowerSeries ℤ K

theorem lift_z : scalarField (eK (X : PowerSeries K))=zF := by
  rw [scalarField_regular, PowerSeries.map_X]
  rfl

theorem lift_c (x : K) : scalarField (eK (weight x))=cF x := by
  rw [scalarField_regular]
  rfl

theorem integral_even (x : K) :
    integrateLaurent (evenValue (cF x) (2*zF) wF) =
      eK (integrate (evenScaled x))/(1+(eK (weight x))^2) := by
  have he := even_chart outer x
  change outer (evenScaled x) = _ at he
  have hh : outer (scalar (htime : PowerSeries K)) = 2*zF := by simp [htime,scalar,zF,map_ofNat]
  rw [hh] at he
  change outer (evenScaled x) = affine (cF x) (2*zF) wF/p (cF x) (2*zF) wF +
    affine (cF x) (2*zF) (1-wF)/p (cF x) (2*zF) (1-wF) at he
  unfold evenValue
  rw [← he]
  have hc : scalarField (1+(eK (weight x))^2) = 1+(cF x)^2 := by rw [map_add,map_one,map_pow,lift_c]
  rw [← hc, div_eq_inv_mul, ← map_inv₀, integrateLaurent_scalar_mul, div_eq_inv_mul]
  rw [integrateLaurent_regular]

theorem integral_odd (x : K) :
    integrateLaurent (oddValue (cF x) (2*zF) wF bF) = eK (integrate (oddScaled x)) := by
  have he := odd_chart outer x
  have hh : outer (scalar (htime : PowerSeries K)) = 2*zF := by simp [htime,scalar,zF,map_ofNat]
  rw [hh] at he
  change outer (oddScaled x) = oddValue (cF x) (2*zF) wF bF at he
  rw [← he]
  exact integrateLaurent_regular _

variable [CharZero K]

theorem physical_decomposition (x y : K) (hx : x≠0) (hy : y≠0) (hy2 : y^2=x^2+4) :
    eK (imark x * integrate (Elizalde.PhysicalPeriod.kernel x 1 0)) =
      Elizalde.Elementary.rationalTrace (eK (weight x)+1) (eK X) +
        (physicalQ x y + physicalQ x (-y))/2 +
        integrateLaurent (mixedValue (cF x) (2*zF) wF aF bF / (4*zF)) := by
  let f := eK (imark x*integrate (Elizalde.PhysicalPeriod.kernel x 1 0))
  let S := scalar (imark x)*(Elizalde.PhysicalPeriod.kernel x 1 0-Elizalde.PhysicalPeriod.kernel x 0 1)
  have hi : integrateLaurent (outer S) = 2*f := by
    change integrateLaurent (S : LaurentSeries (LaurentSeries K)) = _
    rw [integrateLaurent_regular]
    have he : integrate S = 2*(imark x*integrate (Elizalde.PhysicalPeriod.kernel x 1 0)) := by
      change integrate (PowerSeries.map HahnSeries.C (imark x)*_) = _
      rw [integrate_scalar_mul, integrate_sub, physical_skew x 0 1]
      ring
    rw [he,PowerSeries.coe_mul]
    change (ofPowerSeries ℤ K) 2 * _ = _
    rw [map_ofNat]
  let m := mixedValue (cF x) (2*zF) wF aF bF
  have hzm : scalarField (2*eK (X : PowerSeries K)) = 2*zF := by rw [map_mul,map_ofNat,lift_z]
  have hzm' : scalarField (4*eK (X : PowerSeries K)) = 4*zF := by rw [map_mul,map_ofNat,lift_z]
  have h4 : 4*eK (X : PowerSeries K)≠0 := by
    apply mul_ne_zero (by norm_num)
    intro he
    exact X_ne_zero (HahnSeries.ofPowerSeries_injective (he.trans (map_zero eK).symm))
  have hcmp := kernel_components x
  have ht := congrArg (integrateLaurent (K := K)) hcmp
  have scaleH (v : TField K) : integrateLaurent ((2*zF)*v) = (2*eK X) * integrateLaurent v := by
    rw [← hzm,integrateLaurent_scalar_mul]
  simp only [scaleH,integrateLaurent_add] at ht
  change (2*eK X)*integrateLaurent (outer S)=_ at ht
  simp only [hi,integral_even x,integral_odd x,odd_reflected_integral x] at ht
  have hEL := elementary_character_sum x y hx hy hy2
  dsimp only at hEL
  have hmix : integrateLaurent (m/(4*zF)) = (4*eK X)⁻¹ * integrateLaurent m := by
    rw [← hzm', div_eq_inv_mul, ← map_inv₀,integrateLaurent_scalar_mul]
  change f = _ + _ + integrateLaurent (m/(4*zF))
  rw [hmix]
  apply mul_left_cancel₀ h4
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]
  change _ = _ + integrateLaurent (mixedValue (cF x) (2*zF) wF aF bF)
  linear_combination ht + hEL

end Elizalde.IntegralCharacters
