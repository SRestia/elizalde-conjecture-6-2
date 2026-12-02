import RawLocal

/-! Evaluate the two physical local representatives in any characteristic-zero
Laurent field, using ordinary field division as in the original kernel. -/
noncomputable section
namespace Elizalde.RawLocal
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters Elizalde.FormalContour
open HahnSeries

variable {K F : Type*} [Field K] [Field F]

def regularHom : LocalRing K →+* PowerSeries (LaurentSeries K) :=
  PowerSeries.map (ofPowerSeries ℤ K)

private theorem map_p {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (p c h w) = p (f c) (f h) (f w) := by
  simp only [p,map_sub,map_mul,map_pow,map_one]

private theorem map_aff' {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (affine c h w) = affine (f c) (f h) (f w) := by
  simp only [affine,affineSlope,map_mul,map_add,map_sub,map_neg,map_pow,map_one,map_ofNat]

private theorem map_cubic {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (oddCubic c h w) = oddCubic (f c) (f h) (f w) := by
  simp only [oddCubic,oddLead,map_mul,map_add,map_sub,map_neg,map_pow,map_one,map_ofNat]

private theorem unit_inv_map {A : Type*} [CommRing A] (g : A →+* F) {x : A} (hu : IsUnit x) :
    g hu.unit.inv = (g x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  have hh : x*hu.unit.inv = 1 := by simpa only [IsUnit.unit_spec] using hu.unit.val_inv
  rw [hh,map_one]

private theorem pole_inv_map (φ : PowerSeries (LaurentSeries K) →+* F) (q : K) :
    φ (conicQuadratic q)⁻¹ = (φ (regular (leftQ q)))⁻¹ := by
  rw [regular_leftQ]
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul,quadratic_unit,map_one]

theorem odd_chart (φ : PowerSeries (LaurentSeries K) →+* F) (q : K) :
    φ (oddScaled q) = oddValue (φ (scalar (weight q))) (φ (scalar htime))
      (φ coordinate) (φ (regular physicalB)) := by
  let f := φ.comp regularHom
  have hs (a : PowerSeries K) : f (liftScalar a) = φ (scalar a) := congrArg φ (regular_lift a)
  have hw : f localW=φ coordinate := congrArg φ regular_w
  unfold oddScaled
  rw [map_mul,pole_inv_map]
  change f (oddRegular q)*(f (leftQ q))⁻¹ = _
  simp only [oddRegular,leftQ,rightQ,rightEnd,map_mul,map_p,map_cubic,map_sub,map_one,
    unit_inv_map,hs,hw,oddValue]
  change _ = f physicalB*_/_
  rw [div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  ring

theorem even_chart (φ : PowerSeries (LaurentSeries K) →+* F) (q : K) :
    let c := φ (scalar (weight q))
    let h := φ (scalar htime)
    let w := φ coordinate
    φ (evenScaled q) = affine c h w/p c h w + affine c h (1-w)/p c h (1-w) := by
  let f := φ.comp regularHom
  have hs (a : PowerSeries K) : f (liftScalar a) = φ (scalar a) := congrArg φ (regular_lift a)
  have hw : f localW=φ coordinate := congrArg φ regular_w
  unfold evenScaled
  rw [map_add,map_mul,pole_inv_map]
  change f (aff q localW)*(f (leftQ q))⁻¹ + f (aff q (1-localW)*(rightQ_unit q).unit.inv) = _
  simp only [aff,leftQ,rightQ,map_mul,map_p,map_aff',map_sub,map_one,unit_inv_map,hs,hw,div_eq_mul_inv]

end Elizalde.RawLocal
