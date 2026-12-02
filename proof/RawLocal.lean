import MovingPole
import RawCharacters

/-! The rational and one-radical characters of the original kernel in the
left physical chart, after clearing their scalar factors. -/
noncomputable section
namespace Elizalde.RawLocal
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters Elizalde.FormalContour
open HahnSeries

variable {K : Type*} [Field K]

def htime : PowerSeries K := 2*PowerSeries.X
def leftQ (q : K) : LocalRing K := p (liftScalar (weight q)) (liftScalar htime) localW
def rightQ (q : K) : LocalRing K := p (liftScalar (weight q)) (liftScalar htime) (1-localW)
def rightEnd : LocalRing K := 1-localW-liftScalar htime

private theorem lift_cc (a : PowerSeries K) :
    PowerSeries.constantCoeff (liftScalar a) = PowerSeries.C (PowerSeries.constantCoeff a) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftScalar, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem rightQ_unit (q : K) : IsUnit (rightQ q) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [rightQ,p,localW,lift_cc,weight,htime]

theorem rightEnd_unit : IsUnit (rightEnd : LocalRing K) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [rightEnd,localW,lift_cc,htime]

theorem regular_leftQ (q : K) : regular (leftQ q) = conicQuadratic q := by
  change (PowerSeries.map (ofPowerSeries ℤ K)) (leftQ q) = _
  unfold leftQ p
  simp only [map_sub, map_pow, map_mul, map_one]
  change (regular localW)^2 - (regular (liftScalar htime))^2 -
    (regular (liftScalar (weight q)))^2*(1-regular localW)^2 = _
  rw [regular_w,regular_lift,regular_lift]
  change _ = coordinate^2-(scalar (weight q))^2*(1-coordinate)^2-4*(scalar PowerSeries.X)^2
  have hh : scalar (htime : PowerSeries K) = 2*scalar (PowerSeries.X : PowerSeries K) := by
    simp only [htime, scalar, map_mul, map_ofNat]
  rw [hh]
  ring

def aff (q : K) (w : LocalRing K) := affine (liftScalar (weight q)) (liftScalar htime) w

/-- The power series corresponding to 2h(1+c²)R₀, using the two affine fractions. -/
def evenScaled (q : K) : PowerSeries (LaurentSeries K) :=
  regular (aff q localW)*(conicQuadratic q)⁻¹ +
    regular (aff q (1-localW)*(rightQ_unit q).unit.inv)

private theorem map_aff {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (affine c h w) = affine (f c) (f h) (f w) := by
  simp only [affine,affineSlope,map_add,map_sub,map_neg,map_pow,map_mul,map_one,map_ofNat]

private theorem atPole_aff (q : K) (r : PowerSeries K) (hr : PowerSeries.constantCoeff r=0) :
    atPole (aff q localW) r = affine (weight q) htime r := by
  apply atPole_of_quotient _ _ _ hr
  let f := Ideal.Quotient.mk (poleIdeal r)
  change f (affine _ _ localW) = f (liftScalar (affine _ _ r))
  simp only [map_aff, show f localW = f (liftScalar r) from quotient_coordinate r]

private theorem integrate_add (f g : PowerSeries (LaurentSeries K)) :
    integrate (f+g) = integrate f + integrate g := by
  ext n
  simp [integrate]

/-- The total residue of the two left affine poles is the slope divided
by the quadratic leading coefficient. The reflected fraction is regular. -/
theorem even_integral [CharZero K] (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    lead q*integrate (evenScaled q) = affineSlope (weight q) htime := by
  let r := root q y
  let s := root q (-y)
  let H := aff q localW
  have hh := integrate_two H r s (root_cc _ _) (root_cc _ _)
  rw [atPole_aff q r (root_cc _ _), atPole_aff q s (root_cc _ _)] at hh
  have h := integrate_scalar_mul (lead q) (regular H*(conicQuadratic q)⁻¹)
  change integrate (scalar (lead q)*(regular H*(conicQuadratic q)⁻¹)) = _ at h
  rw [mul_left_comm,quadratic_inverse q y hy hy2,← mul_assoc] at h
  unfold evenScaled
  rw [integrate_add,integrate_regular,add_zero]
  change lead q*integrate (regular H*(conicQuadratic q)⁻¹) = _
  rw [← h]
  have hn : r-s≠0 := sub_ne_zero.mpr (branch_distinct q y hy)
  apply mul_left_cancel₀ hn
  rw [hh]
  unfold affine
  ring

/-- The explicit regular numerator of 2h times the character X=B R_B.
Multiplication by 1/p(w) supplies both left poles. -/
def oddRegular (q : K) : LocalRing K :=
  physicalB*oddCubic (liftScalar (weight q)) (liftScalar htime) localW *
    (rightEnd_unit (K := K)).unit.inv * (rightQ_unit q).unit.inv

def oddScaled (q : K) : PowerSeries (LaurentSeries K) :=
  regular (oddRegular q)*(conicQuadratic q)⁻¹

def corrRegular (q : K) : LocalRing K :=
  (1-localW+liftScalar htime)*correction (liftScalar (weight q)) (liftScalar htime) localW *
    (physicalB_unit (K := K)).unit.inv*(rightQ_unit q).unit.inv

private theorem unit_mul_inv {A : Type*} [CommMonoid A] {x : A} (u : IsUnit x) :
    x*u.unit.inv=1 := by simpa only [IsUnit.unit_spec] using u.unit.val_inv

private theorem correction_algebra {A : Type*} [CommRing A]
    (b h v p q d n s k ib ie iq : A) (eb : b*ib=1) (ee : (v-h)*ie=1) (eqn : q*iq=1)
    (hb : b^2 = (v-h)*(v+h)) (hx : (v+h)*s*d-n*q=(v+h)*k*p) :
    s*(b*d*ie*iq)-n*ib = p*((v+h)*k*ib*iq) := by
  have he : b*ie = (v+h)*ib := by
    linear_combination (norm := ring_nf) -b*ie*eb + ib*ie*hb + (v+h)*ib*ee
  linear_combination (norm := ring_nf) s*d*iq*he + ib*iq*hx + n*ib*eqn

theorem correction_local (q : K) :
    liftScalar ((1+(weight q)^2)*(1-htime))*oddRegular q - conicRegular (weight q) =
      leftQ q*corrRegular q := by
  let c := liftScalar (weight q)
  let h : LocalRing K := liftScalar htime
  let v : LocalRing K := 1-localW
  have hb : (physicalB : LocalRing K)^2=(v-h)*(v+h) := by
    rw [physicalB_sq]
    have hh : h = 2*PowerSeries.X := by simp only [h,htime,map_mul,map_ofNat,lift_X]
    rw [hh]
    dsimp only [v]
    ring
  have hg := odd_regular_correction c h localW
  let n := conic c h localW
  have hn : n=conicNumerator c PowerSeries.X localW := by
    change conic _ (liftScalar htime) _ = _
    simp only [conic,conicNumerator,htime,map_mul,map_ofNat,lift_X]
    ring
  rw [map_mul,map_sub,map_one,map_add,map_one,map_pow]
  change ((1+c^2)*(1-h))*(_)-conicNumerator c PowerSeries.X localW*physicalB_unit.unit.inv = _
  rw [← hn]
  apply correction_algebra physicalB h v (leftQ q) (rightQ q) _ n ((1+c^2)*(1-h))
    (correction c h localW)
  · exact unit_mul_inv physicalB_unit
  · exact unit_mul_inv rightEnd_unit
  · exact unit_mul_inv (rightQ_unit q)
  · exact hb
  · simpa only [v,n,c,h,rightQ,leftQ,mul_assoc] using hg

theorem quadratic_unit (q : K) : conicQuadratic q*(conicQuadratic q)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  have hs (a : PowerSeries K) :
      PowerSeries.constantCoeff (scalar a) = HahnSeries.C (PowerSeries.constantCoeff a) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scalar, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [conicQuadratic,map_sub,map_pow,map_mul,map_one,map_ofNat,hs,weight,
    PowerSeries.constantCoeff_X,zero_mul,map_zero,zero_pow (by decide : 2≠0),
    mul_zero,sub_zero,coordinate,PowerSeries.constantCoeff_C]
  exact pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)

private theorem regular_mul (a b : LocalRing K) : regular (a*b) = regular a*regular b := map_mul _ _ _

/-- In the actual left contour the correction vanishes coefficientwise.
This gives the original B-odd character directly in terms of the conic integral. -/
theorem odd_integral (q : K) :
    ((1+(weight q)^2)*(1-htime))*integrate (oddScaled q) =
      integrate (regular (conicRegular (weight q))*(conicQuadratic q)⁻¹) := by
  let a : PowerSeries K := (1+(weight q)^2)*(1-htime)
  have hc := congrArg (fun x : LocalRing K => regular x) (correction_local q)
  change regular (_*_-_) = regular (_*_) at hc
  rw [show ∀ x y : LocalRing K, regular (x-y)=regular x-regular y from fun _ _ => map_sub _ _ _,
    regular_mul, regular_lift, regular_mul, regular_leftQ] at hc
  have hu := quadratic_unit q
  have hp : scalar a * oddScaled q = regular (conicRegular (weight q))*(conicQuadratic q)⁻¹ +
      regular (corrRegular q) := by
    change scalar a*(regular (oddRegular q)*(conicQuadratic q)⁻¹) = _
    change scalar a*regular (oddRegular q)-regular (conicRegular (weight q)) = _ at hc
    linear_combination (norm := ring_nf) (conicQuadratic q)⁻¹*hc + regular (corrRegular q)*hu
  change a*integrate (oddScaled q) = _
  rw [← integrate_scalar_mul]
  change integrate (scalar a*oddScaled q) = _
  rw [hp,integrate_add,integrate_regular,add_zero]

end Elizalde.RawLocal
