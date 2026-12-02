import RawCharts
import OfficialPeriod
import CharacterReflection

/-! The coordinates shared by the physical resolvent, its reflected kernel,
the elementary partial fractions and the elliptic differential. -/
noncomputable section
namespace Elizalde.RawBranchBridge
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters
open Elizalde.PhysicalPeriod Elizalde.ContourPair Elizalde.FormalBranch
open HahnSeries PowerSeries
variable {K : Type*} [Field K]

abbrev TField (K : Type*) [Field K] := LaurentSeries (LaurentSeries K)
def wF : TField K := outer coordinate
def zF : TField K := outer X
def cF (x : K) : TField K := outer (scalar (weight x))
def smallL : TField K := outer (Elizalde.FormalBranch.root (wl : LaurentSeries K))
def smallR : TField K := outer (Elizalde.FormalBranch.root (wr : LaurentSeries K))
def aF : TField K := wF-2*zF*smallL
def bF : TField K := outer (regular physicalB)

theorem inv_coords : (coordinate : PowerSeries (LaurentSeries K))*PowerSeries.C wl = 1 ∧
    (1-coordinate : PowerSeries (LaurentSeries K))*PowerSeries.C wr=1 := by
  obtain ⟨ha,hb⟩ := local_coords (K := K)
  constructor
  · simp only [coordinate,← map_mul,ha,map_one]
  · rw [coordinate,← map_one PowerSeries.C,← map_sub,← map_mul,hb,map_one]

theorem b_right : (bF : TField K) = 1-wF-2*zF*smallR := by
  have hm : regular (physicalB : LocalRing K) =
      1-coordinate-2*X*Elizalde.FormalBranch.root (wr : LaurentSeries K) := by
    change (PowerSeries.map (ofPowerSeries ℤ K)) (1-localW-2*X*Elizalde.FormalBranch.root yr) = _
    simp only [map_sub,map_mul,map_ofNat,map_one,map_X,CharacterReflection.map_root]
    change 1-regular localW-2*X*Elizalde.FormalBranch.root (wr : LaurentSeries K) = _
    rw [regular_w]
  simp only [bF,hm,map_sub,map_mul,map_one,map_ofNat,zF,wF,smallR]

theorem b_branch : regular (physicalB : LocalRing K) =
    (1-coordinate)*CharacterReflection.branch (wr : LaurentSeries K) := by
  apply (ofPowerSeries_injective (Γ := ℤ))
  change bF = outer ((1-coordinate)*CharacterReflection.branch (wr : LaurentSeries K))
  rw [b_right]
  have hc := congrArg outer (inv_coords (K := K)).2
  simp only [map_mul,map_sub,map_one] at hc
  simp only [CharacterReflection.branch,map_mul,map_sub,map_one,map_ofNat,wF,zF,smallR]
  linear_combination (norm := ring_nf) (2*outer X*outer (Elizalde.FormalBranch.root wr))*hc

theorem ab_squares :
    (aF : TField K)^2=wF^2-(2*zF)^2 ∧ (bF : TField K)^2=(1-wF)^2-(2*zF)^2 := by
  have hw := congrArg outer (inv_coords (K := K)).1
  rw [map_mul,map_one] at hw
  have hw' : (wF : TField K)*outer (PowerSeries.C (wl : LaurentSeries K)) = 1 := hw
  have he := root_at (K := TField K) (A := LaurentSeries K) outer (wl : LaurentSeries K) (wF : TField K) hw'
  constructor
  · change (wF-2*zF*smallL)^2=wF^2-(2*zF)^2
    change zF*smallL^2-wF*smallL+zF=0 at he
    linear_combination (norm := ring_nf) 4*zF*he
  · have hb := congrArg (fun u : LocalRing K => outer (regular u)) (physicalB_sq (K := K))
    change outer ((PowerSeries.map (ofPowerSeries ℤ K)) _) = outer ((PowerSeries.map (ofPowerSeries ℤ K)) _) at hb
    simp only [map_pow,map_sub,map_one,map_mul,map_ofNat,map_X] at hb
    change bF^2 = (1-outer (regular localW))^2-4*zF^2 at hb
    rw [regular_w] at hb
    change (bF : TField K)^2=(1-outer coordinate)^2-(2*zF)^2
    linear_combination hb

private theorem cc_ne {f : PowerSeries (LaurentSeries K)} (h : constantCoeff f≠0) : outer f≠0 := by
  intro hh
  have hf := ofPowerSeries_injective (hh.trans (map_zero outer).symm)
  exact h (by simp [hf])

private theorem cc_scalar (a : PowerSeries K) :
    constantCoeff (scalar a) = HahnSeries.C (constantCoeff a) := by
  rw [← coeff_zero_eq_constantCoeff_apply, scalar, coeff_map,coeff_zero_eq_constantCoeff_apply]

theorem basic_nonzero (q : K) : (zF : TField K)≠0 ∧ (wF : TField K)-2*zF≠0 ∧ 1-(wF : TField K)-2*zF≠0 ∧
    p (cF q) (2*zF) wF≠0 ∧ p (cF q) (2*zF) (1-wF)≠0 ∧
    1+(cF q)^2≠0 ∧ cF q+1≠0 := by
  let L := (HahnSeries.single (1 : ℤ) (1 : K))
  obtain ⟨hu,hv⟩ := local_coords (K := K)
  have hl : L ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have hr : 1-L ≠ 0 := left_ne_zero_of_mul_eq_one hv
  have ht : (zF : TField K)≠0 := fun h =>
    PowerSeries.X_ne_zero (ofPowerSeries_injective (h.trans (map_zero outer).symm))
  have hx : constantCoeff (scalar (weight q))=0 := by simp [cc_scalar,weight]
  have he : constantCoeff (coordinate : PowerSeries (LaurentSeries K))=L := constantCoeff_C _
  have hm (f : PowerSeries (LaurentSeries K)) (hf : constantCoeff f≠0) : outer f≠0 := cc_ne hf
  refine ⟨ht,?_,?_,?_,?_,?_,?_⟩
  · have hh := hm (coordinate-2*X) (by simp [he,hl])
    simpa only [map_sub,map_mul,map_ofNat,wF,zF] using hh
  · have hh := hm (1-coordinate-2*X) (by simp [he,hr])
    simpa only [map_sub,map_mul,map_ofNat,map_one,wF,zF] using hh
  · have hh := hm (p (scalar (weight q)) (2*X) coordinate) (by simp [p,hx,he,hl])
    simpa only [p,map_sub,map_mul,map_pow,map_one,map_ofNat,wF,zF,cF] using hh
  · have hh := hm (p (scalar (weight q)) (2*X) (1-coordinate)) (by simp [p,hx,he,hr])
    simpa only [p,map_sub,map_mul,map_pow,map_one,map_ofNat,wF,zF,cF] using hh
  · have hh := hm (1+(scalar (weight q))^2) (by simp [hx])
    simpa only [map_add,map_pow,map_one,cF] using hh
  · have hh := hm (scalar (weight q)+1) (by simp [hx])
    simpa only [map_add,map_one,cF] using hh

theorem mixed_nondegenerate (q : K) :
    (zF : TField K)≠0 ∧ 1-2*(wF : TField K)≠0 ∧ (aF : TField K)≠0 ∧ (bF : TField K)≠0 ∧
    (wF : TField K)-2*zF≠0 ∧ 1-(wF : TField K)-2*zF≠0 ∧
    p (cF q) (2*zF) wF≠0 ∧ p (cF q) (2*zF) (1-wF)≠0 := by
  obtain ⟨ht,hw,hv,hp,hq,_,_⟩ := basic_nonzero q
  refine ⟨ht,?_,?_,?_,hw,hv,hp,hq⟩
  · have he : (1-2*(single (1:ℤ) (1:K)) : LaurentSeries K) ≠ 0 := by
      intro h
      have hh := congrArg (fun u : LaurentSeries K => u.coeff 0) h
      simp [two_mul] at hh
    have h := cc_ne (f := 1-2*(coordinate : PowerSeries (LaurentSeries K)))
      (by simpa only [coordinate,map_sub,map_mul,map_one,map_ofNat,constantCoeff_C] using he)
    simpa only [map_sub,map_mul,map_one,map_ofNat,wF] using h
  · have h := cc_ne (f := coordinate-2*X*Elizalde.FormalBranch.root (wl : LaurentSeries K))
      (by simp [coordinate])
    simpa only [map_sub,map_mul,map_ofNat,aF,zF,wF,smallL] using h
  · have h := cc_ne (f := 1-coordinate-2*X*Elizalde.FormalBranch.root (wr : LaurentSeries K))
      (by simpa only [map_sub,map_mul,map_ofNat,constantCoeff_X,mul_zero,zero_mul,sub_zero,
        map_one,coordinate,constantCoeff_C] using left_ne_zero_of_mul_eq_one (local_coords (K := K)).2)
    simpa only [b_right,map_sub,map_mul,map_ofNat,map_one,wF,zF,smallR] using h

end Elizalde.RawBranchBridge
