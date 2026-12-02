import CharacterInfinity
import CharacterChart
import RawBranchBridge
import RawElementary
import ContourScalar

noncomputable section
namespace Elizalde.RawReflection
open Elizalde.CharacterReflection Elizalde.RawBranchBridge Elizalde.RawCharacters
open Elizalde.PhysicalPeriod Elizalde.ContourPair Elizalde.MovingPole Elizalde.PhysicalPoles
open Elizalde.RawLocal Elizalde.FormalContour Elizalde.ContourDerivation
open PowerSeries HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K]

theorem scalar_mark (x : K) : cF x = zF * outer (C (HahnSeries.C x)) := by
  simp [cF,zF,scalar,weight]

theorem scaled_left (x : K) : outer (scaled (HahnSeries.C x) wl wr) =
    oddValue (cF x) (2*zF) wF bF := by
  have hl := congrArg outer (inv_coords (K := K)).1
  have hr := congrArg outer (inv_coords (K := K)).2
  simp only [map_mul, map_one, map_sub] at hl hr
  have hb := congrArg outer (b_branch (K := K))
  simp only [map_mul,map_sub,map_one] at hb
  rw [scalar_mark]
  change _ = oddValue _ _ _ (outer (regular physicalB))
  rw [hb]
  simpa only [wF,zF] using
    (scaled_chart outer (HahnSeries.C x) (wl : LaurentSeries K) wr (outer coordinate) hl hr)

theorem scaled_right (x : K) : outer (scaled (HahnSeries.C x) wr wl) =
    oddValue (cF x) (2*zF) (1-wF) aF := by
  have hl := congrArg outer (inv_coords (K := K)).1
  have hr := congrArg outer (inv_coords (K := K)).2
  simp only [map_mul, map_one, map_sub] at hl hr
  have hwl : wF * outer (C (wl : LaurentSeries K))=1 := hl
  have ha : wF*outer (branch (wl : LaurentSeries K))=aF := by
    simp only [branch,map_sub,map_mul,map_ofNat,map_one,aF,zF,smallL]
    linear_combination (norm := ring_nf) -(2*outer X*outer (Elizalde.FormalBranch.root wl))*hwl
  rw [scalar_mark, ← ha]
  have h := scaled_chart outer (HahnSeries.C x) wr wl (1-wF) hr
    (by rw [sub_sub_cancel]; exact hwl)
  simpa only [sub_sub_cancel,zF] using h

theorem charts_agree (x : K) : scaled (HahnSeries.C x) wl wr = oddScaled x := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change outer _ = outer _
  rw [scaled_left]
  have he := odd_chart outer x
  simpa only [htime, scalar, PowerSeries.map_X, map_mul, map_ofNat, zF, wF, bF, cF] using he.symm

private theorem difference_of_product (v a b : K) (h : (v-1)*(a-b) = -1) :
    a = b - 1/(v-1) := by
  have hn : v-1 ≠ 0 := by
    intro hv
    rw [hv,zero_mul] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  field_simp [hn]
  linear_combination h

theorem odd_reflected_integral (x : K) :
    integrateLaurent (oddValue (cF x) (2*zF) (1-wF) aF) =
    ofPowerSeries ℤ K (integrate (oddScaled x)) - 1/(ofPowerSeries ℤ K (weight x)-1) := by
  rw [← scaled_right]
  rw [show integrateLaurent (outer (scaled (HahnSeries.C x) wr wl)) =
    ofPowerSeries ℤ K (integrate (scaled (HahnSeries.C x) wr wl)) from integrateLaurent_regular _]
  have he := congrArg (ofPowerSeries ℤ K) (reflected_odd x)
  rw [charts_agree] at he
  simp only [map_mul,map_sub,map_one,map_neg] at he
  apply difference_of_product
  simpa only [weight,map_mul] using he

end Elizalde.RawReflection
