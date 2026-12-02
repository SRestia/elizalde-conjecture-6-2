import RawBranchBridge
import RawResolvent
import OfficialPeriod

/-! Embed the two entries of the physical contour kernel into its field
of iterated Laurent series, where they equal the original algebraic kernels. -/
noncomputable section
namespace Elizalde.RawBranchBridge
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters
open Elizalde.PhysicalPeriod Elizalde.ContourPair Elizalde.FormalBranch
open PowerSeries
variable {K : Type*} [Field K]
attribute [local instance] laurentCharZero

private def values (φ : Polynomial K →+* LaurentSeries K) (P : PowerSeries (Polynomial K)) :=
  C (φ Polynomial.X)*map φ P

private theorem side_values (φ : Polynomial K →+* LaurentSeries K) (v : LaurentSeries K) (x : K)
    (hv : v*φ Polynomial.X = 1) (hx : φ (Polynomial.C x) = HahnSeries.C x) (i : ℕ) :
    outer (values φ (retP x i)) = Elizalde.Resolvent.ret zF (cF x+1) (outer (C v))
        (outer (Elizalde.FormalBranch.root (φ Polynomial.X))) i ∧
    outer (values φ (freeP x i)) = Elizalde.Resolvent.free zF (cF x+1) (outer (C v))
        (outer (Elizalde.FormalBranch.root (φ Polynomial.X))) i := by
  let e := evalSide φ
  have hw : outer (C v)*e (C Polynomial.X) = 1 := by simp [e,evalSide,hv]
  have hmark : e (mark (Polynomial.C x)) = cF x + 1 := by
    simp only [e,evalSide,mark,cF,scalar,weight,map_mul,map_add,map_one,map_X,map_C,
      RingHom.comp_apply,hx,add_comm]
  have hroot : e (Elizalde.FormalBranch.root Polynomial.X) =
      outer (Elizalde.FormalBranch.root (φ Polynomial.X)) := by
    simp only [e,evalSide,RingHom.comp_apply,CharacterReflection.map_root]
  have rt := value_ret e (Polynomial.C x) Polynomial.X (outer (C v)) hw i
  have fr := value_constant e (Polynomial.C x) Polynomial.X (outer (C v)) hw i
  rw [hmark,hroot] at rt fr
  change _ ∧ _
  constructor
  · simpa only [e,evalSide,retP,values,map_mul,map_X,map_C,RingHom.comp_apply,zF] using rt
  · simpa only [e,evalSide,freeP,values,map_mul,map_X,map_C,RingHom.comp_apply,zF] using fr

private theorem left_values (x : K) (i : ℕ) :
    outer (lefts (retP x i)) = Elizalde.Resolvent.ret zF (cF x+1) wF smallL i ∧
    outer (lefts (freeP x i)) = Elizalde.Resolvent.free zF (cF x+1) wF smallL i := by
  have hx : (leftHom : Polynomial K →+* LaurentSeries K) Polynomial.X=wl := by simp [leftHom]
  have h := side_values leftHom (HahnSeries.single 1 1) x
    (by rw [hx]; exact (local_coords (K := K)).1) (by simp [leftHom]) i
  simpa only [values,hx,lefts,smallL,wF,coordinate] using h

private theorem right_values (x : K) (i : ℕ) :
    outer (rights (retP x i)) = Elizalde.Resolvent.ret zF (cF x+1) (1-wF) smallR i ∧
    outer (rights (freeP x i)) = Elizalde.Resolvent.free zF (cF x+1) (1-wF) smallR i := by
  have hx : (rightHom : Polynomial K →+* LaurentSeries K) Polynomial.X=wr := by simp [rightHom,wr]
  have h := side_values rightHom (1-HahnSeries.single 1 1) x
    (by rw [hx]; exact (local_coords (K := K)).2) (by simp [rightHom,HahnSeries.ofPowerSeries_C]) i
  simpa only [values,hx,rights,smallR,wF,coordinate,map_sub,map_one] using h

theorem normalized_imark (x : K) : outer (scalar (imark x)) = (cF x+1)⁻¹ := by
  have h := imark_at (outer.comp (PowerSeries.map HahnSeries.C)) x
  simpa only [RingHom.comp_apply,mark,cF,scalar,weight,map_add,map_one,add_comm] using h

theorem kernel_original [CharZero K] (x : K) :
    outer (scalar (imark x)*kernel x 1 0) = original (cF x) (2*zF) wF aF bF := by
  obtain ⟨hz,_,_,_,_,_,hs⟩ := basic_nonzero x
  rw [map_mul,normalized_imark,kernel,map_sub,map_mul,map_mul,(left_values x 1).2,
    (right_values x 0).1,(left_values x 1).1,(right_values x 0).2]
  have hh : 2*(zF : TField K)≠0 := mul_ne_zero (by norm_num) hz
  have he := RawResolvent.determinant (L := TField K) zF (cF x) wF smallL smallR aF bF hs hh rfl b_right
  conv_rhs => rw [← he]

theorem kernel_original_reflected [CharZero K] (x : K) :
    outer (-(scalar (imark x)*kernel x 0 1)) = original (cF x) (2*zF) (1-wF) bF aF := by
  obtain ⟨hz,_,_,_,_,_,hs⟩ := basic_nonzero x
  rw [map_neg,map_mul,normalized_imark,kernel,map_sub,map_mul,map_mul,(left_values x 0).2,
    (right_values x 1).1,(left_values x 0).1,(right_values x 1).2]
  have hh := RawResolvent.determinant zF (cF x) (1-wF) smallR smallL bF aF hs
    (mul_ne_zero (by norm_num) hz) b_right (by simp only [sub_sub_cancel,aF])
  rw [sub_sub_cancel] at hh
  rw [← hh]
  ring

/-- The four character values obtained from the actual physical kernel.
The two entries of the antisymmetric kernel provide both original sheets. -/
theorem kernel_components [CharZero K] (x : K) :
    let c := cF x
    let h := 2*(zF : TField K)
    let w := (wF : TField K)
    h*outer (scalar (imark x)*(kernel x 1 0-kernel x 0 1)) =
      evenValue c h w + oddValue c h w bF + oddValue c h (1-w) aF + mixedValue c h w aF bF := by
  obtain ⟨hz,hw,hv,hp,hq,hc,_⟩ := basic_nonzero x
  obtain ⟨ha,hb⟩ := ab_squares (K := K)
  have hh := original_components (cF x) (2*zF) wF aF bF ha hb (mul_ne_zero (by norm_num) hz)
    hw hv hp hq hc
  dsimp only
  rw [mul_sub,sub_eq_add_neg,map_add,kernel_original,kernel_original_reflected]
  conv_rhs => rw [← hh]

theorem official_symmetrized [CharZero K] (η : OMA.S_arxiv_2002_12874.Weight →+* K) :
    let x := η Polynomial.X
    2*Elizalde.CommonKernel.homogeneousMap η OMA.S_arxiv_2002_12874.dyckSeries =
      Elizalde.FormalContour.integrate (scalar (imark x)*(kernel x 1 0-kernel x 0 1)) := by
  dsimp only
  rw [official_period η]
  change _ = Elizalde.FormalContour.integrate (PowerSeries.map HahnSeries.C (imark _) * _)
  rw [Elizalde.FormalContour.integrate_scalar_mul,integrate_sub,physical_skew _ 0 1]
  ring

end Elizalde.RawBranchBridge
