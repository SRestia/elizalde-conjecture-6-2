import PackedHermiteCurve
import Mathlib.RingTheory.Derivation.Basic

namespace Elizalde.PackedHermite
open Polynomial
noncomputable section
variable {K L : Type} [Field K] [Field L]

def constants (W : Derivation ℤ K K) : Subfield K where
  carrier := {x | W x = 0}
  zero_mem' := W.map_zero
  one_mem' := W.map_one_eq_zero
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_add,ha,hb,add_zero]
  neg_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [map_neg,ha,neg_zero]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [W.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [W.leibniz_inv,ha,smul_zero]

theorem const_deriv (W : Derivation ℤ K K) (c : constants W) : W (c:K)=0 := c.property

theorem deriv_eval_constants (W : Derivation ℤ K K) (u : K)
    (p : Polynomial (constants W)) :
    W (p.eval₂ (constants W).subtype u) = W u * (derivative p).eval₂ (constants W).subtype u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add,map_add,hp,hq,mul_add]
  | monomial n a =>
    simp only [eval₂_monomial,derivative_monomial,W.leibniz,W.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast]
    rw [show W ((constants W).subtype a)=0 from a.property]
    ring

theorem ring_respects (φ : K →+* L) : Respects scalar scalar φ :=
  ⟨fun n => map_intCast φ n,φ.map_add,φ.map_mul⟩

theorem polynomial_map (φ : K →+* L) (x : List K) :
    polynomial (x.map φ) = (polynomial x).map φ := by
  induction x <;> simp_all [polynomial]

theorem fold_eval_map (φ : K →+* L) (u : L) (x : List K) :
    (polynomial x).eval₂ φ u = evalRow u (x.map φ) := by
  simp [evalRow,polynomial_map,Polynomial.eval_map]

theorem curve_map (φ : K →+* L) (s z : K) :
    (rowR s z).map φ = rowR (φ s) (φ z) ∧ (rowV s z).map φ = rowV (φ s) (φ z) := by
  have ht := ring_respects φ
  obtain ⟨hr,hv,_,_⟩ := ht.initial s z
  simp only [rowR,rowV,← polynomial_map,ht.pc.zeroCoeff,hr,hv,true_and]

theorem curve_relative (W : Derivation ℤ K K) (u : K) (wu : W u=1) (s z : constants W) :
    W (curveR u (s:K) (z:K)) = (derivative (rowR (s:K) (z:K))).eval u ∧
    W (curveV u (z:K)) = (derivative (rowV (s:K) (z:K))).eval u := by
  let φ := (constants W).subtype
  obtain ⟨hr,hv⟩ := curve_map φ s z
  have h (p : Polynomial (constants W)) :
      W ((p.map φ).eval u) = (derivative (p.map φ)).eval u := by
    rw [Polynomial.derivative_map,Polynomial.eval_map,Polynomial.eval_map,
      deriv_eval_constants,wu,one_mul]
  exact ⟨by simpa only [hr,eval_rowR,φ,Subfield.subtype_apply] using h (rowR s z),
    by simpa only [hv,eval_rowV,φ,Subfield.subtype_apply] using h (rowV s z)⟩

theorem eval_hom_rows (φ : K →+* L) (s z : K) (u : L) (input : Input) :
    let a := build scalar s z input
    let b := build scalar (φ s) (φ z) input
    (polynomial a.h).eval₂ φ u = evalRow u b.h ∧
    (polynomial a.a).eval₂ φ u = evalRow u b.a ∧
    (polynomial a.g).eval₂ φ u = evalRow u b.g := by
  obtain ⟨hh,ha,hg,_⟩ := (ring_respects φ).build s z input
  exact ⟨(fold_eval_map φ u _).trans (congrArg (evalRow u) hh),
    (fold_eval_map φ u _).trans (congrArg (evalRow u) ha),
    (fold_eval_map φ u _).trans (congrArg (evalRow u) hg)⟩

theorem relative_image (W : Derivation ℤ K K) (u : K) (wu : W u=1)
    (s z : constants W) (input : Input)
    (cert : ∃ b : Polynomial (constants W), polynomial (build scalar s z input).a * derivative b +
      polynomial (build scalar s z input).g * b = polynomial (build scalar s z input).h) :
    let rows := build scalar (s:K) (z:K) input
    ∃ b : K, evalRow u rows.a * W b + evalRow u rows.g*b = evalRow u rows.h := by
  obtain ⟨p,hp⟩ := cert
  let φ := (constants W).subtype
  obtain ⟨hh,ha,hg⟩ := eval_hom_rows φ s z u input
  refine ⟨p.eval₂ φ u,?_⟩
  have he := congrArg (Polynomial.eval₂RingHom φ u) hp
  simp only [map_add,map_mul,Polynomial.coe_eval₂RingHom,hh,ha,hg] at he
  rw [deriv_eval_constants,wu,one_mul]
  exact he

theorem relative_primitive (W : Derivation ℤ K K) (u : K) (wu : W u=1)
    (s z : constants W) (input : Input)
    (cert : ∃ b : Polynomial (constants W), polynomial (build scalar s z input).a * derivative b +
      polynomial (build scalar s z input).g * b = polynomial (build scalar s z input).h) :
    ∃ b : K, evalRow u (build scalar (s:K) (z:K) input).h =
      2*curveR u (s:K) (z:K)*curveV u (z:K)*W b -
        (10*W (curveR u (s:K) (z:K))*curveV u (z:K) +
         9*curveR u (s:K) (z:K)*W (curveV u (z:K)))*b := by
  obtain ⟨b,hb⟩ := relative_image W u wu s z input cert
  obtain ⟨ha,hg⟩ := hermite_rows u (s:K) (z:K) input
  obtain ⟨hr,hv⟩ := curve_relative W u wu s z
  rw [ha,hg,← hr,← hv] at hb
  exact ⟨b,by linear_combination -hb⟩

end
end Elizalde.PackedHermite
