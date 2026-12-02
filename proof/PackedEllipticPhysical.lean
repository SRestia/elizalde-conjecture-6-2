import PackedHermiteCandidate
import PackedHermiteRelative
import PackedHermiteMeaning
import ElementaryTrace

/-! The compact elliptic certificate in the original field coordinates. -/
namespace Elizalde.PackedHermite
open Elizalde.EllipticData Elizalde.EllipticHermite
noncomputable section

variable {K : Type} [Field K]

private def orderBlock : Nat → Block
  | 0 => operator_0 | 1 => operator_1 | 2 => operator_2
  | 3 => operator_3 | 4 => operator_4 | 5 => operator_5 | _ => []

private theorem asHorner {A : Type} (f : A → K) (z : K) (xs : List A) :
    horner scalar f z xs = Elizalde.Elementary.horner f z xs := by
  induction xs <;> simp_all [horner,Elizalde.Elementary.horner,scalar]

private theorem opValue_eq (s z : K) (p : Block) :
    opValue s z p = Elizalde.Elementary.plane s z p := by
  unfold opValue Elizalde.Elementary.plane
  rw [asHorner]
  apply congrArg (fun f => Elizalde.Elementary.horner f z p)
  funext row
  rw [asHorner]
  rfl

private theorem named_operator (D : K → K) (s z x : K) :
    (∑ i ∈ Finset.range 6, opValue s z (orderBlock i)*D^[i] x) =
      Elizalde.Elementary.operatorApply D s z x := by
  simp [Finset.sum_range_succ,opValue_eq,orderBlock,Function.iterate_succ_apply',
    Elizalde.Elementary.operatorApply]

variable [CharZero K]

private theorem relative_form (W : Derivation ℤ K K) (u s z y : K)
    (wu : W u=1) (ws : W s=0) (wz : W z=0) (hz : z≠0) (hy : y≠0)
    (hr : curveR u s z≠0) (hv : curveV u z=y^2) (hs : 1-(s-1)^2≠0) :
    ∃ G : K, evalRow u (build scalar s z operator).h /
      (32*z^6*(curveR u s z)^6*(curveV u z)^5*y) = W G := by
  let ss : constants W := ⟨s,ws⟩
  let zz : constants W := ⟨z,wz⟩
  have hs' : 1-(ss-1)^2≠0 := by
    intro h
    exact hs (by simpa [ss] using congrArg (constants W).subtype h)
  obtain ⟨b,hb⟩ := relative_primitive W u wu ss zz operator
    (operator_polynomial_primitive ss zz hs')
  change evalRow u (build scalar s z operator).h =
    2*curveR u s z*curveV u z*W b -
     (10*W (curveR u s z)*curveV u z + 9*curveR u s z*W (curveV u z))*b at hb
  let r := curveR u s z
  let v := curveV u z
  let g := b/(z^6*r^5*v^4*y)
  have hder : W g = (2*r*v*W b - (10*W r*v+9*r*W v)*b)/(2*z^6*r^6*v^5*y) :=
    primitive_derivative W b z r v y hz hr hy wz hv.symm
  have w16 : W (16:K) = 0 := W.map_natCast 16
  refine ⟨g/16,?_⟩
  rw [W.leibniz_div_const _ _ w16,hder,hb]
  simp only [smul_eq_mul]
  have vne : v≠0 := by change curveV u z≠0; rw [hv]; exact pow_ne_zero _ hy
  dsimp only [r,v] at *
  field_simp
  ring

theorem packed_pulled_back (u s z y : K) (D W : Derivation ℤ K K)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (wu : W u≠0) (ws : W s=0) (wz : W z=0)
    (hz : z≠0) (hy : y≠0) (hr : curveR u s z≠0) (hv : curveV u z=y^2)
    (hs : 1-(s-1)^2≠0) :
    ∃ G : K, W u * Elizalde.Elementary.operatorApply D s z
      ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*curveR u s z*y)) = W G := by
  let U := (W u)⁻¹ • W
  have unity : U u=1 := by change (W u)⁻¹ * W u=1; exact inv_mul_cancel₀ wu
  have us : U s=0 := by change (W u)⁻¹*W s=0; rw [ws,mul_zero]
  have uz : U z=0 := by change (W u)⁻¹*W z=0; rw [wz,mul_zero]
  obtain ⟨g,hg⟩ := relative_form U u s z y unity us uz hz hy hr hv hs
  have he := build_semantics D u s z y orderBlock du ds dz hz hr hy hv.symm
  rw [named_operator] at he
  have ho : sixBlocks orderBlock = operator := rfl
  rw [ho] at he
  refine ⟨g,?_⟩
  rw [he]
  change W u*(evalRow u (build scalar s z operator).h / _) = W g
  rw [hg]
  change W u*((W u)⁻¹*W g)=W g
  rw [← mul_assoc,mul_inv_cancel₀ wu,one_mul]

end
end Elizalde.PackedHermite
#print axioms Elizalde.PackedHermite.packed_pulled_back
