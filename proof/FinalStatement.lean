import OperatorCoefficients
import PhysicalODE
import Nonalgebraic

/-! A direct conclusion for the unchanged original problem, independent of
whether the proposed reduction has been merged. -/
noncomputable section
namespace Elizalde.FinalStatement

open OMA.S_arxiv_2002_12874 Polynomial Elizalde.OperatorCoefficients
open Elizalde.Elementary Elizalde.EllipticData Elizalde.PhysicalEuler

def rows (n : Fin 6) : Square := operator[n.val]?.getD []
def coefficient (n : Fin 6) := orderPoly (rows n)

private theorem row_length : ∀ n : Fin 6, (rows n).length ≤ 28 := by decide +kernel

private theorem degree_bound (i : Fin 6) : (coefficient i).natDegree ≤ 27 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coefficient,orderPoly,fromList_coeff,List.getElem?_eq_none (by have := row_length i; omega)]
  rfl

private theorem nonzero_top : coefficient 5 ≠ 0 := by
  have h : ((coefficient 5).coeff 27).coeff 18 = (3221225472 : ℚ) := by
    rw [coefficient,orderPoly,fromList_coeff]
    change (rowPoly operator_5_27).coeff 18 = _
    rw [rowPoly,fromList_coeff]
    rfl
  intro hz
  rw [hz,coeff_zero,coeff_zero] at h
  norm_num at h

theorem solution_of_operator (h : originalOperator dyckSeries=0) :
    type_of% @OMA.S_arxiv_2002_12874.main := by
  refine ⟨⟨coefficient,nonzero_top,degree_bound,?_⟩,Elizalde.Marked.nonalgebraic⟩
  simp only [coefficient,order_cast,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Fin.sum_univ_zero,add_zero]
  unfold originalOperator at h
  have h' := h
  simp only [add_assoc] at h'
  convert h' using 1
  rfl

end Elizalde.FinalStatement
