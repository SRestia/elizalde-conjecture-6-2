namespace OMA.R_arxiv_2002_12874_R1
open Polynomial OMA.S_arxiv_2002_12874 Elizalde.Elementary Elizalde.EllipticData
open Elizalde.OperatorCoefficients
noncomputable section

private def opRow (r : Fin 6) : Square := operator[r.val]?.getD []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified_table : ∀ (r : Fin 6), (opRow r).length=28 ∧
    ∀ d : Fin 28, ((opRow r)[d.val]?.getD []).length ≤ 19 ∧ ∀ i : Fin 19,
      (coefficientData (28*r.val+d.val))[i.val]! =
        (((opRow r)[d.val]?.getD [])[i.val]?).getD 0 := by
  decide +kernel

private theorem verified_weight (r : Fin 6) (d : Fin 28) :
    rowPoly ((opRow r)[d.val]?.getD []) = weightCoefficient r.val d.val := by
  rw [rowPoly, fromList_sum _ _ 19 ((verified_table r).2 d).1, weightCoefficient]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have h := ((verified_table r).2 d).2 ⟨i,Finset.mem_range.mp hi⟩
  change (coefficientData (28*r.val+d.val))[i]! = (((opRow r)[d.val]?.getD [])[i]?).getD 0 at h
  rw [h]
  cases e : ((opRow r)[d.val]?.getD [])[i]? <;> rfl

private theorem verified_order (r : Fin 6) :
    orderPoly (opRow r) = orderCoefficient r := by
  rw [orderPoly, fromList_sum _ _ 28 (verified_table r).1.le, orderCoefficient]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have h := verified_weight r ⟨d,Finset.mem_range.mp hd⟩
  change rowPoly ((opRow r)[d]?.getD []) = weightCoefficient r.val d at h
  cases he : (opRow r)[d]? with
  | none =>
    simp only [he] at h
    exact congrArg (Polynomial.monomial d) h
  | some a =>
    simp only [he] at h
    exact congrArg (Polynomial.monomial d) h

def verifiedHornerOperator (f : PowerSeries Weight) : PowerSeries Weight :=
  let P := plane (PowerSeries.C Polynomial.X : PowerSeries Weight) PowerSeries.X
  let D := PowerSeries.derivative Weight
  P operator_0*f + P operator_1*D f + P operator_2*D (D f) +
  P operator_3*D (D (D f)) + P operator_4*D (D (D (D f))) +
  P operator_5*D (D (D (D (D f))))

theorem h1_of_verifiedHornerOperator (h : verifiedHornerOperator dyckSeries = 0) : H1 := by
  have hz : (∑ r : Fin 6, (orderCoefficient r).toPowerSeries *
    (PowerSeries.derivative Weight)^[r.val] dyckSeries) = 0 := by
    simp_rw [← verified_order, order_cast]
    unfold verifiedHornerOperator at h
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Fin.sum_univ_zero, add_zero]
    convert h using 1
    abel_nf
    rfl
  intro n
  have he := congrArg (PowerSeries.coeff n) hz
  simpa only [map_sum, map_zero, expandOperator] using he

end
end OMA.R_arxiv_2002_12874_R1
#print axioms OMA.R_arxiv_2002_12874_R1.h1_of_verifiedHornerOperator
