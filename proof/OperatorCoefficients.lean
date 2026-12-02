import ElementaryTrace
import OMAStatements.S_arxiv_2002_12874

namespace Elizalde.OperatorCoefficients
open Polynomial OMA.S_arxiv_2002_12874 Elizalde.Elementary

noncomputable section
variable {A R : Type*} [CommRing R]

def fromList (f : A → R) := horner (fun a => Polynomial.C (f a)) (Polynomial.X : Polynomial R)

theorem fromList_coeff (f : A → R) (ls : List A) (n : Nat) :
    (fromList f ls).coeff n = ((ls[n]?).map f).getD 0 := by
  induction ls generalizing n with
  | nil => simp [fromList, horner]
  | cons a t ih =>
    change (C (f a) + X*fromList f t).coeff n = _
    cases n with
    | zero => simp
    | succ n => simp [ih]

theorem fromList_sum (f : A → R) (ls : List A) (m : Nat) (hm : ls.length ≤ m) :
    fromList f ls = ∑ i ∈ Finset.range m, Polynomial.monomial i (((ls[i]?).map f).getD 0) := by
  ext k
  rw [fromList_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases h : k < m
  · simp [h]
  · simp [h, List.getElem?_eq_none (by omega : ls.length ≤ k)]

def rowPoly (r : List Int) : Weight := fromList (fun v : Int => (v:ℚ)) r
def orderPoly (r : Square) : Polynomial Weight := fromList rowPoly r

private theorem map_horner {R S : Type*} [CommRing R] [CommRing S] (m : R →+* S)
    (f : A → R) (v : R) (ls : List A) :
    m (horner f v ls) = horner (fun a => m (f a)) (m v) ls := by
  induction ls with
  | nil => simp [horner]
  | cons a t ih => simp [horner, ih]

private theorem row_cast (row : List Int) :
    PowerSeries.C (rowPoly row) =
      intPoly (PowerSeries.C (Polynomial.X : Weight)) row := by
  rw [rowPoly, fromList, intPoly, map_horner]
  apply congrArg (fun f => horner f _ row)
  funext a
  simp

theorem order_cast (op : Square) :
    ((orderPoly op : Polynomial Weight) : PowerSeries Weight) =
      plane (PowerSeries.C (Polynomial.X : Weight)) PowerSeries.X op := by
  change Polynomial.coeToPowerSeries.ringHom (fromList rowPoly op) = _
  rw [fromList, map_horner, plane]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
  apply congrArg (fun f => horner f _ op)
  funext a
  exact row_cast a

end
end Elizalde.OperatorCoefficients
