import ContourPair

noncomputable section
namespace Elizalde.ContourPair

open Elizalde.FormalContour
variable {K : Type*} [Field K]

def lefts (p : PowerSeries (Polynomial K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.C wl * PowerSeries.map leftHom p

def rights (p : PowerSeries (Polynomial K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.C wr * PowerSeries.map rightHom p

theorem coeff_lefts (p : PowerSeries (Polynomial K)) (n : ℕ) :
    PowerSeries.coeff n (lefts p) = left (PowerSeries.coeff n p) := by
  simp only [lefts, left, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]

theorem coeff_rights (p : PowerSeries (Polynomial K)) (n : ℕ) :
    PowerSeries.coeff n (rights p) = right (PowerSeries.coeff n p) := by
  simp only [rights, right, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]

theorem integrate_lefts (p : PowerSeries (Polynomial K)) :
    integrate (lefts p) = PowerSeries.map (Polynomial.evalRingHom 0) p := by
  ext n
  simp [integrate, coeff_lefts, residue_left, Polynomial.coeff_zero_eq_eval_zero]

theorem integrate_rights (p : PowerSeries (Polynomial K)) : integrate (rights p) = 0 := by
  ext n
  simp [integrate, coeff_rights, residue_right]

theorem integral_product (p q : PowerSeries (Polynomial K)) :
    integrate (lefts p * rights q) = integrate (lefts q * rights p) := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk, PowerSeries.coeff_mul, coeff_lefts,
    coeff_rights, map_sum]
  let f (a b : PowerSeries (Polynomial K)) (i j : ℕ) :=
    pairing (PowerSeries.coeff i a) (PowerSeries.coeff j b)
  change (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f p q x.1 x.2) =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f q p x.1 x.2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f p q) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f q p) n,
    ← Finset.sum_range_reflect (fun i => f p q i (n-i)) (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel]
  rw [show n-(n-i)=i by omega]
  exact pair_comm _ _

end Elizalde.ContourPair
