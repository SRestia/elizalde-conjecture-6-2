import FormalContour
import Mathlib.Tactic

/-! Pair the two rational resolvent expansions before evaluating their residues.
The polynomial argument records the powers after the leading inverse is removed. -/

noncomputable section
namespace Elizalde.ContourPair

open Elizalde.FormalContour HahnSeries

variable {K : Type*} [Field K]

def wl : LaurentSeries K := single (-1 : ℤ) 1
def yr : PowerSeries K := (PowerSeries.invOneSubPow K 1).val
def wr : LaurentSeries K := (yr : PowerSeries K)

def leftHom : Polynomial K →+* LaurentSeries K := Polynomial.eval₂RingHom HahnSeries.C wl
def rightHom : Polynomial K →+* LaurentSeries K :=
  (ofPowerSeries ℤ K).comp (Polynomial.eval₂RingHom PowerSeries.C yr)

def left (p : Polynomial K) := wl * leftHom p
def right (p : Polynomial K) := wr * rightHom p
def pairing (p q : Polynomial K) := residue (left p * right q)

theorem wl_pow (n : ℕ) : (wl : LaurentSeries K)^(n+1) = single (-(n : ℤ)-1) 1 := by
  rw [wl, single_pow, one_pow]
  have h : (n+1) • (-1 : ℤ) = -(n : ℤ)-1 := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [h]

theorem yr_pow (n : ℕ) : (yr : PowerSeries K)^n = (PowerSeries.invOneSubPow K n).val := by
  simp [yr, PowerSeries.invOneSubPow_eq_inv_one_sub_pow]

theorem wr_pow (n : ℕ) : (wr : LaurentSeries K)^n =
    ((PowerSeries.invOneSubPow K n).val : PowerSeries K) := by
  change (ofPowerSeries ℤ K yr)^n = ofPowerSeries ℤ K _
  rw [← map_pow, yr_pow]

theorem left_monomial (n : ℕ) (a : K) : left (Polynomial.monomial n a) =
    HahnSeries.C a * (wl : LaurentSeries K)^(n+1) := by
  unfold left leftHom
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_succ]
  ring

theorem right_monomial (n : ℕ) (a : K) : right (Polynomial.monomial n a) =
    HahnSeries.C a * (wr : LaurentSeries K)^(n+1) := by
  unfold right rightHom
  rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    map_mul, map_pow, ofPowerSeries_C, pow_succ]
  change wr * (HahnSeries.C a * wr ^ n) = _
  ring

theorem pair_monomials (j k : ℕ) (a b : K) :
    pairing (Polynomial.monomial j a) (Polynomial.monomial k b) =
      (a*b) * ((j+k).choose j : K) := by
  unfold pairing
  rw [left_monomial, right_monomial]
  rw [show (HahnSeries.C a * wl ^ (j+1)) * (HahnSeries.C b * wr ^ (k+1)) =
    HahnSeries.C (a*b) * (wl^(j+1) * wr^(k+1)) by rw [map_mul]; ring]
  rw [wl_pow, wr_pow]
  change ((single (0 : ℤ) (a*b)) * _ : LaurentSeries K).coeff (-1) = _
  rw [HahnSeries.coeff_single_zero_mul]
  exact congrArg (fun x : K => a*b*x) (residue_resolvent j k)

theorem pair_add_left (p q r : Polynomial K) :
    pairing (p+q) r = pairing p r + pairing q r := by
  simp [pairing, left, mul_add, add_mul]

theorem pair_add_right (p q r : Polynomial K) :
    pairing p (q+r) = pairing p q + pairing p r := by
  simp [pairing, right, mul_add]

theorem pair_comm (p q : Polynomial K) : pairing p q = pairing q p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [pair_add_left, pair_add_right, hp, hr]
  | monomial j a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [pair_add_right, pair_add_left, hq, hr]
    | monomial k b => rw [pair_monomials, pair_monomials, mul_comm a b,
        Nat.choose_symm_add, Nat.add_comm j k]

theorem residue_right (p : Polynomial K) : residue (right p) = 0 := by
  change ((ofPowerSeries ℤ K yr) * (ofPowerSeries ℤ K _) : LaurentSeries K).coeff (-1) = 0
  rw [← map_mul]
  exact (PowerSeries.coeff_coe _ (-1)).trans (if_pos (by decide))

theorem residue_left (p : Polynomial K) : residue (left p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [left, map_add, mul_add, Polynomial.coeff_add] using congrArg₂ (·+·) hp hq
  | monomial n a =>
    rw [left_monomial, wl_pow]
    change ((single (0 : ℤ) a) * _ : LaurentSeries K).coeff (-1) = _
    rw [HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    split_ifs <;> simp_all
    omega

end Elizalde.ContourPair
