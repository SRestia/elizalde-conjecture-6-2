import TwoPunctures
import PhysicalPeriod

/-! Reflection interchanges the two finite poles. Since the coordinate at
one is 1-w, the residue there carries a minus sign. -/
noncomputable section
namespace Elizalde.ThreeResidues

open HahnSeries Elizalde.FormalContour Elizalde.ContourPair Elizalde.TwoPunctures

variable {K : Type*} [Field K]
abbrev Triple (k : Type*) [Field k] := LaurentSeries k × LaurentSeries k × LaurentSeries k

def t : LaurentSeries K := single (1 : ℤ) 1
def diag : K →+* Triple K := HahnSeries.C.prod (HahnSeries.C.prod HahnSeries.C)

def W : Triple K := (t, 1-t, wl)
def P : Triple K := (wl, wr, t)
def Q : Triple K := (wr, wl, -t*wr)

def defect (a : Triple K) : K := residue a.1 - residue a.2.1 - a.2.2.coeff 1

private theorem res_regular (f : PowerSeries K) : residue (ofPowerSeries ℤ K f) = 0 :=
  (PowerSeries.coeff_coe _ (-1)).trans (if_pos (by decide))

private theorem t_eq : (t : LaurentSeries K) = ofPowerSeries ℤ K PowerSeries.X :=
  PowerSeries.coe_X.symm

private theorem w_succ (n : ℕ) : (t : LaurentSeries K)^(n+1) = single ((n : ℤ)+1) 1 := by
  simp [t, single_pow]

private theorem res_wpow (n : ℕ) : defect ((W : Triple K)^n) = 0 := by
  change residue (t^n) - residue ((1-t)^n) - (wl^n : LaurentSeries K).coeff 1 = 0
  have h1 : residue ((t : LaurentSeries K)^n) = 0 := by
    rw [t_eq, ← map_pow, res_regular]
  have h2 : residue ((1-t : LaurentSeries K)^n) = 0 := by
    rw [t_eq, ← map_one (ofPowerSeries ℤ K), ← map_sub, ← map_pow, res_regular]
  rw [h1, h2]
  cases n with
  | zero => simp
  | succ n => rw [wl_pow, coeff_single, if_neg (by omega)]; simp

private theorem res_wrpow (n : ℕ) : residue ((wr : LaurentSeries K)^n)=0 := by
  rw [wr_pow]; apply res_regular

private theorem res_ppow (n : ℕ) : defect ((P : Triple K)^n) = 0 := by
  change residue (wl^n) - residue (wr^n) - (t^n : LaurentSeries K).coeff 1 = 0
  rw [res_wrpow]
  cases n with
  | zero => simp [residue]
  | succ n =>
    rw [wl_pow, w_succ]
    change (single (-(n : ℤ)-1) (1 : K)).coeff (-1) - 0 - (single ((n : ℤ)+1) (1 : K)).coeff 1 = 0
    rw [coeff_single, coeff_single]
    by_cases hn : n = 0
    · subst n; simp
    · rw [if_neg (by omega), if_neg (by omega)]; simp

private theorem q_inf (n : ℕ) : ((-t*wr : LaurentSeries K)^(n+1)).coeff 1 =
    if n=0 then -1 else 0 := by
  rw [show (-t*wr : LaurentSeries K) = t*(-wr) by ring, mul_pow, w_succ, coeff_single_mul, one_mul]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, sub_self, pow_one, if_true]
    change -((ofPowerSeries ℤ K yr).coeff 0) = -1
    congr 1
    rw [← Int.natCast_zero, LaurentSeries.coeff_coe_powerSeries]
    change PowerSeries.coeff 0 (PowerSeries.invOneSubPow K (0+1)).val = 1
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    simp
  | succ n =>
    change ((-(ofPowerSeries ℤ K yr))^(n+2)).coeff _ = _
    rw [← map_neg, ← map_pow]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by push_cast; omega))

private theorem res_qpow (n : ℕ) : defect ((Q : Triple K)^n) = 0 := by
  change residue (wr^n) - residue (wl^n) - ((-t*wr : LaurentSeries K)^n).coeff 1 = 0
  rw [res_wrpow]
  cases n with
  | zero => simp [residue]
  | succ n =>
    rw [q_inf, wl_pow]
    change 0 - (single (-(n : ℤ)-1) (1 : K)).coeff (-1) - _ = 0
    rw [coeff_single]
    by_cases hn : n = 0
    · subst n; simp
    · rw [if_neg (by omega), if_neg hn]; simp

/-- For each rational expression with poles supported at 0, 1 and infinity,
the total residue is zero. All three local expansions are carried together. -/
theorem defect_zero {a : Triple K} (h : Parts diag W P Q a) : defect a = 0 := by
  induction h with
  | wpow n => exact res_wpow n
  | ppow n => exact res_ppow n
  | qpow n => exact res_qpow n
  | add hu hv ih jh =>
    unfold defect at *
    change residue (_+_) - residue (_+_) - ((_+_ : LaurentSeries K).coeff 1) = 0
    rw [map_add, map_add, coeff_add]
    linear_combination ih+jh
  | @scale a f hu ih =>
    unfold defect at *
    change (single (0 : ℤ) a * _ : LaurentSeries K).coeff (-1) -
      (single (0 : ℤ) a * _ : LaurentSeries K).coeff (-1) -
      (single (0 : ℤ) a * _ : LaurentSeries K).coeff 1 = 0
    simp only [coeff_single_zero_mul]
    change f.1.coeff (-1) - f.2.1.coeff (-1) - f.2.2.coeff 1 = (0 : K) at ih
    linear_combination a*ih

theorem wp : (W : Triple K)*P=1 := by
  have hc := PhysicalPeriod.local_coords (K := K)
  apply Prod.ext
  · exact hc.1
  · apply Prod.ext
    · exact hc.2
    · exact (mul_comm _ _).trans hc.1

theorem wq : (W : Triple K)*Q=Q-1 := by
  have hc := PhysicalPeriod.local_coords (K := K)
  change t*wl=1 ∧ (1-t)*wr=1 at hc
  apply Prod.ext
  · change t*wr=wr-1
    linear_combination -hc.2
  · apply Prod.ext
    · change (1-t)*wl=wl-1
      linear_combination -hc.1
    · change wl*(-t*wr)= -t*wr-1
      linear_combination -(wr : LaurentSeries K)*hc.1 - hc.2

/-- Each element records the compatible expansions at 0, 1 and infinity. -/
def supported (k : Type*) [Field k] : Subring (Triple k) where
  carrier := {a | Parts diag W P Q a}
  zero_mem' := by simpa using (Parts.wpow (ι := diag) (w := W) (p := P) (q := (Q : Triple k)) 0).scale (0:k)
  one_mem' := by simpa using (Parts.wpow (ι := diag) (w := W) (p := P) (q := (Q : Triple k)) 0)
  add_mem' := Parts.add
  neg_mem' := fun {f} hf => by simpa using hf.scale (-1 : k)
  mul_mem' := Parts.mul wp wq

def expansion (i : Fin 3) : supported K →+* LaurentSeries K :=
  (match i with
  | 0 => RingHom.fst _ _
  | 1 => (RingHom.fst _ _).comp (RingHom.snd _ _)
  | 2 => (RingHom.snd _ _).comp (RingHom.snd _ _)).comp (supported K).subtype

def infinityCoeff (f : PowerSeries (LaurentSeries K)) : PowerSeries K :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).coeff 1

theorem reflection (f : PowerSeries (supported K)) :
    integrate (PowerSeries.map (expansion 1) f) = integrate (PowerSeries.map (expansion 0) f) -
      infinityCoeff (PowerSeries.map (expansion 2) f) := by
  ext n
  simp only [integrate, infinityCoeff, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_map]
  have h := defect_zero (PowerSeries.coeff n f).property
  change residue (PowerSeries.coeff n f).val.2.1 = residue (PowerSeries.coeff n f).val.1 -
    (PowerSeries.coeff n f).val.2.2.coeff 1
  unfold defect at h
  linear_combination -h

end Elizalde.ThreeResidues
