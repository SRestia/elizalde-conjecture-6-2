import CharacterReflection

noncomputable section
namespace Elizalde.CharacterReflection

open PowerSeries Elizalde.ThreeResidues Elizalde.ContourPair Elizalde.FormalContour Elizalde.RawCharacters

variable {K : Type*} [Field K]

def pt : supported K := ⟨P, by
  change TwoPunctures.Parts diag W P Q P
  simpa using TwoPunctures.Parts.ppow (ι := diag) (w := W) (p := P) (q := (Q : Triple K)) 1⟩
def qt : supported K := ⟨Q, by
  change TwoPunctures.Parts diag W P Q Q
  simpa using TwoPunctures.Parts.qpow (ι := diag) (w := W) (p := P) (q := (Q : Triple K)) 1⟩
def xt (x : K) : supported K := ⟨diag x, by
  change TwoPunctures.Parts diag W P Q (diag x)
  simpa using (TwoPunctures.Parts.wpow (ι := diag) (w := W) (p := P) (q := (Q : Triple K)) 0).scale x⟩

def qinf : PowerSeries K := -PowerSeries.X*yr

private theorem cc_yr : constantCoeff (yr : PowerSeries K)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (invOneSubPow K (0+1)).val = 1
  rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]; simp

private theorem first_factor : coeff 1 ((qinf : PowerSeries K)^2-qinf)=1 := by
  have hz : constantCoeff (qinf : PowerSeries K)=0 := by simp [qinf]
  have ho : coeff 1 (qinf : PowerSeries K) = -1 := by
    simp [qinf, cc_yr]
  rw [map_sub, pow_two, coeff_one_mul, hz, ho]; ring

private theorem chart_at_infinity (x : K) :
    map (expansion 2) (scaled (xt x) pt qt) =
    map (HahnSeries.ofPowerSeries ℤ K) (scaled (C x) PowerSeries.X qinf) := by
  rw [map_scaled, map_scaled]
  congr 1
  · change HahnSeries.C x = HahnSeries.ofPowerSeries ℤ K (C x)
    rw [HahnSeries.ofPowerSeries_C]
  · exact PowerSeries.coe_X.symm
  · change -t*wr = HahnSeries.ofPowerSeries ℤ K _
    simp [qinf, t, wr]

theorem infinity_scaled (x : K) :
    infinityCoeff (map (expansion 2) (scaled (xt x) pt qt)) = rest x 0 0 := by
  rw [chart_at_infinity]
  have ev := map_rest (constantCoeff : PowerSeries K →+* K) (C x) PowerSeries.X qinf
  rw [constantCoeff_C, constantCoeff_X, show constantCoeff (qinf : PowerSeries K)=0 by simp [qinf]] at ev
  rw [← ev]
  ext n
  simp only [infinityCoeff, coeff_mk, coeff_map]
  change (HahnSeries.ofPowerSeries ℤ K (coeff n (scaled (C x) PowerSeries.X qinf))).coeff (1 : ℤ) = _
  rw [← Int.natCast_one, LaurentSeries.coeff_coe_powerSeries]
  simp only [scaled, coeff_C_mul, coeff_one_mul, first_factor]
  simp [qinf]

theorem infinity_value (x : K) :
    (PowerSeries.X*C x-1)*infinityCoeff (map (expansion 2) (scaled (xt x) pt qt)) = 1 := by
  rw [infinity_scaled, rest]
  have he := den_unit x 0 0
  have hd : den x 0 0 = (1-(PowerSeries.X*C x)^2)^2 := by simp [den,revDen,pow_two]
  rw [hd] at he
  simp only [reversedCubic, map_zero, zero_mul, add_zero, branch, mul_zero, sub_zero, mul_one]
  rw [← mul_assoc, mul_comm (_-1) (oddLead _), infinity_leading, he]

theorem reflected_odd (x : K) : (PowerSeries.X*C x-1) *
    (integrate (scaled (HahnSeries.C x) wr wl) - integrate (scaled (HahnSeries.C x) wl wr)) = -1 := by
  have h := reflection (scaled (xt x) pt qt)
  rw [map_scaled, map_scaled] at h
  change integrate (scaled (HahnSeries.C x) wr wl) = integrate (scaled (HahnSeries.C x) wl wr) - _ at h
  rw [h, sub_sub_cancel_left, mul_neg, infinity_value]

end Elizalde.CharacterReflection
