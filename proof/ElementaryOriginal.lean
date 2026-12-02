import ElementaryPole

/-! Descent from the conic parameter to the original moving-pole variables.
The derivation in the conclusion differentiates z and holds c constant. -/

namespace Elizalde.ElementaryQ
open Elizalde.Elementary Elizalde.ElementaryRadical

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

def inverseCoordinate (cc z w : K) := (w-2*z)/(cc*(1-w))

omit [Algebra ℚ K] in
theorem recover_coordinates (cc z w : K) (hc : cc≠0) (hv : 1-w≠0)
    (hroot : KernelConic.pole cc z w = 0)
    (hd : dfun cc (inverseCoordinate cc z w) ≠ 0) :
    movingW cc (inverseCoordinate cc z w)=w ∧ movingZ cc (inverseCoordinate cc z w)=z := by
  let xx := inverseCoordinate cc z w
  have ha : cc*(1-w)*xx = w-2*z := by dsimp [xx,inverseCoordinate]; field_simp
  have hb : (w+2*z)*xx=cc*(1-w) := by
    apply mul_left_cancel₀ (mul_ne_zero hc hv)
    unfold KernelConic.pole at hroot
    linear_combination (w+2*z)*ha + hroot
  have hw : cc*(1-w)*(xx^2+1)=2*w*xx := by linear_combination xx*ha-hb
  have hz : cc*(1-w)*(1-xx^2)=4*z*xx := by linear_combination -xx*ha-hb
  have he : (1-w)*dfun cc xx=2*xx := by dsimp [dfun]; linear_combination hw
  constructor
  · apply (div_eq_iff hd).2
    change cc*(xx^2+1)=w*dfun cc xx
    apply mul_left_cancel₀ hv
    linear_combination hw-w*he
  · apply (div_eq_iff (mul_ne_zero (by norm_num : (2:K)≠0) hd)).2
    change cc*(1-xx^2)=z*(2*dfun cc xx)
    apply mul_left_cancel₀ hv
    linear_combination hz-2*z*he

private theorem jacobian_along (D : Derivation ℚ K K) (cc xx : K) (hc : D cc=0)
    (hd : dfun cc xx≠0) :
    D (movingZ cc xx) = (-cc*kfun cc xx/(dfun cc xx)^2)*D xx := by
  have htwo : D 2=0 := D.map_natCast 2
  simp [movingZ, tfun, dfun, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hc, htwo]
  unfold kfun
  change 2*xx+cc*(xx^2+1) ≠ 0 at hd
  field_simp
  ring

theorem original_moving_residue (D : Derivation ℚ K K) (cc z w radical : K)
    (hDc : D cc=0) (hDz : D z=1) (hc : cc≠0) (hv0 : 1-w ≠ 0)
    (hroot : KernelConic.pole cc z w=0) (hr : radical^2=(1-w)^2-4*z^2)
    (hd : dfun cc (inverseCoordinate cc z w)≠0)
    (hk : kfun cc (inverseCoordinate cc z w)≠0)
    (hh : hfun cc (inverseCoordinate cc z w)≠0)
    (hg : gfun cc (inverseCoordinate cc z w)≠0)
    (hu : 1+cc^2≠0) (hz : z≠0) (hw : w-2*z≠0) (hv : 1-w-2*z≠0)
    (hp : w+cc^2*(1-w)≠0) :
    operatorApply D (cc+1) z (KernelConic.residueFactor cc z w * radical)=0 := by
  let xx := inverseCoordinate cc z w
  change dfun cc xx ≠ 0 at hd
  change kfun cc xx ≠ 0 at hk
  change hfun cc xx ≠ 0 at hh
  change gfun cc xx ≠ 0 at hg
  let fac := -cc*kfun cc xx/(dfun cc xx)^2
  let rr := radical*dfun cc xx
  let Dp : Derivation ℚ K K := fac • D
  obtain ⟨hW,hZ⟩ := recover_coordinates cc z w hc hv0 hroot hd
  change movingW cc xx=w at hW
  change movingZ cc xx=z at hZ
  have hx : Dp xx=1 := by
    have hj := jacobian_along D cc xx hDc hd
    rw [hZ, hDz] at hj
    exact hj.symm
  have hDp : Dp cc=0 := by simp [Dp,Derivation.smul_apply,hDc]
  have hrr : rr^2=gfun cc xx := by
    dsimp only [rr]
    rw [mul_pow, hr, ← hW, ← hZ]
    unfold movingW movingZ
    field_simp [hd]
    dsimp only [dfun,tfun,gfun]
    ring
  have hdistr : zDerivative Dp cc xx = D := by
    funext a
    change (-(dfun cc xx)^2/(cc*kfun cc xx))*(fac*D a) = D a
    dsimp only [fac]
    field_simp [hc,hk,hd]
  have he := movingQ_annihilated Dp cc xx rr hDp hx hc hd hk hh hg hrr hu
    (by simpa [hZ] using hz) (by simpa [hW,hZ] using hw) (by simpa [hW,hZ] using hv)
    (by simpa [hW] using hp)
  simpa only [hdistr, movingQ, hZ, hW, rr, mul_div_cancel_right₀ _ hd] using he

/-- A version whose nonvanishing hypotheses only involve the original
variables and the square root, with no parametrization factors to check. -/
theorem moving_residue (D : Derivation ℚ K K) (cc z w radical : K)
    (hDc : D cc=0) (hDz : D z=1) (hc : cc≠0) (hv0 : 1-w ≠ 0)
    (hroot : KernelConic.pole cc z w=0) (hr : radical^2=(1-w)^2-4*z^2) (hrn : radical≠0)
    (hu : 1+cc^2≠0) (hz : z≠0) (hw : w-2*z≠0) (hv : 1-w-2*z≠0)
    (hp : w+cc^2*(1-w)≠0) :
    operatorApply D (cc+1) z (KernelConic.residueFactor cc z w * radical)=0 := by
  let xx := inverseCoordinate cc z w
  have hx : xx≠0 := div_ne_zero hw (mul_ne_zero hc hv0)
  have ha : cc*(1-w)*xx=w-2*z := by dsimp [xx,inverseCoordinate]; field_simp
  have hb : (w+2*z)*xx=cc*(1-w) := by
    apply mul_left_cancel₀ (mul_ne_zero hc hv0)
    dsimp only [KernelConic.pole] at hroot
    linear_combination (w+2*z)*ha + hroot
  have he : (1-w)*dfun cc xx = 2*xx := by
    unfold dfun
    linear_combination xx*ha-hb
  have hd : dfun cc xx≠0 := by
    intro h
    rw [h,mul_zero] at he
    exact (mul_ne_zero (by norm_num : (2:K)≠0) hx) he.symm
  obtain ⟨hW,hZ⟩ := recover_coordinates cc z w hc hv0 hroot hd
  change movingW cc xx = w at hW
  change movingZ cc xx = z at hZ
  have hW' : cc*(xx^2+1)=w*dfun cc xx := (div_eq_iff hd).mp hW
  have hZ' : cc*(1-xx^2)=z*(2*dfun cc xx) :=
    (div_eq_iff (mul_ne_zero (by norm_num : (2:K)≠0) hd)).mp hZ
  have hk : kfun cc xx≠0 := by
    have hkk : cc*kfun cc xx=(w+cc^2*(1-w))*dfun cc xx := by
      dsimp [kfun]
      linear_combination hW'-cc^2*he
    intro hk0
    simp only [hk0,mul_zero] at hkk
    exact mul_ne_zero hp hd hkk.symm
  have ht : 1-xx^2≠0 := by
    intro h
    rw [h,mul_zero] at hZ'
    exact (mul_ne_zero hz (mul_ne_zero (by norm_num : (2:K)≠0) hd)) hZ'.symm
  have hv' : 2*xx - tfun cc xx ≠ 0 := by
    have e : 2*xx-tfun cc xx = (1-w-2*z)*dfun cc xx := by
      dsimp [tfun]; linear_combination -he-hZ'
    exact e ▸ mul_ne_zero hv hd
  have hh : hfun cc xx≠0 := mul_ne_zero (mul_ne_zero ht hv') hk
  have hg' : gfun cc xx = (radical*dfun cc xx)^2 := by
    rw [mul_pow, hr, ← hW, ← hZ]
    unfold movingW movingZ
    field_simp [hd]
    dsimp only [dfun,tfun,gfun]
    ring
  have hg : gfun cc xx≠0 := hg' ▸ pow_ne_zero 2 (mul_ne_zero hrn hd)
  exact original_moving_residue D cc z w radical hDc hDz hc hv0 hroot hr hd hk hh hg hu hz hw hv hp
/-- The rational trace and the two radical residues retain the same
differential equation after summing and averaging. -/
theorem elementary_annihilated (D : Derivation ℚ K K) (s z a b : K) (hDs : D s=0) (hDz : D z=1)
    (hz : z≠0) (hd : s-1-1≠0) (hu : 1+(s-1)^2≠0)
    (ha : operatorApply D s z a=0) (hb : operatorApply D s z b=0) :
    operatorApply D s z (rationalTrace s z+(a+b)/2) = 0 := by
  have ht := rationalTrace_annihilated D s z hDs hDz hz hd hu
  have dhalf (v : K) : D (v/2) = D v/2 := by
    have hd2 : D (2:K)=0 := D.map_natCast 2
    rw [D.leibniz_div_const v 2 hd2, smul_eq_mul, div_eq_mul_inv, mul_comm]
  simp only [operatorApply, map_add, dhalf] at *
  linear_combination ht + (1/2:K)*ha + (1/2:K)*hb
end Elizalde.ElementaryQ
