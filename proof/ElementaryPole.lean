import ElementaryConnection

/-! Identification and annihilation of the actual moving-pole residue on
either branch of the parametrized conic. -/

namespace Elizalde.ElementaryQ
open Elizalde.Elementary Elizalde.ElementaryRadical

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

def movingW (cc xx : K) := cc*(xx^2+1)/dfun cc xx
def movingZ (cc xx : K) := tfun cc xx/(2*dfun cc xx)
def movingQ (cc xx rr : K) :=
  KernelConic.residueFactor cc (movingZ cc xx) (movingW cc xx) * (rr/dfun cc xx)
def normalization (cc : K) := -(2*(cc+1))/(cc*(1+cc^2))

omit [Algebra ℚ K] in
/-- The supplied root is the square root in the original residue after
division by the parametrization denominator. -/
theorem radical_on_conic (cc xx rr : K) (hd : dfun cc xx ≠ 0) (hr : rr^2=gfun cc xx) :
    (rr/dfun cc xx)^2 = (1-movingW cc xx)^2-4*(movingZ cc xx)^2 := by
  unfold movingW movingZ
  rw [div_pow, hr]
  field_simp [hd]
  dsimp only [gfun, dfun, tfun]
  ring

omit [Algebra ℚ K] in
theorem movingQ_normalized (cc xx rr : K) (hc : cc≠0) (hd : dfun cc xx ≠ 0) (hh : hfun cc xx ≠ 0)
    (hu : 1+cc^2 ≠ 0) (hz : movingZ cc xx ≠ 0)
    (hw : movingW cc xx-2*movingZ cc xx ≠ 0) (hv : 1-movingW cc xx-2*movingZ cc xx ≠ 0)
    (hp : movingW cc xx+cc^2*(1-movingW cc xx) ≠ 0) :
    movingQ cc xx rr = normalization cc * (rr*Elizalde.ElementaryRadical.n0 cc xx/hfun cc xx) := by
  unfold movingQ normalization KernelConic.residueFactor
  rw [div_mul_div_comm, div_mul_div_comm]
  apply (div_eq_div_iff _ _).2
  · unfold movingW movingZ
    dsimp only [Elizalde.ElementaryRadical.n0, hfun, kfun]
    field_simp [hd]
    dsimp only [dfun, tfun]
    ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz) hu) hw) hv) hp) hd
  · exact mul_ne_zero (mul_ne_zero hc hu) hh

/-- The order-five coefficient table kills each of the two conjugate
residues, before taking their trace. -/
theorem movingQ_annihilated (D : Derivation ℚ K K) (cc xx rr : K) (hDc : D cc=0) (hDx : D xx=1)
    (hc : cc≠0) (hd : dfun cc xx≠0) (hk : kfun cc xx≠0) (hh : hfun cc xx≠0)
    (hg : gfun cc xx≠0) (hr : rr^2=gfun cc xx)
    (hu : 1+cc^2 ≠ 0) (hz : movingZ cc xx ≠ 0)
    (hw : movingW cc xx-2*movingZ cc xx ≠ 0) (hv : 1-movingW cc xx-2*movingZ cc xx ≠ 0)
    (hp : movingW cc xx+cc^2*(1-movingW cc xx) ≠ 0) :
    operatorApply (zDerivative D cc xx) (cc+1) (movingZ cc xx) (movingQ cc xx rr)=0 := by
  have htwo : D 2=0 := D.map_natCast 2
  have hcst : D (normalization cc) = 0 := by
    simp [normalization, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hDc, htwo]
  have hdistr (y : K) : zDerivative D cc xx (normalization cc * y) =
      normalization cc*zDerivative D cc xx y := by
    simp [zDerivative, D.leibniz, hcst, mul_left_comm]
  rw [movingQ_normalized cc xx rr hc hd hh hu hz hw hv hp]
  have he := normalized_annihilated D cc xx rr hDc hDx hc hd hk hh hg hr
  dsimp only [operatorApply, movingZ] at *
  simp only [hdistr]
  linear_combination normalization cc * he

end Elizalde.ElementaryQ
