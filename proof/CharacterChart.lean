import CharacterReflection

noncomputable section
namespace Elizalde.CharacterReflection
open PowerSeries Elizalde.RawCharacters

variable {K : Type*} [Field K]

theorem den_identity (c h w P Q : K) (hp : w*P=1) (hq : (1-w)*Q=1) :
    revDen c h P Q = ((1-w-h)*p c h w*p c h (1-w))*(P^2*Q^3) := by
  have h1 : 1-h*Q=(1-w-h)*Q := by linear_combination -hq
  have hP : P-1=(1-w)*P := by linear_combination hp
  have hQ : Q-1=w*Q := by linear_combination hq
  have h2 : 1-c^2*(P-1)^2-h^2*P^2=p c h w*P^2 := by
    rw [hP]; unfold p
    linear_combination -(w*P+1)*hp
  have h3 : 1-c^2*(Q-1)^2-h^2*Q^2=p c h (1-w)*Q^2 := by
    rw [hQ]; unfold p
    linear_combination -((1-w)*Q+1)*hq
  rw [revDen, h1,h2,h3]; ring

/-- The normalized power-series representative gives the same odd character
in either physical Laurent chart. -/
theorem scaled_chart {A : Type*} [CommRing A] (φ : PowerSeries A →+* K) (x P Q : A) (w : K)
    (hp : w*φ (C P)=1) (hq : (1-w)*φ (C Q)=1) :
    φ (scaled x P Q) = oddValue (φ X*φ (C x)) (2*φ X) w ((1-w)*φ (branch Q)) := by
  let c := φ X*φ (C x)
  let h := 2*φ X
  let U := φ (C P)
  let V := φ (C Q)
  let bulk := (1-w-h)*p c h w*p c h (1-w)
  have hden : φ (den x P Q)=bulk*(U^2*V^3) := by
    change φ (revDen _ _ _ _) = _
    simp only [revDen,map_mul,map_sub,map_one,map_pow,map_ofNat]
    exact den_identity c h w U V hp hq
  have hi := congrArg φ (den_unit x P Q)
  rw [map_mul, map_one,hden] at hi
  have hb : bulk ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hi)
  have hU : U ≠ 0 := right_ne_zero_of_mul_eq_one hp
  have hV : V ≠ 0 := right_ne_zero_of_mul_eq_one hq
  have hi' := eq_inv_of_mul_eq_one_right hi
  have hval : φ (scaled x P Q) =
      ((V^2-V)*reversedCubic c h U)*φ (branch Q)*φ (oddUnit x P Q) := by
    simp only [scaled,rest,reversedCubic,oddLead,map_mul,map_sub,map_add,map_neg,map_pow,
      map_one,map_ofNat]
    dsimp [c,h,U,V]
    ring
  rw [hval, ← cubic_identity c h w U V hp hq, hi']
  change _ = ((1-w)*φ (branch Q))*oddCubic c h w/bulk
  field_simp [hb,hU,hV]
  linear_combination (norm := ring1) -oddCubic c h w*φ (branch Q)*hq

end Elizalde.CharacterReflection
