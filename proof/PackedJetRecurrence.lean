import PackedJetInitial
import PackedHermiteCurve
import EllipticHermite

/-! The five destructive-looking list updates are exactly the ordinary
derivative recurrence for the numerator of the elliptic differential. -/
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial Elizalde.EllipticHermite
open scoped Differential
variable {K : Type} [Field K]

def jetDrift (i : Nat) (rv rg vg : Jet K) := jOp.add
  (jscale scalar (2*(i+1)) (jOp.add rv rg)) (jscale scalar (2*i+1) vg)

def jetStep (i : Nat) (q rv rg vg w : Jet K) :=
  (jOp.add (jOp.mul q (jderiv scalar w))
    (jscale scalar (-1) (jOp.mul (jetDrift i rv rg vg) w))).take (5-i)

def numeratorJet (b : Start K) : Nat → Jet K
  | 0 => b.p
  | i+1 => jetStep i (jetQ b) (jetRV b) (jetRG b) (jetVG b) (numeratorJet b i)

theorem r_head (u s z : K) : headAt u (initial scalar s z).r=curveR u s z := by
  rw [← atU_zero]
  change (rowR s z).eval u=curveR u s z
  exact eval_rowR u s z

theorem v_head (u s z : K) : headAt u (initial scalar s z).v=curveV u z := by
  rw [← atU_zero]
  change (rowV s z).eval u=curveV u z
  exact eval_rowV u s z

variable [Differential K]

theorem valid_step {u : K} {i : Nat} (hi : i<5) {q rv rg vg w : Jet K}
    (hq : Valid u 5 q) (hrv : Valid u 5 rv) (hrg : Valid u 4 rg) (hvg : Valid u 4 vg)
    (hw : Valid u (5-i) w) : Valid u (5-(i+1)) (jetStep i q rv rg vg w) := by
  let n := 5-(i+1)
  have h4 : n≤4 := by dsimp [n]; omega
  have h5 : n≤5 := by omega
  have he : n+1=5-i := by dsimp [n]; omega
  have hnew : Valid u n (jderiv scalar w) := (he.symm ▸ hw).dz
  have hd : Valid u n (jetDrift i rv rg vg) :=
    (((hrv.weaken h5).add (hrg.weaken h4)).scale _).add ((hvg.weaken h4).scale _)
  have hn : n<6 := by omega
  exact (((hq.weaken h5).mul hnew hn).add ((hd.mul (hw.weaken (by omega)) hn).scale _)).take _
    (by omega)

theorem head_step {u : K} {i : Nat} (hi : i<5) (q rv rg vg w : Jet K)
    (hw : Valid u (5-i) w) :
    headAt u (jetStep i q rv rg vg w) = headAt u q*(headAt u w)′-
      (2*((i:K)+1)*(headAt u rv+headAt u rg)+(2*(i:K)+1)*headAt u vg)*headAt u w := by
  rw [jetStep,head_take _ _ _ (by omega)]
  simp only [jetDrift,head_plus,head_mul,head_scale,hw.head_dz (by omega)]
  push_cast
  ring

theorem numerator_valid (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) (i : Nat) (hi : i≤5) :
    Valid u (5-i) (numeratorJet (initial scalar s z) i) := by
  induction i with
  | zero => exact (initial_valid u s z hu hs hz).2.2.2
  | succ i ih =>
    obtain ⟨hq,hrv,hrg,hvg⟩ := base_valid u s z hu hs hz
    exact valid_step (by omega) hq hrv hrg hvg (ih (by omega))

def numValue (u s z : K) (i : Nat) := headAt u (numeratorJet (initial scalar s z) i)

theorem num_recurrence (u s z y : K) (hu : u′=0) (hs : s′=0) (hz : z′=1)
    (hy : y^2=curveV u z) (i : Nat) (hi : i<5) :
    numValue u s z (i+1) = factor z (curveR u s z) y * (numValue u s z i)′ -
      drift Differential.deriv i z (curveR u s z) y * numValue u s z i := by
  obtain ⟨_,hrv,hq,hrg,hvg⟩ := base_values u s z hu hs hz
  unfold numValue
  rw [numeratorJet, head_step hi _ _ _ _ _ (numerator_valid u s z hu hs hz i (by omega)),
    hq,hrv,hrg,hvg,r_head,v_head]
  unfold Elizalde.EllipticHermite.factor drift
  rw [hy]
  ring

end Elizalde.PackedHermite
