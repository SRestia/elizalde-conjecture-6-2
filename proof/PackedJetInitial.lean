import PackedJetEvaluation

/-! The physical curve and numerator supply normalized fifth-order jets. -/
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial Elizalde.PackedJets
open scoped Differential
variable {K : Type} [Field K] [Differential K]

private theorem valid_const (u v : K) (n : Nat) (hv : v′=0) : Valid u n [[v]] := by
  have hh : jetAt u [[v]]=C v := by simp [jetAt,atU,polynomial]
  rw [Valid,hh]
  exact Correct.constant hv n

private theorem valid_jetLit (u : K) (n : Nat) (k : Int) : Valid u n (jOp.lit k) := by
  rw [Valid,jet_lit]
  exact Correct.constant (Derivation.map_intCast (Differential.deriv : Derivation ℤ K K) k) n

private theorem valid_u (u : K) (hu : u′=0) :
    Valid u 5 [[scalar.lit 0,scalar.lit 1]] := by
  have hh : jetAt u [[scalar.lit 0,scalar.lit 1]]=C u := by simp [jetAt,atU,polynomial,scalar]
  rw [Valid,hh]
  exact Correct.constant hu _

private theorem valid_z (u z : K) (hz : z′=1) :
    Valid u 5 [[z],[scalar.lit 1]] := by
  have hh : jetAt u [[z],[scalar.lit 1]]=C z + X := by simp [jetAt,atU,polynomial,scalar]
  rw [Valid,hh]
  exact Correct.coordinate hz _

theorem initial_valid (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) :
    let b := initial scalar s z
    Valid u 5 b.r ∧ Valid u 5 b.v ∧ Valid u 5 b.z ∧ Valid u 5 b.p := by
  let t := scalar.mul (scalar.add s (scalar.lit (-1))) (scalar.add s (scalar.lit (-1)))
  have da : Valid u 5 [[scalar.add (scalar.lit 1) (scalar.mul (scalar.lit (-1)) t)]] := by
    apply valid_const
    simp [t,scalar,Derivation.leibniz,hs]
  have db : Valid u 5 [[scalar.mul (scalar.lit 2) t]] := by
    apply valid_const
    simp [t,scalar,Derivation.leibniz,hs,show (2:K)′=0 from Differential.deriv.map_natCast 2]
  have de : Valid u 5 [[scalar.mul (scalar.lit (-1)) t]] := by
    apply valid_const
    simp [t,scalar,Derivation.leibniz,hs]
  have hU := valid_u u hu
  have hZ := valid_z u z hz
  have hl (k : Int) := valid_jetLit u 5 k
  have hm {a b : Jet K} (ha : Valid u 5 a) (hb : Valid u 5 b) := Valid.mul ha hb (by decide)
  have hp {a b : Jet K} (ha : Valid u 5 a) (hb : Valid u 5 b) := Valid.add ha hb
  have hzz := hm hZ hZ
  have he := hp (hm (hl (-4)) hzz) de
  have hlin := hp (hl 1) (hm (hl (-4)) hU)
  have harg := hp hU (hm (hl 4) hzz)
  have hr := hp (hp (hm (hm hU hU) (hm da da))
    (hm hU (hp (hp (hm da db) (hm (hl (-2)) (hm he da))) (hm db db))))
    (hm he (hp (hp da db) he))
  have hv := hm hlin (hp (hm harg harg) (hm (hl (-4)) hzz))
  have hw := hm (hm (hp (hl 1) (hm (hl (-2)) hZ)) hlin) (hp (hp hU (hm (hl 2) hZ)) (hm (hl 4) hzz))
  exact ⟨hr,hv,hZ,hw⟩

def jetRV (b : Start K) := jOp.mul b.r b.v
def jetQ (b : Start K) := jscale scalar 2 (jOp.mul b.z (jetRV b))
def jetRG (b : Start K) := jOp.mul b.z (jOp.mul (jderiv scalar b.r) b.v)
def jetVG (b : Start K) := jOp.mul b.z (jOp.mul b.r (jderiv scalar b.v))

theorem base_valid (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) :
    let b := initial scalar s z
    Valid u 5 (jetQ b) ∧ Valid u 5 (jetRV b) ∧ Valid u 4 (jetRG b) ∧ Valid u 4 (jetVG b) := by
  obtain ⟨hr,hv,hz',_⟩ := initial_valid u s z hu hs hz
  have hrv := hr.mul hv (by decide)
  have hr' := hr.weaken (by decide : 4≤5)
  have hv' := hv.weaken (by decide : 4≤5)
  have hz'' := hz'.weaken (by decide : 4≤5)
  exact ⟨(hz'.mul hrv (by decide)).scale 2,hrv,
    hz''.mul (hr.dz.mul hv' (by decide)) (by decide),
    hz''.mul (hr'.mul hv.dz (by decide)) (by decide)⟩

theorem base_values (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) :
    let b := initial scalar s z
    let r := headAt u b.r
    let v := headAt u b.v
    headAt u b.z=z ∧ headAt u (jetRV b)=r*v ∧ headAt u (jetQ b)=2*z*r*v ∧
      headAt u (jetRG b)=z*r′*v ∧ headAt u (jetVG b)=z*r*v′ := by
  let b := initial scalar s z
  have hz' : headAt u b.z=z := by
    change headAt u [[z],[scalar.lit 1]]=z
    simp [headAt,jetAt,atU,polynomial]
  obtain ⟨hr,hv,_,_⟩ := initial_valid u s z hu hs hz
  dsimp only
  change headAt u b.z=z ∧ _
  refine ⟨hz',?_,?_,?_,?_⟩ <;>
    simp only [jetRV,jetRG,jetVG,jetQ,head_scale,head_mul,hr.head_dz (by decide),
      hv.head_dz (by decide),show headAt u (initial scalar s z).z=z from hz',Int.cast_ofNat] <;> ring

omit [Differential K] in
theorem base_numerator (u s z : K) :
    headAt u (initial scalar s z).p=(1-2*z)*(1-4*u)*(u+2*z+4*z^2) := by
  dsimp only [initial,Id.run, pure,Bind.bind,id]
  simp only [head_mul,head_plus]
  simp [headAt,jetAt,atU,polynomial,scalar,jc,pc]
  ring

end Elizalde.PackedHermite
