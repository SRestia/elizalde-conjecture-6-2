import PackedJetRecurrence

/-! Identify the accumulator in the compact circuit with the six
operator rows evaluated at the six cleared derivatives. -/
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial
variable {K : Type} [Field K]

abbrev Block := List (List Int)
def opValue (s z : K) (b : Block) := horner scalar (horner scalar scalar.lit s) z b

private theorem advance_head (u s z : K) (q rv rg vg : Jet K) (st : Poly K × Jet K) (b : Block) (i : Nat) :
    atU u (advance scalar s z q rv rg vg st (b,i)).1 =
      atU u st.1*headAt u q + opValue s z b*headAt u st.2 := by
  rcases st with ⟨h,w⟩
  have hmap : atU u ((atZero (pc scalar) w).map (scalar.mul (opValue s z b))) =
      opValue s z b*headAt u w := by rw [← atU_zero]; exact atU_scale _ _ _
  by_cases hi : i<5 <;> simp only [advance,hi,if_true,if_false] <;>
    rw [(eval_gates u).add,(eval_gates u).mul] <;>
    change atU u h*atU u (atZero (pc scalar) q)+atU u ((atZero (pc scalar) w).map (scalar.mul (opValue s z b))) = _ <;>
    rw [atU_zero,hmap]

private theorem advance_tail (s z : K) (b : Start K) (st : Poly K × Jet K) (block : Block)
    (i : Nat) (hi : i<5) : (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b) st (block,i)).2 =
      jetStep i (jetQ b) (jetRV b) (jetRG b) (jetVG b) st.2 := by
  rcases st with ⟨h,w⟩
  simp only [advance,hi,if_true]
  rfl

def sixBlocks (f : Nat → Block) := [f 0,f 1,f 2,f 3,f 4,f 5]

private theorem fold_six {A : Type*} (g : A → Block × Nat → A) (f : Nat → Block) (a : A) :
    (sixBlocks f).zipIdx.foldl g a = (List.range 6).foldl (fun st i => g st (f i,i)) a := rfl

private theorem six_sum (H op p : Nat → K) (q : K) (h0 : H 0=0)
    (step : ∀ i≤5, H (i+1)=H i*q+op i*p i) :
    H 6=∑ i ∈ Finset.range 6, op i*p i*q^(5-i) := by
  rw [step 5 (by decide),step 4 (by decide),step 3 (by decide),step 2 (by decide),
    step 1 (by decide),step 0 (by decide),h0]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub]
  ring

private theorem fold_head (u s z : K) (f : Nat → Block) (b : Start K) :
    let q := headAt u (jetQ b)
    atU u ((sixBlocks f).zipIdx.foldl (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b)) ([],b.p)).1 =
      ∑ i ∈ Finset.range 6, opValue s z (f i) * headAt u (numeratorJet b i) * q^(5-i) := by
  let adv := advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b)
  let q := headAt u (jetQ b)
  let H (n : Nat) := ((List.range n).foldl (fun st i => adv st (f i,i)) ([],b.p))
  have hs (i : Nat) : H (i+1) = adv (H i) (f i,i) := by simp [H,List.range_succ]
  have hw (i : Nat) (hi : i≤5) : (H i).2 = numeratorJet b i := by
    induction i with
    | zero => rfl
    | succ n ih =>
      rw [hs]
      change (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b) _ _).2 = _
      rw [advance_tail _ _ _ _ _ _ (by omega),ih (by omega)]
      rfl
  have hrow (i : Nat) (hi : i≤5) :
      atU u (H (i+1)).1 = atU u (H i).1*q + opValue s z (f i)*headAt u (numeratorJet b i) := by
    rw [hs]
    change atU u (advance scalar s z _ _ _ _ _ _).1 = _
    rw [advance_head,hw _ hi]
  have h0 : atU u (H 0).1 = 0 := by simp [H,atU,polynomial]
  rw [fold_six]
  dsimp only
  change atU u (H 6).1 = ∑ i ∈ Finset.range 6, _ * _ * q^(5-i)
  exact six_sum (fun i => atU u (H i).1) (fun i => opValue s z (f i)) (fun i => headAt u (numeratorJet b i)) q h0 hrow

private theorem build_accumulator (s z : K) (input : Input) :
    let b := initial scalar s z
    (build scalar s z input).h = (input.zipIdx.foldl
      (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b)) ([],b.p)).1 := by
  unfold build jetQ jetRV jetRG jetVG
  rfl

theorem build_head (u s z : K) (f : Nat → Block) :
    let b := initial scalar s z
    let q := headAt u (jetQ b)
    atU u (build scalar s z (sixBlocks f)).h =
      ∑ i ∈ Finset.range 6, opValue s z (f i) * numValue u s z i * q^(5-i) := by
  rw [build_accumulator]
  simpa only [numValue] using fold_head u s z f (initial scalar s z)

end Elizalde.PackedHermite
