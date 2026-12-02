import PackedHermiteMap
import ElementaryCircuit

namespace Elizalde.PackedHermite
open Elizalde.ElementaryPacking

def expression : Ops Expr := ⟨.lit,.add,.mul⟩
def inRing (K : Type) [CommRing K] : Ops K := ⟨Int.cast,(· + ·),(· * ·)⟩

theorem massRespects (b d : Nat) : Respects expression major (Expr.mass b d) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem evalRespects {K : Type} [CommRing K] (s z : K) :
    Respects expression (inRing K) (Expr.eval s z) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem intRespects (b d : Int) : Respects expression signed (Expr.eval b d) := by
  refine ⟨?_,fun _ _ => rfl, fun _ _ => rfl⟩
  intro a
  exact Int.cast_id

/-- The two certified no-carry bounds and the exact integer row equalities
prove vanishing of each fraction-free residual in every commutative ring. -/
theorem universal_remainder (input : Input) (b d : Nat)
    (hb : (runFull major 1 1 input).all (· < b) = true)
    (hd : (runFull major b 1 input).all (· < d) = true)
    (he : (runFull signed b d input).all (· == 0) = true) {K : Type} [CommRing K] (s z : K) :
    ∀ v ∈ runFull (inRing K) s z input, v = 0 := by
  let expressions := runFull expression Expr.c Expr.x input
  have hm (u v : Nat) : expressions.map (Expr.mass u v) = runFull major u v input :=
    (massRespects u v).runFull Expr.c Expr.x input
  have hs : expressions.map (Expr.eval (b:Int) (d:Int)) = runFull signed b d input :=
    (intRespects b d).runFull Expr.c Expr.x input
  have hk : expressions.map (Expr.eval s z) = runFull (inRing K) s z input :=
    (evalRespects s z).runFull Expr.c Expr.x input
  intro v hv
  rw [← hk] at hv
  obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hv
  apply expr_zero e b d
  · exact of_decide_eq_true (List.all_eq_true.mp hb _ ((hm 1 1) ▸ List.mem_map_of_mem hem))
  · exact of_decide_eq_true (List.all_eq_true.mp hd _ ((hm b 1) ▸ List.mem_map_of_mem hem))
  · have hei := List.mem_map_of_mem (f:=Expr.eval (b:Int) (d:Int)) hem
    rw [hs] at hei
    exact eq_of_beq (List.all_eq_true.mp he _ hei)

private def leadingExpression : Expr :=
  let t : Expr := .mul (.sub .c (.lit 1)) (.sub .c (.lit 1))
  let a : Expr := .sub (.lit 1) t
  .add (build expression .c .x []).lead (.mul (.lit 4) (.mul a a))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leadingChecks :
    leadingExpression.mass 1 1 < 2^12 ∧ leadingExpression.mass (2^12) 1 < 2^80 ∧
    leadingExpression.eval (2^12 : Int) (2^80 : Int) = 0 := by decide +kernel

theorem leading_formula {K : Type} [CommRing K] (s z : K) (input : Input) :
    (build (inRing K) s z input).lead = -4*(1-(s-1)^2)^2 := by
  have he := expr_zero leadingExpression (2^12) (2^80)
    leadingChecks.1 leadingChecks.2.1 leadingChecks.2.2 s z
  have hl := ((evalRespects s z).build Expr.c Expr.x []).2.2.2
  change Expr.eval s z (build expression .c .x []).lead = (build (inRing K) s z []).lead at hl
  simp only [leadingExpression,Expr.eval,Int.cast_one,Int.cast_ofNat] at he
  rw [hl] at he
  change (build (inRing K) s z []).lead = _
  linear_combination he

end Elizalde.PackedHermite
