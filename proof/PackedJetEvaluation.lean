import PackedHermiteMap
import PackedHermiteImage
import PackedHermiteJets

/-! Interpret the compact arithmetic circuit as normalized Taylor jets. -/
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial Elizalde.PackedJets
open scoped Differential
variable {K : Type} [Field K]

def atU (u : K) (xs : Poly K) := (polynomial xs).eval u
def jetAt (u : K) (js : Jet K) : K[X] := polynomial (js.map (atU u))
def headAt (u : K) (js : Jet K) := (jetAt u js).coeff 0
abbrev jOp : Ops (Jet K) := jc (pc (scalar : Ops K))

theorem eval_gates (u : K) : Respects (pc scalar) scalar (atU u) where
  lit k := by simp [atU,pc,scalar,polynomial]
  add a b := by simp [atU,pc,scalar,polynomial_plus]
  mul a b := by simp [atU,pc,scalar,polynomial_times]

theorem atU_scale (u k : K) (xs : Poly K) : atU u (xs.map (k*·)) = k*atU u xs := by
  simp [atU,polynomial_scale]

theorem atU_zero (u : K) (j : Jet K) : atU u (atZero (pc scalar) j) = headAt u j := by
  cases j <;> simp [atU,atZero,pc,scalar,headAt,jetAt,polynomial]

theorem jet_lit (u : K) (k : Int) : jetAt u (jOp.lit k) = C (k : K) := by
  simp [jetAt,atU,jOp,jc,pc,scalar,polynomial]

theorem jet_plus (u : K) (a b : Jet K) :
    jetAt u (jOp.add a b)=jetAt u a+jetAt u b := by
  unfold jetAt
  have h := (eval_gates u).jc.add a b
  change List.map (atU u) (jOp.add a b) = plus (·+·) _ _ at h
  rw [h,polynomial_plus]

theorem jet_mul_coeff (u : K) (a b : Jet K) (i : Nat) (hi : i < 6) :
    (jetAt u (jOp.mul a b)).coeff i=(jetAt u a*jetAt u b).coeff i := by
  unfold jetAt
  have h := (eval_gates u).jc.mul a b
  rw [h]
  simp only [jc,scalar,Int.cast_zero,polynomial_take_coeff _ hi,polynomial_times]

theorem jet_deriv (u : K) (a : Jet K) :
    jetAt u (jderiv scalar a) = derivative (jetAt u a) := by
  unfold jetAt jderiv
  rw [Respects.map_deriv (scale' := fun n (v : K) => (n : K)*v) (by
    intro i v
    simpa only [scalar,Int.cast_natCast] using atU_scale u (i : K) v), polynomial_deriv]

theorem jet_scale (u : K) (k : Int) (a : Jet K) :
    jetAt u (jscale scalar k a) = C (k:K)*jetAt u a := by
  unfold jetAt jscale
  rw [← polynomial_scale]
  congr 1
  simp only [List.map_map, Function.comp_def, scalar,atU_scale]

theorem jet_take (u : K) (a : Jet K) (i m : Nat) (hi : i < m) :
    (jetAt u (a.take m)).coeff i=(jetAt u a).coeff i := by
  rw [jetAt,jetAt,List.map_take,polynomial_take_coeff _ hi]

theorem head_plus (u : K) (a b : Jet K) : headAt u (jOp.add a b)=headAt u a +headAt u b := by
  simp [headAt,jet_plus]

theorem head_mul (u : K) (a b : Jet K) : headAt u (jOp.mul a b)=headAt u a * headAt u b := by
  simp only [headAt,jet_mul_coeff u a b 0 (by decide),mul_coeff_zero]

theorem head_scale (u : K) (k : Int) (a : Jet K) : headAt u (jscale scalar k a)=(k:K)*headAt u a := by
  simp [headAt,jet_scale]

theorem head_take (u : K) (a : Jet K) (m : Nat) (hm : 0 < m) : headAt u (a.take m)=headAt u a :=
  jet_take u a 0 m hm

variable [Differential K]
def Valid (u : K) (n : Nat) (a : Jet K) := Correct n (jetAt u a)

theorem Valid.weaken {u : K} {m n : Nat} {a : Jet K} (h : Valid u n a) (hm : m≤n) :
    Valid u m a := Correct.weaken h hm

theorem Valid.add {u : K} {n : Nat} {a b : Jet K} (ha : Valid u n a) (hb : Valid u n b) :
    Valid u n (jOp.add a b) := by rw [Valid,jet_plus]; exact Correct.add ha hb

theorem Valid.mul {u : K} {n : Nat} {a b : Jet K} (ha : Valid u n a) (hb : Valid u n b)
    (hn : n<6) : Valid u n (jOp.mul a b) := by
  apply (Correct.mul ha hb).congr
  intro i hi
  exact (jet_mul_coeff u a b i (by omega)).symm

theorem Valid.scale {u : K} {n : Nat} {a : Jet K} (ha : Valid u n a) (k : Int) :
    Valid u n (jscale scalar k a) := by
  rw [Valid,jet_scale]
  exact (Correct.constant (Differential.deriv (R := K) |>.map_intCast k) n).mul ha

theorem Valid.take {u : K} {n : Nat} {a : Jet K} (ha : Valid u n a) (m : Nat) (hm : n < m) :
    Valid u n (a.take m) := by
  apply Correct.congr ha
  intro i hi
  exact (jet_take u a i m (by omega)).symm

theorem Valid.dz {u : K} {n : Nat} {a : Jet K} (ha : Valid u (n+1) a) :
    Valid u n (jderiv scalar a) := by rw [Valid,jet_deriv]; exact Correct.differentiate ha

theorem Valid.head_dz {u : K} {n : Nat} {a : Jet K} (ha : Valid u n a) (hn : 0<n) :
    headAt u (jderiv scalar a) = (headAt u a)′ := by
  rw [headAt,jet_deriv]
  exact (Correct.first ha hn).symm

end Elizalde.PackedHermite
