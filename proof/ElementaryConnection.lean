import ElementaryQCheck
import ElementaryTrace
import KernelConic

namespace Elizalde.ElementaryQ
open Elizalde.ElementaryPacking Elizalde.Elementary Elizalde.EllipticData
open Elizalde.ElementaryRadical (kfun dfun tfun hfun gfun jfun mfun next)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]

private theorem eval_add (s v : K) (p q : Expr) : (p+q).eval s v = p.eval s v+q.eval s v := rfl
private theorem eval_sub (s v : K) (p q : Expr) : (p-q).eval s v = p.eval s v-q.eval s v := rfl
private theorem eval_mul (s v : K) (p q : Expr) : (p*q).eval s v = p.eval s v*q.eval s v := rfl
private theorem eval_pow (s v : K) (p : Expr) (i : ℕ) : (p^i).eval s v=p.eval s v^i := rfl
private theorem eval_num (s v : K) (i : ℕ) : (OfNat.ofNat i : Expr).eval s v=(i:K) := by
  change ((i:ℤ):K) = i
  simp

private theorem e0 (s v : K) : (0:Expr).eval s v=0 := by change ((0:ℤ):K)=0; simp
private theorem e1 (s v : K) : (1:Expr).eval s v=1 := by change ((1:ℤ):K)=1; simp
private theorem e2 (s v : K) : (2:Expr).eval s v=2 := by change ((2:ℤ):K)=2; norm_num
private theorem e4 (s v : K) : (4:Expr).eval s v=4 := by change ((4:ℤ):K)=4; norm_num
private theorem ec (s v : K) : c.eval s v=s := rfl
private theorem ex (s v : K) : x.eval s v=v := rfl
private theorem et (s v : K) : t.eval s v=tfun s v := by simp [t,tfun,eval_mul,eval_sub,eval_pow,e1,ec,ex]
private theorem ed (s v : K) : d.eval s v=dfun s v := by simp [d,dfun,eval_mul,eval_add,eval_pow,e1,e2,ec,ex]
private theorem ek (s v : K) : k.eval s v=kfun s v := by simp [k,kfun,eval_mul,eval_add,eval_pow,e1,e2,ec,ex]
private theorem eg (s v : K) : g.eval s v=gfun s v := by simp [g,gfun,eval_mul,eval_sub,eval_pow,e4,ex,et]
private theorem eh (s v : K) : h.eval s v=hfun s v := by simp [h,hfun,eval_mul,eval_sub,eval_pow,e1,e2,ex,et,ek]
private theorem ej (s v : K) : j.eval s v=jfun (kfun s v) (hfun s v) (gfun s v) := by simp [j,jfun,eval_mul,eg,eh,ek]
private theorem em (s v : K) : m.eval s v=mfun s (kfun s v) (hfun s v) (gfun s v) := by simp [m,mfun,eval_mul,ej,ek,ec]
private theorem eval_hor (s v : K) (u : Expr) (r : List Int) :
    (hor u (r.map .lit)).eval s v = intPoly (u.eval s v) r := by
  induction r with
  | nil => simp [hor, intPoly, horner, e0]
  | cons a r ih =>
    cases r with
    | nil => simp [hor, intPoly, horner, Expr.eval]
    | cons b r =>
      change (plus (.lit a) (times' u (hor u ((b::r).map .lit)))).eval s v = _
      rw [plus_eval, times_eval, ih]
      rfl

private theorem homogeneous_eval (cc xx : K) (p : List (List Int)) (hlen : p.length ≤ 28)
    (he : 2*dfun cc xx ≠ 0) :
    (homog p).eval cc xx = (2*dfun cc xx)^27 * plane (cc+1) (tfun cc xx/(2*dfun cc xx)) p := by
  let a := tfun cc xx
  let b := 2*dfun cc xx
  let zz := a/b
  have ab : zz*b=a := div_mul_cancel₀ _ he
  have row (i : ℕ) (hi : i≤27) : a^i*b^(27-i) = b^27*zz^i := by
    rw [← ab, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi, mul_comm]
  have hh (q : List (List Int)) (i : ℕ) (hi : i+q.length≤28) :
      ((q.zipIdx i |>.map fun entry =>
        times' (hor (c+1) (entry.1.map .lit)) (times' (t^entry.2) ((2*d)^(27-entry.2))))
        |>.foldr plus 0).eval cc xx = b^27 * zz^i * plane (cc+1) zz q := by
    induction q generalizing i with
    | nil => simp [plane, horner, e0]
    | cons q qs ih =>
      have hi' : i+1+qs.length ≤ 28 := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
      have hi0 : i≤27 := by simp at hi; omega
      simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons, plus_eval, times_eval, eval_hor, ih _ hi', eval_add,eval_mul,eval_pow,e1,e2,ec,et,ed]
      change intPoly (cc+1) q * (a^i*b^(27-i)) + _ = b^27*zz^i*(intPoly (cc+1) q + zz*_)
      rw [row i hi0, pow_succ]; unfold plane
      ring
  simpa [homog, zz, a, b] using hh p 0 (by simpa using hlen)

private theorem numerator_rec (D : Derivation ℚ K K) (cc xx : K) (hc : D cc=0) (hx : D xx=1)
    (i : ℕ) (hi : i<5) :
    (U (i+1)).eval cc xx = 2*next D (dfun cc xx) (kfun cc xx) (hfun cc xx)
      (gfun cc xx) ((U i).eval cc xx) i := by
  have good : passed (residual i)=true := by
    interval_cases i
    · exact rec0_cert
    · exact rec1_cert
    · exact rec2_cert
    · exact rec3_cert
    · exact rec4_cert
  have hh := sound _ good cc xx
  simp only [residual, eval_add, eval_sub, eval_mul, eval_pow, e0,e1,e2,e4,
    ← deriv_eval D cc xx hc hx (U i), ← deriv_eval D cc xx hc hx h,
    ← deriv_eval D cc xx hc hx g, ← deriv_eval D cc xx hc hx k,
    ed,ej,ek,eh,eg, show ∀ a : ℤ, (Expr.lit a).eval cc xx = (a:K) from fun _ => rfl, Int.cast_natCast] at hh
  dsimp only [next]
  linear_combination hh

private theorem numerator_initial (cc xx : K) :
    (U 0).eval cc xx = Elizalde.ElementaryRadical.n0 cc xx := by
  have hh := sound _ initial_cert cc xx
  simp only [initial, eval_sub, eval_mul, eval_add, eval_pow, e1,e2,ec,ex,sub_eq_zero] at hh
  exact hh

/-- Evaluation of the final integer certificate in the conic parameter. -/
private theorem operator_sum (cc xx : K) (hd : dfun cc xx ≠ 0) :
    let z := tfun cc xx/(2*dfun cc xx)
    let M := 2*mfun cc (kfun cc xx) (hfun cc xx) (gfun cc xx)
    let p := fun a => plane (cc+1) z a
    let u := fun i => (U i).eval cc xx
    p operator_0*u 0*M^5 + p operator_1*u 1*M^4 + p operator_2*u 2*M^3 +
      p operator_3*u 3*M^2 + p operator_4*u 4*M + p operator_5*u 5=0 := by
  have hd2 : 2*dfun cc xx ≠ 0 := mul_ne_zero (by norm_num) hd
  have hs := sound _ last_cert cc xx
  simp only [lastResidue, operator, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, plus_eval, times_eval, eval_pow, eval_mul, e2, e0, em] at hs
  rw [homogeneous_eval cc xx operator_0 (by decide) hd2,
    homogeneous_eval cc xx operator_1 (by decide) hd2,
    homogeneous_eval cc xx operator_2 (by decide) hd2,
    homogeneous_eval cc xx operator_3 (by decide) hd2,
    homogeneous_eval cc xx operator_4 (by decide) hd2,
    homogeneous_eval cc xx operator_5 (by decide) hd2] at hs
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 27 hd2)
  rw [mul_zero]
  norm_num1 at hs
  linear_combination hs

def zDerivative (D : Derivation ℚ K K) (cc xx : K) (a : K) :=
  -(dfun cc xx)^2/(cc*kfun cc xx)*D a

/-- The order-five operator annihilates the radical solution for each
conic branch, over any characteristic-zero differential field. -/
theorem normalized_annihilated (D : Derivation ℚ K K) (cc xx rr : K) (hDc : D cc=0) (hDx : D xx=1)
    (hc : cc≠0) (hd : dfun cc xx≠0) (hk : kfun cc xx≠0) (hh : hfun cc xx≠0)
    (hg : gfun cc xx≠0) (hr : rr^2=gfun cc xx) :
    operatorApply (zDerivative D cc xx) (cc+1) (tfun cc xx/(2*dfun cc xx))
      (rr*Elizalde.ElementaryRadical.n0 cc xx/(hfun cc xx)) = 0 := by
  let h' := hfun cc xx
  let k' := kfun cc xx
  let g' := gfun cc xx
  let m' := mfun cc k' h' g'
  let M := 2*m'
  let q (i : ℕ) := rr*(U i).eval cc xx/(h'*M^i)
  have hm : m' ≠ 0 := by dsimp [m',mfun,jfun]; exact mul_ne_zero (mul_ne_zero hc hk) (mul_ne_zero (mul_ne_zero hk hh) hg)
  have hm2 : M≠0 := mul_ne_zero (by norm_num) hm
  have q0 : rr * Elizalde.ElementaryRadical.n0 cc xx / hfun cc xx = q 0 := by
    simp [q, numerator_initial, h']
  have qstep (i : ℕ) (hi : i<5) : zDerivative D cc xx (q i) = q (i+1) := by
    let n := (U i).eval cc xx
    have eq1 : q i = (rr*n/(h'*m'^i))/(2:K)^i := by
      dsimp [q, M, n]; field_simp; ring
    have Dtwo : D ((2:K)^i) = 0 := by
      have D2 : D 2=0 := D.map_natCast 2
      simp [Derivation.leibniz_pow, D2]
    have hstep := Elizalde.ElementaryRadical.residue_step D cc (dfun cc xx) k' h' g' rr n i hc hDc hk hh hg hr
    change _ * D (rr*n/(h'*m'^i)) = rr * next D _ _ _ _ n i / (h'*m'^(i+1)) at hstep
    dsimp only [zDerivative]
    rw [eq1, D.leibniz_div_const _ _ Dtwo, smul_eq_mul, mul_left_comm, hstep]
    dsimp only [q]
    rw [numerator_rec D cc xx hDc hDx i hi]
    change _ = rr*(2*next D _ k' h' g' n i)/(h'*M^(i+1))
    dsimp only [M]
    rw [mul_pow, pow_succ (2:K)]
    field_simp
  rw [q0]
  simp only [operatorApply, qstep 0 (by decide), qstep 1 (by decide), qstep 2 (by decide),
    qstep 3 (by decide), qstep 4 (by decide)]
  let p := plane (cc+1) (tfun cc xx/(2*dfun cc xx))
  let u := fun i => (U i).eval cc xx
  have hs := operator_sum cc xx hd
  change p operator_0*u 0*M^5 + p operator_1*u 1*M^4 + p operator_2*u 2*M^3 +
    p operator_3*u 3*M^2 + p operator_4*u 4*M + p operator_5*u 5=0 at hs
  have hh' : h'≠0 := hh
  have den (i : ℕ) (hi : i≤5) : (h'*M^5) * q i = rr*u i * M^(5-i) := by
    have hp : M^5=M^i*M^(5-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
    dsimp only [q,u]
    rw [hp]
    field_simp [hh',hm2]
  change p operator_0*q 0 + p operator_1*q 1 + p operator_2*q 2 +
    p operator_3*q 3 + p operator_4*q 4 + p operator_5*q 5 = 0
  apply mul_left_cancel₀ (mul_ne_zero hh' (pow_ne_zero 5 hm2))
  rw [mul_zero]
  simp only [mul_add]
  have oneterm (a : List (List ℤ)) (i : ℕ) (hi : i≤5) :
      h'*M^5*(p a*q i) = p a*(rr*u i*M^(5-i)) := by rw [mul_left_comm, den i hi]
  rw [oneterm _ 0 (by decide),oneterm _ 1 (by decide),oneterm _ 2 (by decide),
    oneterm _ 3 (by decide),oneterm _ 4 (by decide),oneterm _ 5 (by decide)]
  norm_num1
  linear_combination rr*hs

end Elizalde.ElementaryQ
