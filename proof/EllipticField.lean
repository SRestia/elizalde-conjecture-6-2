import EllipticHermite
import EllipticHornerDeriv
import EllipticIdentities

namespace Elizalde.EllipticField
open Elizalde.EllipticGrid Elizalde.EllipticExpr Elizalde.EllipticIdentities
open Elizalde.EllipticHornerDeriv Elizalde.EllipticHermite Elizalde.EllipticData

variable {K : Type*} [Field K]

local instance (n : Nat) : OfNat E n := ⟨E.const n⟩
local instance : Add E := ⟨E.add⟩
local instance : Sub E := ⟨E.sub⟩
local instance : Mul E := ⟨E.mul⟩
local instance : Pow E Nat := ⟨E.pow⟩

private theorem ia (a b : E) (u s z : K) :
    (a+b).interpret u s z = a.interpret u s z + b.interpret u s z := rfl
private theorem isub (a b : E) (u s z : K) :
    (a-b).interpret u s z = a.interpret u s z - b.interpret u s z := rfl
private theorem im (a b : E) (u s z : K) :
    (a*b).interpret u s z = a.interpret u s z * b.interpret u s z := rfl
private theorem ip (a : E) (n : Nat) (u s z : K) :
    (a^n).interpret u s z = a.interpret u s z ^ n := rfl
private theorem ic (n : Nat) (u s z : K) :
    (OfNat.ofNat n : E).interpret u s z = (n : K) := Int.cast_natCast _

def entry (u s z : K) (cube : Cube) := (table .plain cube).interpret u s z
def opEntry (u s z : K) (op : Square) := entry u s z [trimOperator op]
def six {A : Type*} [Zero A] (a b c d e f : A) : Nat → A
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => 0

private theorem identify_entry (u s z : K) (p : Cube) :
    (table .plain p).interpret u s z = entry u s z p := rfl
private theorem identify_op (u s z : K) (op : Square) :
    entry u s z [trimOperator op] = opEntry u s z op := rfl

variable [CharZero K]

set_option linter.unusedSimpArgs false in
private theorem field_of_seven (u s z y : K) (D W : Derivation ℤ K K)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (wu : W u=1) (ws : W s=0) (wz : W z=0)
    (hz : z≠0) (hy : y≠0) (hr : model.r.interpret u s z ≠ 0)
    (yv : model.v.interpret u s z = y^2)
    (dr : model.rz.interpret u s z = D (model.r.interpret u s z))
    (dv : model.vz.interpret u s z = D (y^2))
    (wr : model.ru.interpret u s z = W (model.r.interpret u s z))
    (wv : model.vu.interpret u s z = W (y^2))
    (o0 o1 o2 o3 o4 o5 : Square) (b p0 p1 p2 p3 p4 p5 : Cube)
    (data : ∀ e ∈ equationsWith o0 o1 o2 o3 o4 o5 b p0 p1 p2 p3 p4 p5,
      e.interpret u s z=0) :
    (∑ i ∈ Finset.range 6, six (opEntry u s z o0) (opEntry u s z o1)
      (opEntry u s z o2) (opEntry u s z o3) (opEntry u s z o4) (opEntry u s z o5) i *
      D^[i] ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/base z (model.r.interpret u s z) y)) =
      W (entry u s z b /(z^6*(model.r.interpret u s z)^5*(y^2)^4*y)) := by
  have hpz (p : Cube) : (table .dz p).interpret u s z = D (entry u s z p) :=
    (derives_z D p u s z du ds dz).symm
  have hbu : (table .du b).interpret u s z = W (entry u s z b) :=
    (derives_u W b u s z wu ws wz).symm
  simp only [equationsWith, List.forall_mem_cons, List.forall_mem_nil, and_true] at data
  obtain ⟨h0,h1,h2,h3,h4,h5,hB,_⟩ := data
  simp only [next, ia, isub, im, ip, ic, sub_eq_zero, hpz, hbu, dr, dv, wr, wv, yv,
    E.interpret, identify_entry, identify_op] at h0 h1 h2 h3 h4 h5 hB
  norm_num at h0 h1 h2 h3 h4 h5 hB
  let p := six (entry u s z p0) (entry u s z p1) (entry u s z p2) (entry u s z p3)
    (entry u s z p4) (entry u s z p5)
  rw [←h0]
  apply exact_of_hermite D W p _ z (model.r.interpret u s z) y (entry u s z b)
    hz hr hy dz wz
  · intro i hi
    interval_cases i <;> norm_num [p,six,factor,drift] <;> assumption
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, p, six, factor]
    norm_num
    linear_combination hB

set_option linter.unusedSimpArgs false in
omit [CharZero K] in
private theorem model_deriv (u s z : K) (D : Derivation ℤ K K) (hs : D s=0) :
    D (model.r.interpret u s z) =
        model.ru.interpret u s z * D u + model.rz.interpret u s z * D z ∧
    D (model.v.interpret u s z) =
        model.vu.interpret u s z * D u + model.vz.interpret u s z * D z := by
  have h2 : D (2:K) = 0 := D.map_natCast 2
  have h4 : D (4:K) = 0 := D.map_natCast 4
  simp only [model, ia, isub, im, ip, ic, E.interpret, Int.cast_natCast, Nat.cast_ofNat,
    map_add, map_sub, D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, h2, h4,
    hs, map_zero, Derivation.map_one_eq_zero]
  constructor <;> ring_nf <;> simp [h2, h4, Derivation.map_one_eq_zero]

/-- Field-valued form of the actual fifth-order equation for the elliptic summand.
The seven polynomial identities are the output of the finite grid verifier. -/
theorem actual_equation_of_certificate (u s z y : K) (D W : Derivation ℤ K K)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (wu : W u=1) (ws : W s=0) (wz : W z=0)
    (hz : z≠0) (hy : y≠0) (hr : model.r.interpret u s z ≠ 0)
    (yv : model.v.interpret u s z = y^2)
    (cert : ∀ e ∈ equations, e.interpret u s z = 0) :
    (∑ i ∈ Finset.range 6, six (opEntry u s z operator_0) (opEntry u s z operator_1)
      (opEntry u s z operator_2) (opEntry u s z operator_3) (opEntry u s z operator_4)
      (opEntry u s z operator_5) i *
      D^[i] ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/base z (model.r.interpret u s z) y)) =
      W (entry u s z witness /(z^6*(model.r.interpret u s z)^5*(y^2)^4*y)) := by
  obtain ⟨dr,dv⟩ := model_deriv u s z D ds
  obtain ⟨wr,wv⟩ := model_deriv u s z W ws
  simp only [du, dz, mul_zero, mul_one, zero_add, yv] at dr dv
  simp only [wu, wz, mul_zero, mul_one, add_zero, yv] at wr wv
  exact field_of_seven u s z y D W du ds dz wu ws wz hz hy hr yv dr.symm dv.symm
    wr.symm wv.symm operator_0 operator_1 operator_2 operator_3 operator_4 operator_5
    witness num0 num1 num2 num3 num4 num5 cert

/-- Pull the elliptic differential back by any separable local coordinate,
for example u=w(1-w), for which its Jacobian is 1-2w. -/
theorem pulled_back_of_certificate (u s z y : K) (D W : Derivation ℤ K K)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (wu : W u≠0) (ws : W s=0) (wz : W z=0)
    (hz : z≠0) (hy : y≠0) (hr : model.r.interpret u s z ≠ 0)
    (yv : model.v.interpret u s z = y^2)
    (cert : ∀ e ∈ equations, e.interpret u s z = 0) :
    W u * (∑ i ∈ Finset.range 6, six (opEntry u s z operator_0) (opEntry u s z operator_1)
      (opEntry u s z operator_2) (opEntry u s z operator_3) (opEntry u s z operator_4)
      (opEntry u s z operator_5) i *
      D^[i] ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/base z (model.r.interpret u s z) y)) =
      W (entry u s z witness /(z^6*(model.r.interpret u s z)^5*(y^2)^4*y)) := by
  let U := (W u)⁻¹ • W
  have unity : U u = 1 := by change (W u)⁻¹*W u=1; exact inv_mul_cancel₀ wu
  have us : U s = 0 := by change (W u)⁻¹*W s=0; rw [ws, mul_zero]
  have uz : U z = 0 := by change (W u)⁻¹*W z=0; rw [wz, mul_zero]
  rw [actual_equation_of_certificate u s z y D U du ds dz unity us uz hz hy hr yv cert]
  change W u*((W u)⁻¹*W _) = W _
  rw [←mul_assoc, mul_inv_cancel₀ wu, one_mul]

end Elizalde.EllipticField
