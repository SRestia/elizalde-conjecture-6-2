import PackedJetHorner

/-! Exact interpretation of the compact six-row accumulator in an arbitrary
characteristic-zero differential field. -/
noncomputable section
namespace Elizalde.PackedHermite
open Elizalde.EllipticHermite

variable {K : Type} [Field K] [CharZero K]

private theorem common_denominator (D : Derivation ℤ K K) (p op : Nat → K) (z r y : K)
    (dz : D z=1) (hz : z≠0) (hr : r≠0) (hy : y≠0)
    (recurrence : ∀ n<5, p (n+1)=factor z r y*D (p n)-drift D n z r y*p n) :
    (∑ i ∈ Finset.range 6, op i*D^[i] (p 0/base z r y)) =
      (∑ i ∈ Finset.range 6, op i*p i*factor z r y^(5-i))/(factor z r y^5*base z r y) := by
  have hf : factor z r y≠0 := by simp [factor,hz,hr,hy]
  have hb : base z r y≠0 := by simp [base,hz,hr,hy]
  conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have le : i≤5 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [derivatives_of_recurrence D p z r y hz hr hy dz recurrence i le]
  have hp : factor z r y^5=factor z r y^i*factor z r y^(5-i) := by
    rw [←pow_add,Nat.add_sub_of_le le]
  rw [hp,← div_eq_mul_inv]
  field_simp

/-- The original six operator rows acting on the original elliptic integrand
give the *actual* polynomial accumulated by the integer certificate. -/
theorem build_semantics (D : Derivation ℤ K K) (u s z y : K) (f : Nat → Block)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (hz : z≠0) (hr : curveR u s z≠0)
    (hy : y≠0) (hy2 : y^2=curveV u z) :
    (∑ i ∈ Finset.range 6, opValue s z (f i)*
      D^[i] ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*curveR u s z*y))) =
      atU u (build scalar s z (sixBlocks f)).h /
        (32*z^6*(curveR u s z)^6*(curveV u z)^5*y) := by
  let _ : Differential K := ⟨D⟩
  let p := numValue u s z
  let r := curveR u s z
  have hrec (i : Nat) (hi : i<5) : p (i+1)=factor z r y*D (p i)-drift D i z r y*p i :=
    num_recurrence u s z y du ds dz hy2 i hi
  have he := common_denominator D p (fun i => opValue s z (f i)) z r y dz hz hr hy hrec
  have h0 : p 0=(1-2*z)*(1-4*u)*(u+2*z+4*z^2) := base_numerator u s z
  rw [h0] at he
  have hj := (base_values u s z du ds dz).2.2.1
  rw [r_head,v_head,←hy2] at hj
  have hq : headAt u (jetQ (initial scalar s z)) = factor z r y := hj
  have hh := build_head u s z f
  dsimp only at hh
  rw [hq] at hh
  change atU u (build scalar s z (sixBlocks f)).h =
    ∑ i ∈ Finset.range 6, opValue s z (f i)*p i*factor z r y^(5-i) at hh
  rw [← hh] at he
  have hden : factor z r y^5 * base z r y = 32*z^6*r^6*(curveV u z)^5*y := by
    rw [←hy2]
    unfold factor base
    ring
  rw [hden] at he
  exact he

end Elizalde.PackedHermite
