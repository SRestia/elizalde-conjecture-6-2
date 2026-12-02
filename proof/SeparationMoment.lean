import OneDim
import SeparationSums

/-! Evaluate the finite wedge identity at first order in its departure weight. -/

noncomputable section
open Finset Polynomial Elizalde.OneDim
namespace Elizalde.SeparationMoment

def kernel (m k : ℕ) : Polynomial ℚ := A (m+2)*B k-A m*B (k+2)

private def jet : Polynomial ℚ →ₗ[ℚ] ℚ :=
  (Polynomial.leval 1).comp Polynomial.derivative + Polynomial.leval 1

private theorem jet_apply (p : Polynomial ℚ) : jet p = p.derivative.eval 1+p.eval 1 := rfl

private theorem jet_nat_mul (n : ℕ) (p : Polynomial ℚ) :
    jet ((n : Polynomial ℚ)*p) = n*jet p := by
  simp [jet_apply, Polynomial.derivative_mul, mul_add]

private theorem jet_odd (m j : ℕ) : jet (kernel m (2*j+1))=0 := by
  rw [jet_apply, kernel, show 2*j+1+2=2*(j+1)+1 by omega]
  simp [Polynomial.derivative_mul, B_eval_odd, B_derivative_odd]

private theorem jet_even (m j : ℕ) : jet (kernel m (2*j)) =
    (4*(B m).eval 1+2*(B (m+1)).eval 1)*(j.centralBinom :ℚ) +
      2*(A m).derivative.eval 1*(catalan j:ℚ) := by
  have ha : (A (m+2)).eval 1 = 4*(A m).eval 1 := by
    rw [A_eval, A_eval, pow_add]
    ring
  have ham := sub_eq_iff_eq_add.mp (A_derivative_two_step m)
  have hb := sub_eq_iff_eq_add.mp (B_eval_two_step_even j)
  have hbm := sub_eq_iff_eq_add.mp (B_derivative_two_step_even j)
  rw [jet_apply, kernel]
  simp only [map_sub, Polynomial.derivative_mul, eval_add, eval_sub, eval_mul]
  rw [ha, ham, hb, hbm, B_eval_even]
  ring

private theorem halve (n e : ℕ) (he : e≤1) (f : ℕ → ℕ → ℚ)
    (hodd : ∀ i j, f i (2*j+1)=0) :
    (∑ p ∈ antidiagonal (2*n+e), f p.1 p.2) =
    ∑ p ∈ antidiagonal n, f (2*p.1+e) (2*p.2) := by
  let g (p : ℕ × ℕ) := (2*p.1+e,2*p.2)
  have hg : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [g] at h₁ h₂
    congr 1 <;> omega
  have sub : (antidiagonal n).image g ⊆ antidiagonal (2*n+e) := by
    intro p h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp h
    have hh : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    dsimp [g]
    omega
  calc _ = ∑ p ∈ (antidiagonal n).image g, f p.1 p.2 := by
         symm
         apply Finset.sum_subset sub
         rintro ⟨a,b⟩ hh hn
         have hab : a+b=2*n+e := Finset.HasAntidiagonal.mem_antidiagonal.mp hh
         by_cases hb : b%2=0
         · exfalso
           apply hn
           apply Finset.mem_image.mpr
           refine ⟨(a/2,b/2), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change a/2+b/2=n; omega), ?_⟩
           dsimp [g]
           congr 1 <;> omega
         · rw [show b=2*(b/2)+1 by omega]
           exact hodd _ _
       _ = _ := Finset.sum_image (fun _ _ _ _ h => hg h)

def Identity (D : ℕ → Polynomial ℚ) : Prop :=
  ∀ n, 2*X*D (n+1) = ∑ p ∈ antidiagonal n,
    ((n.choose p.1 : ℕ) : Polynomial ℚ) * (A (p.1+2)*B p.2 - A p.1*B (p.2+2))

private theorem differentiated {D : ℕ → Polynomial ℚ} (hd : Identity D) (n : ℕ) :
    2*((D (n+1)).derivative.eval 1+2*(D (n+1)).eval 1) =
      ∑ p ∈ antidiagonal n, (n.choose p.1 : ℚ)*jet (kernel p.1 p.2) := by
  have h := congrArg jet (hd n)
  rw [map_sum] at h
  simp only [jet_nat_mul] at h
  unfold kernel
  rw [← h, jet_apply]
  simp [Polynomial.derivative_mul]
  ring

private theorem cat_frac (j : ℕ) : (catalan j:ℚ) = (j.centralBinom:ℚ)/(j+1:ℚ) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast succ_mul_catalan_eq_centralBinom j

theorem moment_odd {D : ℕ → Polynomial ℚ} (hd : Identity D) (t : ℕ) :
    (D (2*t+1)).derivative.eval 1+2*(D (2*t+1)).eval 1 =
      2*(t.centralBinom:ℚ)*((2*t+1).choose t :ℚ) := by
  have h := differentiated hd (2*t)
  have pair := halve t 0 (by decide)
    (fun i j => ((2*t).choose i :ℚ)*jet (kernel i j)) (by intro i j; simp [jet_odd])
  simp only [Nat.add_zero] at pair
  rw [pair] at h
  have weight (p : ℕ × ℕ) (hp : p ∈ antidiagonal t) :
      (((2*t).choose (2*p.1) : ℚ)*jet (kernel (2*p.1) (2*p.2))) =
       4*((((2*t).choose (2*p.1) :ℚ)*((2*p.1).choose p.1:ℚ)*
          ((2*p.2).choose p.2:ℚ)*(t+1:ℚ)/(p.2+1:ℚ))) := by
    have ht : p.1+p.2=t := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← ht, jet_even, B_eval_even, B_eval_odd, A_derivative_even, cat_frac]
    push_cast
    simp only [Nat.centralBinom_eq_two_mul_choose]
    field_simp
    ring
  rw [Finset.sum_congr rfl weight, ← Finset.mul_sum, SeparationSums.odd_sum] at h
  rw [Nat.centralBinom_eq_two_mul_choose]
  linarith

private theorem even_weight (u a b : ℕ) (hu : a+b=u) :
    (((2*u+1).choose (2*a+1):ℚ)*jet (kernel (2*a+1) (2*b))) =
    (4*(2*(u:ℚ)+1)*(u+2:ℚ)*u.centralBinom) *
      ((u.choose a :ℚ)^2/((a+1:ℚ)*(b+1:ℚ))) := by
  have hch : ((2*u+1).choose (2*a+1):ℚ)*(2*(a:ℚ)+1) =
      (2*(u:ℚ)+1)*((2*u).choose (2*a):ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (2*u) (2*a)).symm
  have hc : ((a:ℚ)+1)*(a+1).centralBinom=2*(2*(a:ℚ)+1)*a.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ a
  have hcn : (((a+1).centralBinom:ℕ):ℚ)=2*(2*(a:ℚ)+1)*a.centralBinom/(a+1:ℚ) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [mul_comm] using hc
  have hp := SeparationSums.paired_binomials a b
  rw [hu] at hp
  rw [jet_even, B_eval_odd, show 2*a+1+1=2*(a+1) by omega,
    B_eval_even, A_derivative_odd, cat_frac, hcn]
  simp only [Nat.centralBinom_eq_two_mul_choose]
  have he : (u:ℚ) = (a:ℚ)+b := by exact_mod_cast hu.symm
  field_simp
  linear_combination (norm := ring_nf)
    4*((b:ℚ)+1+a+1)*((2*b).choose b:ℚ)*((2*a).choose a:ℚ)*hch +
      4*(2*(u:ℚ)+1)*((b:ℚ)+1+a+1)*hp -
      4*(2*(u:ℚ)+1)*((2*u).choose u:ℚ)*((u.choose a:ℚ)^2)*he

theorem moment_even_succ {D : ℕ → Polynomial ℚ} (hd : Identity D) (u : ℕ) :
    (D (2*(u+1))).derivative.eval 1+2*(D (2*(u+1))).eval 1 =
      (((u+1).centralBinom :ℚ))^2 := by
  have h := differentiated hd (2*u+1)
  have pair := halve u 1 (by decide)
    (fun i j => ((2*u+1).choose i:ℚ)*jet (kernel i j)) (by intro i j; simp [jet_odd])
  rw [pair, show 2*u+1+1=2*(u+1) by omega] at h
  rw [Finset.sum_congr rfl (fun p hp => even_weight u p.1 p.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)),
    ← Finset.mul_sum, SeparationSums.even_sum] at h
  have hr : ((u:ℚ)+1)*(u+1).centralBinom = 2*(2*(u:ℚ)+1)*u.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ u
  have hc : ((2*(u+1)).choose u:ℚ)*((u:ℚ)+2) = ((u:ℚ)+1)*(u+1).centralBinom := by
    have h' := Nat.add_one_mul_choose_eq (2*u+1) u
    have h'' := Nat.choose_mul_succ_eq (2*u+1) u
    rw [show 2*u+1+1=2*(u+1) by omega] at h' h''
    rw [show 2*(u+1)-u=u+2 by omega] at h''
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast (show (2*(u+1)).choose u*(u+2)=(u+1)*(2*(u+1)).choose (u+1) by
      nlinarith only [h', h''])
  field_simp at h
  have hp : ((u:ℚ)+1)^2 ≠ 0 := by positivity
  apply (mul_right_inj' hp).mp
  linear_combination (norm := ring_nf) h/2 +
    (u+1:ℚ)*(u+1).centralBinom*hc - ((2*(u+1)).choose u:ℚ)*(u+2:ℚ)*hr

theorem moment_even {D : ℕ → Polynomial ℚ} (hd : Identity D) (t : ℕ) (ht : 1≤t) :
    (D (2*t)).derivative.eval 1+2*(D (2*t)).eval 1 = (t.centralBinom :ℚ)^2 := by
  cases t with
  | zero => omega
  | succ u => exact moment_even_succ hd u

end Elizalde.SeparationMoment
