import PhysicalEquations
import HomogeneousKernel

noncomputable section
namespace Elizalde.PhysicalPeriod

open Elizalde.FormalBranch Elizalde.FormalContour Elizalde.ContourPair
open Elizalde.CommonKernel
open OMA.S_arxiv_2002_12874

attribute [local instance] laurentCharZero

variable {K : Type*} [Field K]

private theorem int_add (f g : PowerSeries (LaurentSeries K)) :
    integrate (f+g) = integrate f + integrate g := by
  ext n
  simp [integrate]

private theorem int_zero : integrate (0 : PowerSeries (LaurentSeries K)) = 0 := by
  ext n
  simp [integrate]

private theorem int_line (t m : PowerSeries K) (f : ℕ → PowerSeries (LaurentSeries K)) (h : ℕ) :
    integrate (lineR (scal t) (scal m) f h) = lineR t m (fun i => integrate (f i)) h := by
  cases h with
  | zero =>
    simp only [lineR, int_add]
    rw [show (1-scal m) = scal (1-m) by simp,
      show 2*scal t*scal m = scal (2*t*m) by simp only [map_mul, map_ofNat],
      integrate_scalar_mul, integrate_scalar_mul]
  | succ h => simp only [lineR, integrate_scalar_mul, int_add]

private theorem int_plane (t m : PowerSeries K) (f : ℕ → ℕ → PowerSeries (LaurentSeries K)) (c d : ℕ) :
    integrate (planeR (scal t) (scal m) f c d) =
      planeR t m (fun i j => integrate (f i j)) c d := by
  simp only [planeR, int_add, int_line]

variable [CharZero K]

theorem residue_equation (x : K) (c d : ℕ) :
    integrate (kernel x c d) - planeR PowerSeries.X (imark x)
      (fun i j => integrate (kernel x i j)) c d = terminal c d := by
  have he := congrArg integrate (physical_equation x c d)
  rw [integrate_sub, ← PowerSeries.map_X HahnSeries.C, int_plane] at he
  cases c <;> cases d <;>
    simpa only [terminal, if_true, Nat.succ_ne_zero, if_false, zero_mul, mul_zero,
      one_mul, mul_one, int_add, integrate_sub, integrate_rights, left_free, left_ret,
      sub_zero, zero_sub, add_zero, zero_add, sub_self, int_zero] using he

private theorem plane_scale {A : Type*} [CommRing A] (t m a : A) (f : ℕ → ℕ → A) (c d : ℕ) :
    planeR t m (fun i j => a*f i j) c d = a*planeR t m f c d := by
  cases c <;> cases d <;> simp only [planeR, lineR] <;> ring

/-- Coefficientwise identification of the physical period with the official Dyck series. -/
theorem official_period (η : Weight →+* K) :
    homogeneousMap η OMA.S_arxiv_2002_12874.dyckSeries =
      imark (η Polynomial.X) * integrate (kernel (η Polynomial.X) 1 0) := by
  let x := η Polynomial.X
  let ι := HahnSeries.ofPowerSeries ℤ K
  have hu := mark_at ι x
  have hs := left_ne_zero_of_mul_eq_one hu
  have hm := imark_at ι x
  apply homogeneous_eq_of_separated η ι HahnSeries.ofPowerSeries_injective hs
    (fun i j => imark x * integrate (kernel x i j)) (by simp [physical_diagonal])
  intro c d
  change _ - Resolvent.plane _ (ι (mark x)) _ _ _ = _
  rw [← map_planeR ι PowerSeries.X (imark x) _ hm, ← map_sub, plane_scale,
    ← mul_sub, residue_equation, map_mul, hm, map_terminal]
  rfl

end Elizalde.PhysicalPeriod
