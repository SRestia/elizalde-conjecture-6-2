import CommonResolvent
import HomogeneousSubstitution

/-! The common-edge resolvent at a power-series valued marking. This includes
the specialization s=1+tX even though the marking depends on time t. -/

noncomputable section
namespace Elizalde.CommonKernel

open OMA.S_arxiv_2002_12874 Elizalde.Homogeneous

variable {R : Type*} [CommRing R]

private theorem weightedH_sub {A : Type*} [CommRing A] (s : A) (f g : ℕ → ℕ → A) (c d : ℕ) :
    weightedH s (fun i j => f i j - g i j) c d = weightedH s f c d - weightedH s g c d := by
  cases c <;> cases d <;> simp only [weightedH, boundaryFactor, lineStep] <;> ring

private theorem weightedH_dvd {A : Type*} [CommRing A] (s a : A) (f : ℕ → ℕ → A)
    (ha : ∀ i j, a ∣ f i j) (c d : ℕ) : a ∣ weightedH s f c d := by
  have step (g : ℕ → A) (hg : ∀ i, a ∣ g i) (b : ℕ) : a ∣ lineStep g b := by
    cases b with
    | zero => exact dvd_mul_of_dvd_right (hg 1) 2
    | succ b => exact dvd_add (hg b) (hg (b+2))
  exact dvd_add (dvd_mul_of_dvd_right (step _ (fun i => ha i d) c) _)
    (dvd_mul_of_dvd_right (step _ (fun j => ha c j) d) _)

/-- Uniqueness of the formal quadrant equation with an arbitrary series as
boundary weight. Every difference is divisible by all powers of time. -/
theorem variable_weight_unique (s : PowerSeries R) (b f g : ℕ → ℕ → PowerSeries R)
    (hf : ∀ c d, f c d = b c d + PowerSeries.X * weightedH s f c d)
    (hg : ∀ c d, g c d = b c d + PowerSeries.X * weightedH s g c d) : f = g := by
  let diff := fun c d => f c d - g c d
  have hstep (c d : ℕ) : diff c d = PowerSeries.X * weightedH s diff c d := by
    change f c d - g c d = _
    rw [hf c d, hg c d]
    dsimp only [diff]
    rw [weightedH_sub]
    ring
  have hd (k c d : ℕ) : (PowerSeries.X : PowerSeries R)^k ∣ diff c d := by
    induction k generalizing c d with
    | zero => simp
    | succ k ih =>
      rw [hstep, pow_succ']
      exact mul_dvd_mul_left _ (weightedH_dvd s _ diff ih c d)
  funext c d
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  simpa [diff] using (PowerSeries.X_pow_dvd_iff.mp (hd (n+1) c d) n (by omega))

/-- A time-preserving ring map can send the original constant marking to
any time-dependent series. A solution of that specialized recurrence gives
the mapped official generating function. -/
theorem official_mapped_eq (χ : PowerSeries Weight →+* PowerSeries R)
    (hx : χ PowerSeries.X = PowerSeries.X) (s : PowerSeries R)
    (hs : χ (PowerSeries.C Polynomial.X) = s) (f : ℕ → ℕ → PowerSeries R)
    (heq : ∀ c d, f c d = PowerSeries.C (terminal c d) + PowerSeries.X * weightedH s f c d) :
    χ dyckSeries = f 1 0 := by
  let g := fun c d => χ (quadrantSeries (Polynomial.X : Weight) c d)
  have hg (c d : ℕ) : g c d = PowerSeries.C (terminal c d) + PowerSeries.X * weightedH s g c d := by
    change χ (quadrantSeries _ c d) = _
    rw [quadrantSeries_equation, map_add, map_mul, hx, map_weightedH, hs]
    have hbase := map_terminal (χ.comp PowerSeries.C) c d
    have hbase' := map_terminal (PowerSeries.C : R →+* PowerSeries R) c d
    exact congrArg (fun a => a+_) (hbase.trans hbase'.symm)
  have hh := congrFun (congrFun (variable_weight_unique _ _ _ _ hg heq) 1) 0
  have ho : dyckSeries = quadrantSeries (Polynomial.X : Weight) 1 0 := by
    simpa using (official_series_origin (RingHom.id Weight))
  rw [ho]
  exact hh

/-- A single separated equation in a containing field suffices, including
for the nonconstant weight 1+tX. -/
theorem official_mapped_eq_of_separated {K : Type*} [Field K] [CharZero K]
    (χ : PowerSeries Weight →+* PowerSeries R) (hx : χ PowerSeries.X = PowerSeries.X)
    (s : PowerSeries R) (hsχ : χ (PowerSeries.C Polynomial.X) = s)
    (ι : PowerSeries R →+* K) (hinj : Function.Injective ι) (hs : ι s ≠ 0)
    (f : ℕ → ℕ → PowerSeries R) (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) - Resolvent.plane (ι PowerSeries.X) (ι s)
      (fun i j => ι (f i j)) c d = (ι s)⁻¹ * terminal c d) :
    χ dyckSeries = f 1 0 := by
  apply official_mapped_eq χ hx s hsχ
  intro c d
  apply hinj
  rw [map_add, map_mul, map_weightedH]
  have hbase := map_terminal (ι.comp PowerSeries.C) c d
  change ι (PowerSeries.C (terminal c d)) = terminal c d at hbase
  rw [hbase]
  apply of_separated _ _ hs (fun i j => ι (f i j)) _ heq
  simp [h00]

/-- Homogeneous substitution followed by extending the coefficients, for
example from rational polynomials in X to rational functions in X. -/
def homogeneousMap (η : Weight →+* R) : PowerSeries Weight →+* PowerSeries R :=
  (PowerSeries.map η).comp substituteHom

def homogeneousMark (η : Weight →+* R) : PowerSeries R :=
  1 + PowerSeries.X * PowerSeries.C (η Polynomial.X)

theorem homogeneousMap_injective (η : Weight →+* R) (hη : Function.Injective η) :
    Function.Injective (homogeneousMap η) :=
  (PowerSeries.map_injective _ hη).comp substitute_injective

theorem homogeneousMap_time (η : Weight →+* R) :
    homogeneousMap η PowerSeries.X = PowerSeries.X := by
  change PowerSeries.map η (substitute PowerSeries.X) = _
  rw [substitute_X, PowerSeries.map_X]

theorem homogeneousMap_mark (η : Weight →+* R) :
    homogeneousMap η (PowerSeries.C Polynomial.X) = homogeneousMark η := by
  change PowerSeries.map η (substitute (PowerSeries.C Polynomial.X)) = _
  simp only [substitute_C, weightEval_X, map_add, map_one, map_mul, PowerSeries.map_X,
    PowerSeries.map_C, homogeneousMark]

theorem homogeneous_eq_of_separated {K : Type*} [Field K] [CharZero K]
    (η : Weight →+* R) (ι : PowerSeries R →+* K) (hinj : Function.Injective ι)
    (hs : ι (homogeneousMark η) ≠ 0)
    (f : ℕ → ℕ → PowerSeries R) (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) - Resolvent.plane (ι PowerSeries.X) (ι (homogeneousMark η))
      (fun i j => ι (f i j)) c d = (ι (homogeneousMark η))⁻¹ * terminal c d) :
    homogeneousMap η dyckSeries = f 1 0 :=
  official_mapped_eq_of_separated _ (homogeneousMap_time η) _ (homogeneousMap_mark η)
    ι hinj hs f h00 heq

end Elizalde.CommonKernel
