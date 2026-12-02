import CommonKernel
import Resolvent

/-! Change of scalars and separation of the common-edge quadrant operator. -/

noncomputable section
namespace Elizalde.CommonKernel

open OMA.S_arxiv_2002_12874

def boundaryFactor {R : Type*} [One R] (s : R) : ℕ → R
  | 0 => s
  | _+1 => 1

def lineStep {R : Type*} [Semiring R] (f : ℕ → R) : ℕ → R
  | 0 => 2 * f 1
  | h+1 => f h + f (h+2)

def weightedH {R : Type*} [Semiring R] (s : R) (f : ℕ → ℕ → R) (c d : ℕ) : R :=
  boundaryFactor s d * lineStep (fun u => f u d) c +
  boundaryFactor s c * lineStep (fun v => f c v) d

def terminal {R : Type*} [Ring R] (c d : ℕ) : R :=
  (if d=0 then 1 else 0) - (if c=0 then 1 else 0)

theorem map_weightedH {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : R)
    (f : ℕ → ℕ → R) (c d : ℕ) :
    φ (weightedH s f c d) = weightedH (φ s) (fun i j => φ (f i j)) c d := by
  cases c <;> cases d <;> simp [weightedH, boundaryFactor, lineStep, two_mul]

theorem map_terminal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c d : ℕ) :
    φ (terminal c d) = terminal c d := by cases c <;> cases d <;> simp [terminal]

theorem map_H {R : Type*} [CommRing R] (φ : Weight →+* R) (f : ℕ → ℕ → Weight) (c d : ℕ) :
    φ (H f c d) = weightedH (φ Polynomial.X) (fun u v => φ (f u v)) c d := by
  cases c <;> cases d <;> simp [H, T, V, weightedH, boundaryFactor, lineStep, two_mul]

theorem map_kernel {R : Type*} [CommRing R] (φ : Weight →+* R) (n c d : ℕ) :
    φ (kernel n c d) = (weightedH (φ Polynomial.X))^[n] terminal c d := by
  induction n generalizing c d with
  | zero =>
    cases c <;> cases d <;> simp [kernel, base, terminal]
  | succ n ih =>
    simp only [kernel, Function.iterate_succ_apply']
    change φ (H (kernel n) c d) = _
    rw [map_H]
    congr 1
    exact funext fun i => funext fun j => ih i j

/-- Multiply the quadrant equation by V-inverse in each variable.
Antisymmetry supplies the vanishing origin value needed at the corner. -/
theorem conjugacy {K : Type*} [Field K] [CharZero K] (z s : K) (hs : s ≠ 0)
    (f : ℕ → ℕ → K) (h00 : f 0 0 = 0) (c d : ℕ) :
    boundaryFactor s⁻¹ c * boundaryFactor s⁻¹ d * (f c d - z*weightedH s f c d) =
      f c d - Resolvent.plane z s f c d := by
  cases c <;> cases d <;> simp [weightedH, boundaryFactor, lineStep, Resolvent.plane,
    Resolvent.line, Resolvent.shift, h00] <;> field_simp <;> ring

theorem terminal_factor {K : Type*} [Field K] (s : K) (c d : ℕ) :
    boundaryFactor s⁻¹ c * boundaryFactor s⁻¹ d * terminal c d =
      s⁻¹ * terminal c d := by
  cases c <;> cases d <;> simp [boundaryFactor, terminal]

/-- Conversely, a solution of the separated equation with vanishing corner
recovers the original quadrant equation. -/
theorem of_separated {K : Type*} [Field K] [CharZero K] (z s : K) (hs : s ≠ 0)
    (f : ℕ → ℕ → K) (h00 : f 0 0 = 0)
    (heq : ∀ c d, f c d - Resolvent.plane z s f c d = s⁻¹ * terminal c d)
    (c d : ℕ) : f c d = terminal c d + z*weightedH s f c d := by
  have hf (j : ℕ) : boundaryFactor s⁻¹ j ≠ 0 := by cases j <;> simp [boundaryFactor, hs]
  have hh := (conjugacy z s hs f h00 c d).trans (heq c d)
  rw [← terminal_factor s c d] at hh
  have he := (mul_right_inj' (mul_ne_zero (hf c) (hf d))).mp hh
  linear_combination he

section Series

variable {R : Type*} [CommRing R]

def quadrantSeries (s : R) (c d : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun n => (weightedH s)^[n] terminal c d)

theorem coeff_weightedH (s : R) (f : ℕ → ℕ → PowerSeries R) (n c d : ℕ) :
    PowerSeries.coeff n (weightedH (PowerSeries.C s) f c d) =
      weightedH s (fun i j => PowerSeries.coeff n (f i j)) c d := by
  cases c <;> cases d <;>
    simp [weightedH, boundaryFactor, lineStep, PowerSeries.coeff_C_mul, two_mul]

theorem quadrantSeries_equation (s : R) (c d : ℕ) :
    quadrantSeries s c d = PowerSeries.C (terminal c d) +
      PowerSeries.X * weightedH (PowerSeries.C s) (quadrantSeries s) c d := by
  apply PowerSeries.ext
  rintro (_ | n)
  · simp [quadrantSeries]
  · simp only [quadrantSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
      Nat.succ_ne_zero, if_false, zero_add, PowerSeries.coeff_succ_X_mul,
      coeff_weightedH, Function.iterate_succ_apply']

/-- The formal quadrant equation determines all coefficients in increasing
order, without any boundedness assumption on the array of power series. -/
theorem quadrantSeries_unique (s : R) (f : ℕ → ℕ → PowerSeries R)
    (heq : ∀ c d, f c d = PowerSeries.C (terminal c d) +
      PowerSeries.X * weightedH (PowerSeries.C s) f c d) :
    f = quadrantSeries s := by
  have hc (n : ℕ) (c d : ℕ) : PowerSeries.coeff n (f c d) =
      (weightedH s)^[n] terminal c d := by
    induction n generalizing c d with
    | zero =>
      have h := congrArg (PowerSeries.coeff 0) (heq c d)
      simpa using h
    | succ n ih =>
      have h := congrArg (PowerSeries.coeff (n+1)) (heq c d)
      simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_add,
        PowerSeries.coeff_succ_X_mul, coeff_weightedH] at h
      rw [h, Function.iterate_succ_apply']
      congr 1
      exact funext fun i => funext fun j => ih i j
  funext c d
  apply PowerSeries.ext
  intro n
  simpa only [quadrantSeries, PowerSeries.coeff_mk] using hc n c d

theorem official_series_origin (φ : Weight →+* R) :
    PowerSeries.map φ dyckSeries = quadrantSeries (φ Polynomial.X) 1 0 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coeff_eq_quadrant]
  simpa only [quadrantSeries, PowerSeries.coeff_mk, kernel] using map_kernel φ n 1 0

theorem official_series_corner (φ : Weight →+* R) :
    quadrantSeries (φ Polynomial.X) 0 0 = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [quadrantSeries, PowerSeries.coeff_mk, map_zero]
  rw [← map_kernel φ n 0 0, kernel_diag, map_zero]

/-- A separated resolvent identity in any field containing the power series
determines the complete series. The embedding can be the Laurent-series map. -/
theorem recognize_separated {K : Type*} [Field K] [CharZero K]
    (s : R) (ι : PowerSeries R →+* K) (hinj : Function.Injective ι)
    (hs : ι (PowerSeries.C s) ≠ 0) (f : ℕ → ℕ → PowerSeries R)
    (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) -
      Resolvent.plane (ι PowerSeries.X) (ι (PowerSeries.C s)) (fun i j => ι (f i j)) c d =
        (ι (PowerSeries.C s))⁻¹ * terminal c d) :
    f = quadrantSeries s := by
  apply quadrantSeries_unique
  intro c d
  apply hinj
  rw [map_add, map_mul, map_weightedH]
  have hbase := map_terminal (ι.comp PowerSeries.C) c d
  change ι (PowerSeries.C (terminal c d)) = terminal c d at hbase
  rw [hbase]
  apply of_separated _ _ hs (fun i j => ι (f i j)) _ heq
  simp [h00]

theorem official_eq_of_separated {K : Type*} [Field K] [CharZero K]
    (φ : Weight →+* R) (ι : PowerSeries R →+* K) (hinj : Function.Injective ι)
    (hs : ι (PowerSeries.C (φ Polynomial.X)) ≠ 0) (f : ℕ → ℕ → PowerSeries R)
    (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) - Resolvent.plane (ι PowerSeries.X)
      (ι (PowerSeries.C (φ Polynomial.X))) (fun i j => ι (f i j)) c d =
      (ι (PowerSeries.C (φ Polynomial.X)))⁻¹ * terminal c d) :
    PowerSeries.map φ dyckSeries = f 1 0 := by
  rw [recognize_separated _ ι hinj hs f h00 heq, official_series_origin]

end Series

end Elizalde.CommonKernel
