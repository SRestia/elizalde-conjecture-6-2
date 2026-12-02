import PhysicalPeriod

noncomputable section
namespace Elizalde.PhysicalPeriod

open Elizalde.FormalBranch Elizalde.FormalContour Elizalde.ContourPair

variable {K : Type*} [Field K] [CharZero K]

theorem laurentCharZero (k : Type*) [Field k] [CharZero k] : CharZero (LaurentSeries k) where
  cast_injective a b h := by
    apply Nat.cast_injective (R := k)
    apply HahnSeries.C_injective (Γ := ℤ)
    simpa only [map_natCast] using h

attribute [local instance] laurentCharZero

/-- The separated equations hold in the actual series ring before taking a residue. -/
def lineR {A : Type*} [CommRing A] (t m : A) (f : ℕ → A) : ℕ → A
  | 0 => (1-m)*f 0 + 2*t*m*f 1
  | h+1 => t*(f h+f (h+2))

def planeR {A : Type*} [CommRing A] (t m : A) (f : ℕ → ℕ → A) (c d : ℕ) :=
  lineR t m (fun i => f i d) c + lineR t m (fun j => f c j) d

theorem map_lineR {A B : Type*} [CommRing A] [Field B] [CharZero B] (ι : A →+* B)
    (t m : A) (s : B) (hm : ι m = s⁻¹) (f : ℕ → A) (h : ℕ) :
    ι (lineR t m f h) = Resolvent.line (ι t) s (fun i => ι (f i)) h := by
  cases h <;> simp only [lineR, Resolvent.line, Resolvent.shift, hm, div_eq_mul_inv,
    map_add, map_sub, map_mul, map_one, map_ofNat, one_mul]

theorem map_planeR {A B : Type*} [CommRing A] [Field B] [CharZero B] (ι : A →+* B)
    (t m : A) (s : B) (hm : ι m = s⁻¹) (f : ℕ → ℕ → A) (c d : ℕ) :
    ι (planeR t m f c d) = Resolvent.plane (ι t) s (fun i j => ι (f i j)) c d := by
  simp only [planeR, Resolvent.plane, map_add, map_lineR ι t m s hm]

private theorem one_side {A D : Type*} [CommRing A] [Field D] [CharZero D]
    (e : PowerSeries A →+* D) (q y : A) (w : D) (hw : w*e (PowerSeries.C y)=1) :
    (∀ h, w*e (PowerSeries.C y*constantSource q y h) -
      Resolvent.line (e PowerSeries.X) (e (mark q)) (fun i => e (PowerSeries.C y*constantSource q y i)) h = 1) ∧
    (∀ h, w*e (PowerSeries.C y*returns q y h) -
      Resolvent.line (e PowerSeries.X) (e (mark q)) (fun i => e (PowerSeries.C y*returns q y i)) h = Resolvent.delta h) := by
  have hs := left_ne_zero_of_mul_eq_one (mark_at e q)
  have hden := congrArg e (den_mul q y)
  have hbulk := congrArg e (bulk_mul y)
  simp only [map_mul, map_one] at hden hbulk
  have hw0 := left_ne_zero_of_mul_eq_one hw
  have hD := mul_ne_zero hw0 (left_ne_zero_of_mul_eq_one hden)
  rw [den_at e q y w hw] at hD
  have hb : w*e (bulkDen y) = w-2*e PowerSeries.X := by
    simp only [bulkDen, map_sub, map_one, map_mul, map_ofNat]
    linear_combination -2*e PowerSeries.X*hw
  have hB := mul_ne_zero hw0 (left_ne_zero_of_mul_eq_one hbulk)
  rw [hb] at hB
  simp only [value_ret e q y w hw, value_constant e q y w hw]
  exact ⟨Resolvent.free_equation hs hB (root_at e y w hw) hD,
    Resolvent.ret_equation (root_at e y w hw) hD⟩

abbrev outer : PowerSeries (LaurentSeries K) →+* LaurentSeries (LaurentSeries K) :=
  HahnSeries.ofPowerSeries ℤ (LaurentSeries K)

abbrev scal : PowerSeries K →+* PowerSeries (LaurentSeries K) := PowerSeries.map HahnSeries.C

def evalSide (p : Polynomial K →+* LaurentSeries K) :=
  outer.comp (PowerSeries.map p)

private theorem side_eq (p : Polynomial K →+* LaurentSeries K) (v : LaurentSeries K)
    (hv : v*p Polynomial.X = 1) (x : K) (hp : p (Polynomial.C x) = HahnSeries.C x)
    (U F : ℕ → PowerSeries (LaurentSeries K))
    (hU : ∀ h, evalSide p (PowerSeries.C Polynomial.X * freeP x h) = outer (U h))
    (hF : ∀ h, evalSide p (PowerSeries.C Polynomial.X * retP x h) = outer (F h)) :
    (∀ h, outer (PowerSeries.C v)*outer (U h) -
      Resolvent.line (outer PowerSeries.X) (outer (scal (mark x))) (fun i => outer (U i)) h = 1) ∧
    (∀ h, outer (PowerSeries.C v)*outer (F h) -
      Resolvent.line (outer PowerSeries.X) (outer (scal (mark x))) (fun i => outer (F i)) h = Resolvent.delta h) := by
  have hv' : outer (PowerSeries.C v) * evalSide p (PowerSeries.C Polynomial.X) = 1 := by
    simp [evalSide, hv]
  have h := one_side (evalSide p) (Polynomial.C x) Polynomial.X _ hv'
  change (∀ h, _ * evalSide p (PowerSeries.C Polynomial.X * freeP x h) - _ = _) ∧
    (∀ h, _ * evalSide p (PowerSeries.C Polynomial.X * retP x h) - _ = _) at h
  have ht : evalSide p PowerSeries.X = outer PowerSeries.X := by simp [evalSide]
  have hm : evalSide p (mark (Polynomial.C x)) = outer (scal (mark x)) := by
    simp [evalSide, mark, hp, scal]
  unfold freeP at hU
  unfold retP at hF
  simpa only [freeP, retP, hU, hF, ht, hm] using h

theorem physical_equation (x : K) (c d : ℕ) :
    kernel x c d - planeR PowerSeries.X (scal (imark x)) (kernel x) c d =
      rights (retP x d) - (if c=0 then 1 else 0)*rights (freeP x d) +
      lefts (freeP x c)*(if d=0 then 1 else 0) - lefts (retP x c) := by
  let w : LaurentSeries K := HahnSeries.single 1 1
  have hc := local_coords (K := K)
  have lx : (leftHom : Polynomial K →+* LaurentSeries K) Polynomial.X = wl := by
    simp [leftHom]
  have rx : (rightHom : Polynomial K →+* LaurentSeries K) Polynomial.X = wr := by
    simp [rightHom, wr]
  have L := side_eq leftHom w (by rw [lx]; exact hc.1) x
    (by simp [leftHom]) (fun h => lefts (freeP x h)) (fun h => lefts (retP x h))
    (by intro h; simp [evalSide, lefts, lx]) (by intro h; simp [evalSide, lefts, lx])
  have R := side_eq rightHom (1-w) (by rw [rx]; exact hc.2) x
    (by simp [rightHom, HahnSeries.ofPowerSeries_C]) (fun h => rights (freeP x h))
    (fun h => rights (retP x h))
    (by intro h; simp [evalSide, rights, rx]) (by intro h; simp [evalSide, rights, rx])
  have h := Resolvent.convolution_equation (outer PowerSeries.X) (outer (scal (mark x)))
    (outer (PowerSeries.C w)) (outer (PowerSeries.C (1-w)))
    (by rw [← map_add, ← map_add]; simp)
    _ _ _ _ L.1 L.2 R.1 R.2 c d
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hm : outer (scal (imark x)) = (outer (scal (mark x)))⁻¹ :=
    imark_at (outer.comp scal) x
  have hp := map_planeR (outer (K := K)) PowerSeries.X (scal (imark x))
    (outer (scal (mark x))) hm (kernel x) c d
  change outer _ = outer _
  rw [map_sub, hp]
  simp only [kernel, map_sub, map_add, map_mul, apply_ite outer, map_one, map_zero]
  simpa only [Resolvent.delta] using h

end Elizalde.PhysicalPeriod
