import RawBranchBridge

noncomputable section
namespace Elizalde.RawBranchBridge
open Elizalde.PhysicalPoles Elizalde.PhysicalPeriod Elizalde.MovingPole
open PowerSeries HahnSeries

/-- The quadratic pole polynomial retains its leading term in the physical chart. -/
theorem physical_lead_nonzero {K : Type*} [Field K] (q : K) : 1-(cF q)^2≠0 := by
  have hc : cF (-q) = -cF q := by simp [cF,weight,scalar]
  have hp := (basic_nonzero q).2.2.2.2.2.2
  have hm := (basic_nonzero (-q)).2.2.2.2.2.2
  rw [hc] at hm
  rw [show 1-(cF q)^2=(-cF q+1)*(cF q+1) by ring]
  exact mul_ne_zero hm hp

end Elizalde.RawBranchBridge
