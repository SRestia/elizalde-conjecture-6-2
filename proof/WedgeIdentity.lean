import WedgeKernel
import WedgeTensor
import SeparationMoment

/-! The tensor evaluation is the finite moment identity for the separating
steps of the original folded walks. -/

namespace Elizalde.Wedge

private theorem planes_eq : planes = WedgeTensor.planes := by
  have hs : axis = OneDim.step := by funext f k; cases k <;> rfl
  funext f c d
  simp only [planes, WedgeTensor.planes, hs]

theorem separationIdentity : SeparationMoment.Identity (fun n => walks n (0,0)) := by
  intro n
  dsimp only
  rw [← kernel_origin (n+1)]
  simpa only [kernel, planes_eq, show base = WedgeTensor.base from rfl] using
    WedgeTensor.departure_identity n

end Elizalde.Wedge
