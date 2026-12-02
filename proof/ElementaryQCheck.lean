import ElementaryQ

/-! Single-point kernel verification of each full polynomial identity. -/
namespace Elizalde.ElementaryQ

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem initial_cert : passed initial = true := by decide +kernel
theorem rec0_cert : passed (residual 0) = true := by decide +kernel
theorem rec1_cert : passed (residual 1) = true := by decide +kernel
theorem rec2_cert : passed (residual 2) = true := by decide +kernel
theorem rec3_cert : passed (residual 3) = true := by decide +kernel
theorem rec4_cert : passed (residual 4) = true := by decide +kernel
theorem last_cert : passed lastResidue = true := by decide +kernel

theorem last_identity {K : Type*} [CommRing K] (c x : K) :
    lastResidue.eval c x=0 := sound _ last_cert c x

end Elizalde.ElementaryQ
