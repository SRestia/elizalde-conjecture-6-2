import EllipticGrid
import Mathlib.Data.List.Basic

namespace Elizalde.EllipticGrid

/-- Extract one verified entry from a consecutive block of two-dimensional samples. -/
theorem check_of_block {data : SData} {s : Int} {start count width : Nat}
    (h : checkZBlock data s start count width = true) (k i : Nat)
    (lower : start ≤ k) (upper : k < start+count) (col : i < width) :
    checkAt i s k (specializeZ k data) = true := by
  unfold checkZBlock at h
  have row := List.all_eq_true.mp h (k-start) (List.mem_range.mpr (by omega))
  have hk : start+(k-start) = k := by omega
  simp only [hk] at row
  unfold checkUBlock at row
  simpa using List.all_eq_true.mp row i (List.mem_range.mpr col)

end Elizalde.EllipticGrid
