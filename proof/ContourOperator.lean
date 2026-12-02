import ContourEuler
import ContourScalar
import PhysicalODE

/-! The exact fifth-order operator passes through the formal contour for
arbitrary Laurent integrands. -/
noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.Elementary Elizalde.PhysicalEuler Elizalde.EllipticData

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem integrateLaurent_operator (E : Derivation ℚ K K) (s z : LaurentSeries K)
    (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (operatorApply (fixedMark (laurentCoeffs E)) (scalarField s) (scalarField z) F) =
      operatorApply (fixedMark E) s z (integrateLaurent F) := by
  simp only [operatorApply,integrateLaurent_add,← plane_map,integrateLaurent_scalar_mul,
    integrateLaurent_fixedMark]

theorem operator_of_inner_exact (E : Derivation ℚ K K) (s z : LaurentSeries K)
    (F G : LaurentSeries (LaurentSeries K))
    (h : operatorApply (fixedMark (laurentCoeffs E)) (scalarField s) (scalarField z) F =
      innerLaurent K G) : operatorApply (fixedMark E) s z (integrateLaurent F) = 0 := by
  rw [← integrateLaurent_operator,h,integrateLaurent_inner_exact]

end Elizalde.ContourDerivation
