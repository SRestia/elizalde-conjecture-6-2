import RawElementary
import OfficialPeriod
import EllipticIntegral
import FinalStatement

noncomputable section
namespace Elizalde
open OMA.S_arxiv_2002_12874 PhysicalPeriod PhysicalPoles PhysicalEuler
open FormalContour RawBranchBridge RawCharacters EllipticIntegral FormalBranch
open HahnSeries

local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance : Algebra ℚ (LaurentSeries DirectionField) := HahnSeries.powerSeriesAlgebra ℤ DirectionField
local instance : CharZero (LaurentSeries DirectionField) :=
  charZero_of_injective_ringHom (algebraMap ℚ (LaurentSeries DirectionField)).injective

private theorem evaluated_residue (y : DirectionField) :
    RawLocal.physicalQ direction y = PhysicalPoles.residue embedding direction y := by
  unfold RawLocal.physicalQ PhysicalPoles.residue
  exact mul_comm _ _

theorem operator_of_decomposition
    (hd : ofPowerSeries ℤ DirectionField (imark direction * integrate (kernel direction 1 0)) =
      Elementary.rationalTrace (ofPowerSeries ℤ DirectionField (weight direction)+1)
        (ofPowerSeries ℤ DirectionField PowerSeries.X) +
        (RawLocal.physicalQ direction eigenvalue + RawLocal.physicalQ direction (-eigenvalue))/2 +
        ContourDerivation.integrateLaurent
          (mixedValue (cF direction) (2*zF) wF aF bF / (4*zF))) :
    originalOperator dyckSeries = 0 := by
  apply equation_of_period
  have hx : directionMap Polynomial.X = direction := Polynomial.aeval_X _
  have hp := official_period directionMap
  rw [hx] at hp
  change embedding (CommonKernel.homogeneousMap directionMap dyckSeries) = _
  rw [hp]
  rw [evaluated_residue, evaluated_residue] at hd
  exact hd

end Elizalde
