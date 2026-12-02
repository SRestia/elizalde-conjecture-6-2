import VerifiedH1Interface
import PhysicalODE

namespace OMA.R_arxiv_2002_12874_R1
open OMA.S_arxiv_2002_12874 Elizalde.PhysicalEuler

/-- The original coefficientwise reduction follows from the series equation
checked in the homogeneous coordinates. The operators are definitionally equal. -/
theorem h1_of_originalOperator (h : originalOperator dyckSeries = 0) : H1 :=
  h1_of_verifiedHornerOperator h

end OMA.R_arxiv_2002_12874_R1
#print axioms OMA.R_arxiv_2002_12874_R1.h1_of_originalOperator
