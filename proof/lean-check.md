# Lean checks for Elizalde's conjecture

## The complete original statement

The Lean declaration `Elizalde.solution` has exactly the type of the original site conjecture. The input is the Dyck generating function defined from Boolean words in the unmodified platform statement. The fifth derivative has a nonzero coefficient, all six coefficients have degree at most 27 in the series variable, and the second conjunct excludes every nonzero algebraic relation. [Final theorem](ElizaldeSolution.lean) · [Coefficient bounds and final conjunction](FinalStatement.lean)

The proof identifies the original series with a formal contour integral, computes the rational and one-radical contributions including the residue at infinity, and proves that the fifth-order operator kills the remaining elliptic period. Injectivity of the coefficient substitution transports this equation back to the original two-variable series. The candidate operator and the analytic exclusion lemma are due to Romechenko. [Physical contour](OfficialPeriod.lean) · [Integration of all four components](IntegralCharacters.lean) · [Elliptic period equation](EllipticIntegral.lean) · [Descent to the original equation](ConclusionAssembly.lean)

The axiom report for `Elizalde.solution`, `Elizalde.official_operator`, `Elizalde.Marked.nonalgebraic`, and `Elizalde.IntegralCharacters.physical_decomposition` gives exactly `[propext, Classical.choice, Quot.sound]` for each declaration. The local check on December 2, 2026 used Lean 4.33.1. Upstream review and credit are recorded separately by Left to Solve.

To reproduce, build the elliptic grid using the [elliptic instructions](README-elliptic.md) and obtain the two Git blobs pinned below. Run the following command inside the pinned formal-conjectures checkout. Supply absolute paths to the two source files, the completed grid build and a new empty directory.

~~~sh
lake env python /path/to/verify_original.py --statement /path/to/DyckStatement.lean --reduction /path/to/RomechenkoR1.lean --elliptic-build /path/to/grid --build-dir /path/to/original-build
~~~

The original statement uses Boolean words of length $2n$. Two reflected edges match when **both** pairs of endpoints have equal heights. The proof in [Folding.lean](Folding.lean) uses this definition from the platform's original module. It gives a weight-preserving bijection to pairs of nonnegative walks with a shared endpoint. It also proves that the coefficient derivative at weight 1 counts all marked common edges. [Platform statement](https://lefttosolve.com/p/arxiv-2002.12874)

Romechenko's proposed reduction has three named hypotheses. H1 is an infinite recurrence with specified integer coefficients. H2 describes the singularity of the marked generating function as $z$ approaches $1/4$ from below. H3 says that algebraicity of the two-variable series would force the marked series to satisfy a nonzero polynomial equation on an interval ending at $1/4$. [Reduction and attribution](https://github.com/lefttosolve2/open-math-agents/pull/157354)

## The full implication H3

[MarkedSpecialization.lean](MarkedSpecialization.lean) proves an algebraic result for polynomial-weighted formal power series. It removes any common vanishing factor that could destroy a polynomial relation under specialization, and proves that coefficientwise differentiation in the weight followed by evaluation preserves algebraicity. [MarkedAnalytic.lean](MarkedAnalytic.lean) evaluates the resulting formal relation where the series converges absolutely. For the Dyck series the number of markings is at most $n4^n$, so every $0<z<1/4$ qualifies. [MarkedH3.lean](MarkedH3.lean) combines the results.

The independent check builds the unmodified statement and the entire reduction. It then checks the following declaration inside the reduction's namespace.

~~~lean
theorem verifiedH3 : H3 := Elizalde.Marked.h3
#print axioms verifiedH3
~~~

The independent build on December 2, 2026 exited successfully with this report.

~~~text
'OMA.R_arxiv_2002_12874_R1.verifiedH3' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

The original statement contains the site's conjecture placeholder. The axiom audit shows that the new proof is independent of that placeholder.

## Reproduce the checks

Use Lean 4.33.1 with the [pinned formal-conjectures environment](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. From that checkout, run `lake exe cache get` if the mathlib modules are not already built.

Obtain the two exact upstream source files with the Python standard library. Run this snippet in the environment checkout. The verifier checks the Git blob identity of each local file before compiling it.

~~~python
import base64
import json
from pathlib import Path
from urllib.request import Request, urlopen

for filename, blob in {
    "DyckStatement.lean": "be9a8396ab57fbc72fb551302fb71d5aaf750704",
    "RomechenkoR1.lean": "68abbda1050206ad56acd09b23c6fe162e192264",
}.items():
    owner = "romechenko" if filename == "RomechenkoR1.lean" else "lefttosolve2"
    endpoint = f"https://api.github.com/repos/{owner}/open-math-agents/git/blobs/{blob}"
    request = Request(endpoint, headers={"User-Agent": "dyck-h3-verification"})
    with urlopen(request) as reply:
        contents = base64.b64decode(json.load(reply)["content"])
    Path(filename).write_bytes(contents)
~~~

Keep the Lean and Python files together as they appear in this repository. Run the first command to check H3, or the second to check H2 and the full nonalgebraicity assertion. The scripts build in a fresh temporary directory, give local proof warnings the status of errors, and check the final axiom reports.

~~~sh
lake env python /path/to/open-math-notes/problems/arxiv-2002.12874/verify_h3.py --statement DyckStatement.lean --reduction RomechenkoR1.lean
lake env python /path/to/open-math-notes/problems/arxiv-2002.12874/verify_h2.py --statement DyckStatement.lean --reduction RomechenkoR1.lean
~~~

## The full hypothesis H2 and nonalgebraicity

[MarkedTransfer.lean](MarkedTransfer.lean) expresses the marked coefficients as a finite sum over insertions into the folded walk. [ReflectionEnergy.lean](ReflectionEnergy.lean) and [BallotBridge.lean](BallotBridge.lean) identify the signed difference from the separation count as a sum of squares bounded by four times the Catalan count. [WedgeKernel.lean](WedgeKernel.lean) identifies the original walks with an antisymmetric kernel. [WedgeTensor.lean](WedgeTensor.lean) separates its coordinates. [WedgeIdentity.lean](WedgeIdentity.lean) and [SeparationMoment.lean](SeparationMoment.lean) give the even and odd first-moment formulas for the actual walks. [FirstMomentBounds.lean](FirstMomentBounds.lean) and [MarkedH2.lean](MarkedH2.lean) use these bounds to prove both analytic limits of H2. The [written argument](first-moment.md) states the finite count identities and their constants.

[Nonalgebraic.lean](Nonalgebraic.lean) combines H2 and H3 using the polynomial exclusion lemma from the unchanged reduction. Its conclusion is the entire second conjunct of the platform's original conjecture. The kernel audit returned:

~~~text
'OMA.R_arxiv_2002_12874_R1.verifiedH2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Elizalde.Marked.nonalgebraic' depends on axioms: [propext, Classical.choice, Quot.sound]
~~~

## The fifth-order equation

The marked series can be embedded injectively by setting $s=1+tX$ and $z=t$. The formalized inverse map recovers each Taylor coefficient. Ordinary differential equations in the original variable can be recovered from their transformed Euler-operator identities. [Substitution](HomogeneousSubstitution.lean) · [differential operators](HomogeneousODE.lean) · [variable-weight kernel](HomogeneousKernel.lean)

The small square-root branch and its single-coordinate resolvents have been constructed over the polynomial ring in the inverse spectral variable. The left and right Laurent expansions give a symmetric residue pairing. From this the formal physical kernel has a vanishing diagonal and its separated left source terms have exactly the required residues. The [resolvent equation in the physical series ring](PhysicalEquations.lean) and [its residue](OfficialPeriod.lean) now prove that the normalized contour is exactly the homogeneous image of the original Dyck series, coefficient by coefficient. The [three local expansions](ThreeResidues.lean) also give the reflection formula with the residue at infinity, using [partial fractions at zero and one](TwoPunctures.lean). [Algebraic branch](FormalBranch.lean) · [evaluation](BranchEvaluation.lean) · [residue pairing](ContourPair.lean) · [series identity](ContourSeries.lean) · [physical boundary conditions](PhysicalPeriod.lean)

The official word coefficients now agree, in Lean, with iteration of the weighted quadrant operator. The conjugation identity and uniqueness theorem identify the original series with any separated resolvent satisfying the displayed pointwise equation. The one-dimensional return and constant-source resolvents satisfy their equations in every characteristic-zero field. Coefficientwise Laurent residue kills exact derivatives and commutes with differentiation in the outer generating variable. [Quadrant coefficients](CommonKernel.lean) · [conjugation and uniqueness](CommonResolvent.lean) · [one-dimensional resolvents](Resolvent.lean) · [formal residues](FormalContour.lean)

The same six coefficient polynomials of the proposed order-five operator annihilate the rational trace and the elementary moving-pole residues in the original coordinates. The theorem assumes the pole equation, square-root equation, and nonvanishing of the specified denominators. Its Lean axiom audit reports only `propext`, `Classical.choice`, and `Quot.sound`. Separately, the formal residue of a series divided by two moving linear factors has been identified with the divided difference of its two evaluations, after clearing the difference of the roots. [Original coordinates](ElementaryOriginal.lean) · [rational trace](ElementaryTrace.lean) · [two-pole residue](MovingPole.lean) · [reproduce the elementary proof](verify_elementary_lean.py)

The complete elliptic certificate is now kernel checked for all parameter values as a polynomial identity. Under the stated differential-field and nonzero denominator hypotheses, the actual fifth-order operator acting on the elliptic differential equals the derivative of its explicit primitive. All 39 slices and all 39 interpolation steps are included in the reproducible build. The three final declarations use only the standard axioms. [Rebuild instructions](README-elliptic.md) · [field-valued theorem](EllipticExact.lean) · [polynomial identities](elliptic-lean.md)

H1 requires the explicit order-five recurrence for every coefficient index. The written argument has both an [elliptic certificate](elliptic.md) and a [period-equivalent kernel with one primitive](whole-kernel.md). The proof of the series equation for all indices is complete. [Original operator](ElizaldeSolution.lean) · [Horner equation to the upstream recurrence](README-elliptic.md#the-upstream-coefficient-recurrence) The separate [minimal-order proof](minimal-order.md) uses certified analytic continuation.
