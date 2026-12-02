# Integer certificate for the elliptic component

The order-five coefficient polynomials are those of [Romechenko's proposed operator](https://github.com/lefttosolve2/open-math-agents/pull/157354). The data come from the six order blocks of [operator.json](operator.json). The original characteristic-zero Hermite calculation is described in [elliptic.md](elliptic.md).

Write $P_i=2^i N_i$, where $N_i$ is the numerator after differentiating the original differential $i$ times. With $R,V$ as in the elliptic reduction, there are seven integer polynomial identities. The first is $P_0=(1-2z)(1-4u)(u+2z+4z^2)$. The next five are

$$
 P_{i+1}=2zRV\,\partial_z P_i-
 [2(i+1)RV+2(i+1)zR_zV+(2i+1)zRV_z]P_i .
$$

If $l_i(s,z)$ is the order-$i$ operator coefficient, the seventh identity is

$$
 \sum_{i=0}^5l_iP_i(2zRV)^{5-i}
 =32RV\,\partial_u B-(160R_uV+144RV_u)B .
$$

The witness $B$ belongs to $\mathbb Z[u,s,z]$. Its degrees in $u,s,z$ are $23,34,62$; its 29,231 nonzero coefficients have at most 111 magnitude bits. The generator obtains $B$ by exact leading-coefficient subtraction without the temporary parameter multiplier used in the first Hermite verifier. The specialized tables for $P_i$ have degrees at most $2+5i,4i,3+8i$. All seven differences have degree bounds $27,38,70$ in $u,s,z$.

[EllipticGrid.lean](EllipticGrid.lean) uses integer Horner evaluation. It computes the derivative of each Horner polynomial together with its value, checks all six numerator formulas, and compares the two sides of the final identity. The finite box has $28\cdot39\cdot71=77,532$ points. Each of its 39 independently buildable parameter slices first verifies the integer specialization of the raw data and then checks groups of consecutive $z$-rows by kernel reduction. Compiled slices can be reused on restart. No native decision axiom is used.

The symbolic interpretation is separate from the numerical implementation. [EllipticIdentities.lean](EllipticIdentities.lean) relates the Boolean checker to the seven expressions. [EllipticShape.lean](EllipticShape.lean) computes nested Horner degree bounds from array lengths. [EllipticLift.lean](EllipticLift.lean) lifts the integer values of an expression to every characteristic-zero integral domain, using [three univariate root bounds](PolynomialGrid.lean). In particular the result may be instantiated over the rational function field of the parameters.

The independently buildable [specialization at mark 3](EllipticSpecialization.lean) verifies all seven identities for arbitrary $u,z$ in every such domain. [EllipticExactThree.lean](EllipticExactThree.lean) gives the actual fifth-order differential identity at this mark. Both axiom audits report only `propext`, `Classical.choice` and `Quot.sound`. [EllipticHermite.lean](EllipticHermite.lean) verifies the relative derivative of the rational primitive and the iterated numerator recurrence on $Y^2=V$. [EllipticField.lean](EllipticField.lean) evaluates the seven specific expressions in this algebraic setting, checks the derivatives of $R,V$, and concludes the rational differential identity. The generically marked conclusion is [EllipticExact.lean](EllipticExact.lean).

With Python, python-flint and the project's Lean/Mathlib available, the cold build uses the following commands in this directory:

~~~sh
python generate_elliptic_lean.py
python generate_elliptic_degrees.py
python run_elliptic_grid.py /path/to/build --jobs 2
python finish_elliptic_certificate.py /path/to/build --jobs 2
~~~

The generator writes [EllipticData.lean](EllipticData.lean). The two build drivers create intermediate slice and plane modules inside the chosen build directory. The last generated module prints the axiom dependencies of the universal theorem. The build directory should be new when the input operator, generator, Lean toolchain or Mathlib revision changes.
