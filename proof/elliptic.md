# The elliptic part of the fifth-order equation

Let $h=2z$, $c=s-1$, $y=1-w$, $A^2=w^2-h^2$, and $B^2=y^2-h^2$. The branches in [the contour representation](period.md) have $A=w$ and $B=y$ at $z=0$. The operator $\mathcal L=\sum_{i=0}^5 a_i(s,z)\partial_z^i$ is the candidate reconstructed by the author of the platform reduction. All entries of [operator.json](operator.json) are integers: entry $[i][d][j]$ is the coefficient of $s^jz^d$ in $a_i$. In particular $[5][27][18]=3221225472$. [Candidate operator, pull request 157354](https://github.com/lefttosolve2/open-math-agents/pull/157354)

The symmetrized kernel is the half-sum of the original kernels at $w$ and $1-w$. This preserves the physical period, as shown in the companion residue calculation. Its term proportional to $AB$, including $dw$, can be written, up to a nonzero factor depending only on $s$, as

$$
\omega=\frac{(1-2z)(1-4u)(u+2z+4z^2)}{zR(u)\,Y}\,du,\qquad
u=w(1-w),\quad Y=(1-2w)AB.
$$

Indeed, put $P(w)=w^2-h^2-c^2(1-w)^2$, $F_w=s/[A+c(w-1)]$ and $r_w=(w-A)/(2z)$. In the basis $1,A$, the coefficients of $A$ in $F_w,r_wF_w$ are respectively $s/P(w)$ and $s(sw-c)/(2zP(w))$. Multiplication in the symmetrized kernel gives an $AB$ term proportional to $(1-2z)(1-2w)^2AB\,dw/[zP(w)P(y)(w-h)(y-h)]$. Use $(w+h)(y+h)=u+h+h^2$ and $du=(1-2w)dw$ to obtain $\omega$.

The two defining polynomials are $V=Y^2=(1-4u)[(u+4z^2)^2-4z^2]$ and $R=P(w)P(1-w)$. More explicitly, if $a=1-c^2,\ b=2c^2,\ e=-c^2-4z^2$, then

$$
R=a^2u^2+(ab-2ae+b^2)u+e(a+b+e).
$$

**Certificate.** $\mathcal L\omega$ has a rational primitive on $Y^2=V$ over $\mathbb Q(s,z)$. The [verification script](verify_elliptic.py) constructs it by polynomial arithmetic. To see exactly what is verified, write $\partial_z^i\omega=P_i\,du/(z^{i+1}R^{i+1}V^iY)$. The numerator $P_0$ is the numerator in the displayed formula for $\omega$. Further numerators obey

$$
P_{i+1}=zRV\,\partial_zP_i-
\big[(i+1)RV+(i+1)zR_zV+(i+\tfrac12)zRV_z\big]P_i.
$$

The common numerator is $H=\sum_{i=0}^5a_iP_i(zRV)^{5-i}$. A primitive of the form $B_0/(z^6R^5V^4Y)$ exists if

$$
H=RV\,\partial_u B_0-(5R_uV+\tfrac92RV_u)B_0 .
$$

The coefficient of $u^{k+4}$ on the right from the monomial $u^k$ is $(k-47/2)\operatorname{lc}_u(RV)$. This is nonzero for every integer $k$. Starting from the leading term of $H$, successive subtraction therefore determines every coefficient of $B_0$ down to degree zero. The script clears parameter-only denominators first, checks exact divisibility at every step, and verifies that the final polynomial remainder is zero. The constructed numerator has degree 23 in $u$. Multiplication by the parameter-only scale in this construction commutes with $\partial_u$.

For $s$ near 1 and $z$ sufficiently small and generic the contour misses all poles and branch points. It lifts to a closed path, so the integral of the exact differential vanishes. Since $u$ is independent of $z$, differentiating at fixed $w$ gives the same differentiated period. Clearing parameter denominators extends the resulting power-series identity to all formal $s$. The verification uses the entire polynomial coefficient table over $\mathbb Q$, without parameter sampling.
