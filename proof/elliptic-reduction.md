# A four-dimensional elliptic component for the Dyck symmetry series

This note reduces certification of the conjectured scalar differential equation to exactness of one explicit elliptic differential and annihilation of one rational function. It uses the [separated resolvent](period.md).

Put $h=2z,\ c=s-1,\ q=(1-1/s)(1-h),\ y=1-w$, and introduce

$$
 A=\sqrt{w^2-h^2},\quad B=\sqrt{y^2-h^2},\quad
 P(w)=w^2-h^2-c^2(w-1)^2,\quad Q(w)=P(y).
$$

Outside two small disjoint discs about 0 and 1, take the branches $A\sim w,\ B\sim y$ at infinity. We work initially with generic small nonzero $c,h$. The discs contain all the finite poles and both cuts, the roots of $P$ being near 0 and those of $Q$ near 1. Write $F_w=s/(A-cy)$, $r_w=(w-A)/h$, $U_{w,j}=(1+q r_w^jF_w)/(w-h)$, and define the $y$ subscripts by exchange. Use the positively oriented contour about 0 and divide integrals by $2\pi i$.

In this notation the original integrand is $I(w)=[U_{w,1}F_y-r_wF_wU_{y,0}]/s$. The exchange $w\mapsto1-w$ sends the contour about 0 into that about 1 with $dw=-dy$. Since $I(w)=O(w^{-2})$ on the exterior physical sheet, the two contour integrals sum to zero. We can replace $I$ by its symmetric part $K=(I(w)+I(y))/2$. Explicitly,

$$
 2sK=\frac{(1-r_y)F_y}{w-h}+\frac{(1-r_w)F_w}{y-h}
     +q F_wF_y(r_w-r_y)\left(\frac1{w-h}-\frac1{y-h}\right).
$$

Rationalize in the four characters of the biquadratic extension:

$$
 K=f_0(w)+f_A(w)A+f_A(y)B+f_Y(w)Y,\qquad Y=AB.
$$

We use only ordinary residues and describe their branches explicitly. The even and odd parts of $F_w$ are $scy/P$ and $sA/P$. Those of $r_wF_w$ are $s(h^2-w^2+cwy)/(hP)$ and $s(sw-c)A/(hP)$. In each even part of $U_{w,j}$ the factor $w-h$ cancels, because $F_w|_{w=h,A=0}=-1/q$ and $r_w|_{w=h,A=0}=1$. Thus $f_0$ and $f_A(y)B$ have no pole at $w=h$, and the latter has only the poles at $P=0$ inside the contour.

The character $Y$ has differential

$$
 f_Y Y\,dw=-\frac{qs^2}{2h}
       \frac{(1-2w)^2(w+h)(y+h)}{P(w)Q(w)Y}\,dw. \tag{1}
$$

At any root $r$ of $P$, take $A_0=c(r-1)$ and the exterior branch $B(r)$. This sheet makes $F_w=s\{A-c(w-1)\}/P(w)$ regular. The full $K$ is regular there for either sheet of $B$. Comparing the terms odd in $B$ therefore gives

$$
 \operatorname{Res}_{r} f_A(y)B\,dw
  =-\operatorname{Res}_{(r,A_0B(r))} f_Y Y\,dw .          \tag{2}
$$

The integrals of $f_A(w)A$ and $f_A(y)B$ about 0 have sum equal to twice the latter integral minus $\operatorname{Res}_\infty f_A(w)A\,dw$. This follows by applying the residue theorem to the exterior of both discs and using the exchange of contours. All remaining terms have rational contributions:

$$
\begin{split}
 \sum_{P(r)=0}\operatorname{Res}_{r} f_0(w)\,dw
 &=-\frac{c^2-2ch-2c+1}{2h(c-1)(c^2+1)},\\
 \operatorname{Res}_\infty f_A(w)A\,dw&=\frac1{2h(c-1)} .
\end{split}\tag{3}
$$

For a reproducible algebraic calculation of the first line, let $F_e=scy/P,\ E_e=s(h^2-w^2+cwy)/(hP)$, $U_e=(1+qF_e)/(w-h)$, $V_e=(1+qE_e)/(w-h)$. With $\ldots^{*}$ denoting $w\mapsto1-w$, form

$$
 N=\frac{PQ}{2s}(V_e F_e^*-E_e U_e^*+V_e^*F_e-E_e^*U_e).
$$

The requested sum is the coefficient of $w$ in $(NQ^{-1}\bmod P)$, divided by $1-c^2$. This follows by partial fractions in $w$. For the second line, multiplying the coefficient of $A$ in the displayed $2sK$ by $A\sim w$ gives $s/[2h(1-c^2)w]+O(w^{-2})$.

Set $u=wy$, $v=(1-2w)Y$, and let $R(u)=P(w)P(y)$, a quadratic polynomial in $u$. Then (1) is the pullback of

$$
 \omega=-\frac{qs^2}{2h}\,
 \frac{(1-4u)(u+h+h^2)}{R(u)}\frac{du}{v},\qquad
 v^2=(1-4u)\big((u+h^2)^2-h^2\big).                     \tag{4}
$$

The map to this elliptic curve has nonzero derivative at the generic $r$ used in (2), so the residues there agree with those of (4). Combining the four characters proves that the Dyck symmetry series equals

$$
 D(s,z)=R_0(s,z)+\frac1{2\pi i}\int_{\gamma}\omega
                      -2\sum_{r}\operatorname{Res}_{p_r}\omega,\qquad
 R_0=-\frac{c^2-ch-c+1}{h(c-1)(c^2+1)}.                  \tag{5}
$$

Here $\gamma$ is the projected physical contour about 0, and $p_r$ is the image of $(r,A_0B(r))$. In particular all nonrational terms are periods of the *same* elliptic form, including the small loops giving its residues.

The form (4) is odd under $v\mapsto-v$ and regular at infinity. Its only poles are the two pairs over the roots of $R$. The odd part of the first algebraic de Rham cohomology of this punctured elliptic curve has dimension four. The compact curve contributes dimension two, and the residues contribute one odd dimension per exchanged pair. The Gauss–Manin derivatives stay in this four-dimensional space. Periods and their constant linear combinations are annihilated by a common operator of order at most four over $\mathbb Q(s,z)$. The rational term in (5) increases that bound by at most one. Thus $D$ satisfies an equation of order at most five.

For the specific degree-27 candidate in [the public reduction](https://github.com/lefttosolve2/open-math-agents/pull/157354), the rational check follows from integer polynomial arithmetic. After multiplication by $2(c-1)(c^2+1)$, $R_0=(-s^2+3s-3)/z+2s-2$. Substitution in [the candidate operator](operator.json) gives zero. The [symbolic verifier](verify_elliptic_reduction.py) checks that identity together with the character projections, branch-point regularity and residue computations. The [elliptic certificate](elliptic.md) establishes exactness of the candidate applied to (4). Thus it annihilates the closed period and the small loops in (5), completing the claimed scalar equation.
