# A single primitive for a period-equivalent Dyck symmetry kernel

The fifth-order operator $L=\sum_{i=0}^5 l_i(s,z)\partial_z^i$ is the operator proposed by Romechenko in [the original reduction, PR 157354](https://github.com/lefttosolve2/open-math-agents/pull/157354). The source blob is `68abbda1050206ad56acd09b23c6fe162e192264`. The coefficients in [operator.json](operator.json) have the order used in [the exact elliptic verification](elliptic.md). Write $c=s-1,\ v=1-w,\ A^2=w^2-4z^2,\ B^2=v^2-4z^2$, and choose $A=w,\ B=v$ at $z=0$. The symmetrized kernel $K^+$ includes the factor $1/s$ of [the resolvent formula](period.md). All differentials below are relative to $k=\mathbb Q(c,z)$.

## The unmodified differential has nonzero individual residues

Put $p(w)=w^2-c^2v^2-4z^2$ and $\Delta=c^2+4(1-c^2)z^2$. At $p(w)=0$ the branch $A=-cv$ is regular. On $A=cv$, let $\epsilon=\pm1$ specify the sign of $B$ relative to the physical branch near the two roots. Substitution in [the original kernel's residue formula](residues.md) gives, at $w=(-c^2+\eta\sqrt{\Delta})/(1-c^2)$,

$$
 \operatorname{Res} K^+\,dw
 =T+\frac{1}{4(c-1)z}
 +\eta\,\frac{c+1}{2(1-c^2)\sqrt{\Delta}}
 +\frac{\epsilon}{2}Q(w),\qquad
 T=\frac{-c^2+2cz+c-1}{2z(c-1)(1+c^2)} .
$$

Here $Q(w)=B_{\rm phys}(w)H(w)$, with

$$
 H(w)=\frac{-c^2(c+1)(1-2z)(1-2w)v}
 {2z(1+c^2)(w-2z)(v-2z)(w+c^2v)} .
$$

At the roots of $p(v)$ exchange $w,v$ and negate the residue, since $dw=-dv$. At infinity the four coefficients of $1/w$ are $({\bf1}_{A\sim-w}-{\bf1}_{B\sim-v})/[2(c-1)z]$. The residue at infinity has the opposite sign. At each branch value $w=\pm2z,\ v=\pm2z$ the local differential is regular: even a simple pole in the square-root parameter in the integrand is canceled by $dw$. These lists exhaust the poles for generic parameters.

Taking $\partial_z$ at fixed $w$ differentiates the residue at each moving point. Indeed, after a local change $w=w(t,z)$, the discrepancy between the two derivatives on relative one-forms is $d$ of the contraction with the induced vector field. Equivalently, in a Laurent series every derivative of a moving local parameter contributes a relative exact form. The discrepancy has zero residue. The [characteristic-zero residue verification](verify_elementary.py) gives $L(T)=L(Q)=0$. Hence at the two $p$-roots on $A=cv$, the residues of $L(K^+)\,dw$ are

$$
 \frac{L(1/z)}{4(c-1)}
 +\eta\frac{c+1}{2(1-c^2)}L(\Delta^{-1/2})
$$

for either sign of $B$. Both are generically nonzero. For example, over $\mathbb F_{1009}$, at $c=2,z=5,\sqrt{\Delta}=210$, the values $L(1/z)=630$, $L(\Delta^{-1/2})=163$ give residues $76,239$; the mixed infinity residues are $\pm315$. All the parameter denominators in these formulas are units at this specialization. Thus $L(K^+)\,dw$ has no primitive in $k(w,A,B)$. Passing to an algebraic extension does not remove a nonzero residue in characteristic zero.

## Replacement with the same physical period

Let $N\in k[w]$, of degree at most one, be the following remainder:

$$
 \begin{split}
 N &\equiv p'(w)(v^2-4z^2)H(w)/2 \pmod{p(w)}\\
   &\equiv
 \frac{-(c+1)(1-2w)v(v+2z)[(1-c^2)(w+2z)+2c^2]}
 {2z(1+c^2)(1-2z)} \pmod{p(w)} .
 \end{split}                                                   \tag{1}
$$

The second equality uses $p'=2(w+c^2v)$ and $p(2z)=-c^2(1-2z)^2$. The equality of the representatives at each pole and the conic substitution below are formally verified in [KernelConic.lean](KernelConic.lean). Let $K_{AB}$ be the $AB$ character component of $K^+$, including the radicals. Use

$$
 S=\frac{N(w)}{B p(w)},\qquad
 K_{\rm red}=K_{AB}+T/w+S.                                   \tag{2}
$$

For $0<c<1/4$ and sufficiently small $z>0$, the $B$-branch in the disk about zero is single-valued. The disk contains both $p$-roots. By (1) the residues of $S\,dw$ there are $Q(w_i)/2$. No other poles of $S\,dw$ are inside. The integral of $T/w$ contributes $T$. The integral of the three elementary characters of $K^+$ is exactly $T+\sum_iQ(w_i)/2$, as computed by the residue calculation. Thus (2) has the same normalized period as $K^+$.

There is also a coefficientwise interpretation over $\mathbb Q(s)$. Take the single variable $z$ and expand rational functions and the physical radicals $z$-adically. For the raw resolvent kernel use the sum of the ordinary $w$-residues at $0,a$, where $a=1-1/s$. Indeed the coefficient poles of $R(w)=(wI-B_{\rm op})^{-1}$ are contained there; those of $R(1-w)$ are in $\{1,1-a\}$. Multiplying the tensor product by $I-B_{\rm op}\otimes I-I\otimes B_{\rm op}$ leaves $I\otimes R(1-w)+R(w)\otimes I$. The two left residues sum to $0$ for the former and to the identity for the latter, by its expansion at infinity. Here $B_{\rm op}$ denotes the boundary transfer operator in the resolvent formula, independently of the square root $B$.

For the character projections and (2), include $b=-c/(1-c)$ as a third left residue: $a,b$ are the two roots of $p$ at $z=0$. The additional residue at $b$ vanishes on the raw kernel. It need not vanish on (2). The small contour exactly gives $\operatorname{Res}_0+\operatorname{Res}_a+\operatorname{Res}_b$ on each rational coefficient, by taking generic small $c>0$; the resulting coefficient equalities hold in $\mathbb Q(s)$. Relative exact differentials have zero coefficientwise value under this functional.

## A trace formula for the primitive

Parametrize the conic of $B$ by $r=(v-B)/(2z)$, so that

$$
 w=1-z(r+r^{-1}),\quad B=z(r^{-1}-r),\quad dw=(B/r)\,dr.
$$

In this coordinate

$$
 S\,dw=\frac{M(r)}{P(r)}\,dr,\qquad
 M=rN(w),\quad P=r^2p(w)
 =[r-z(r^2+1)]^2-c^2z^2(r^2+1)^2-4z^2r^2 .
$$

The quartic $P$ is generically separable. Indeed $p$ has two simple roots, and their lifts to the conic have $B\ne0$ generically (on $B=0$, $v=\pm 2z$, which does not identically solve $p=0$). Each lifts to two distinct points. Since $\deg M\le2$, ordinary partial fractions over a splitting field give

$$
 S\,dw=\sum_{P(\rho)=0} a_\rho\,d\log(r-\rho),\qquad
 a_\rho=M(\rho)/P'(\rho).
$$

The notation $d\log f=df/f$ only involves rational algebraic functions. At each $\rho$, (1) identifies $a_\rho=B(\rho)H(w(\rho))/2$, one of the two signs of $Q/2$. Consequently $L(a_\rho)=0$ in characteristic zero at **each** of the four points.

Write $D=\partial_z|_w$. It commutes with relative $d$ on this separable function field, since $w$ is the relative coordinate and $\partial_z|_w$ and $\partial_w|_z$ commute. Its values on $r,\rho$ are

$$
 Dr=\frac{r(1+r^2)}{z(1-r^2)},\qquad
 D\rho=-\frac{(\partial_z P)(\rho)}{P'(\rho)}
$$

where $\partial_zP$ in the latter formula holds the argument of $P$ fixed. Define

$$
 \mathcal F_{\rm con}=
 \sum_{P(\rho)=0}\sum_{i=1}^{5} l_i
 \sum_{j=0}^{i-1}\binom ij (D^j a_\rho)
 D^{i-1-j}\!\left(\frac{Dr-D\rho}{r-\rho}\right).             \tag{3}
$$

For each root, Leibniz' rule applied to $a_\rho\,d\log(r-\rho)$ produces the pure $d\log$ term with coefficient $L(a_\rho)=0$. All remaining terms are precisely $d$ of the corresponding summands of (3), using $D(d\log f)=d(Df/f)$. The sum is invariant under permutations of the roots induced by the absolute Galois group; it lies in $k(r)$. Formula (3) is equivalently a trace in the four-dimensional étale algebra $k[t]/(P(t))$. This form involves no choices of square roots of parameter functions. The finite-sum telescoping argument is also kernel-checked in [LogTrace.lean](LogTrace.lean), theorem `Elizalde.LogTrace.operator_log_trace`. It builds each order's primitive recursively by $q_0=0,\ q_{n+1}=(D^n a)(Df/f)+Dq_n$.

In the notation $u=wv,\ Y=(1-2w)AB$ of the elliptic certificate, the differential $K_{AB}\,dw$ is precisely $-cs\,\omega/4$. This follows either by collecting the coefficients of $AB$ or from (1) in [the elliptic reduction](elliptic-reduction.md). If $\mathcal F_{\rm ell}$ denotes the rational primitive already constructed for $L(\omega)$, then a single element of the original biquadratic field gives

$$
 \boxed{L(K_{\rm red})\,dw
       =d\!\left(-\frac{cs}{4}\mathcal F_{\rm ell}
                  +\mathcal F_{\rm con}\right).}                \tag{4}
$$

Indeed $L(T/w)=0$ at fixed $w$. The algebraic ingredients of (4) are the two pre-existing exact polynomial identities in [verify_elliptic.py](verify_elliptic.py) and [verify_elementary.py](verify_elementary.py). The replacement (2) and trace formula (3) combine them into one primitive.

## Polynomial reconstruction and independent numerical-field checks

Here is a second direct way to specify the conic primitive. Let $J(r)\,dr=L(S)\,dw$, always taking the derivatives at fixed $w$ before pulling back. A common denominator of $J$ is $D_1=(1-r^2)^{10}P^6$: before multiplying by $dw=B\,dr/r$, the $i$-th derivative has a denominator dividing $B^{2i+1}p^{i+1}$ up to parameter factors. There are no poles at $r=0,\infty$, since $S$ and all its fixed-$w$ derivatives are $O(w^{-2})$ at every infinity. Thus $G=D_1J$ is polynomial of degree at most 42. As (3) proves rational exactness, its primitive normalized to vanish at infinity has the form $U/D_0$ where $D_0=(1-r^2)^9P^5$ and $\deg U<38=\deg D_0$. Indeed differentiating a nonconstant principal part increases the pole order by one.

Write $J=\sum_{j\ge2}h_jr^{-j}$ at infinity. All coefficients of $U$ follow without a linear solver as

$$
 U=\operatorname{polpart}_{r=\infty}\!\left[
 -D_0\sum_{j=2}^{39}\frac{h_j}{j-1}r^{1-j}\right].
$$

With $b_0=1-r^2$, its polynomial certificate is

$$
       b_0P\,U'-(9b_0'P+5b_0P')U=G .
$$

[verify_whole_kernel.py](verify_whole_kernel.py) uses the original coefficient table, fifth-order fixed-$w$ Taylor arithmetic, and arithmetic modulo 1009. It reconstructs $G$ from 43 values (the degree bound above), checks additional points, recovers $U$, and verifies this last polynomial identity. At $(c,z)=(2,5),(3,4),(5,4)$ the degrees of $U$ are 37, with respective coefficient digests `0239b681cdf22b5d`,`6e20c1ee96dbbae3`,`d5f686624bcf9102`. These independent specializations check the normalization and implementation. The characteristic-zero proof is (1)–(4).
