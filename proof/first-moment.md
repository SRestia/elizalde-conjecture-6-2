# An elementary route to the logarithmic singularity

Let $U_n$ be the total number of symmetric edges over all Dyck paths of semilength $n$, $W_n$ the total of the separation statistic $E_n=V_n-S_n$, and $C_n=\binom{2n}{n}/(n+1)$. Then for every $n\ge1$
$$
 0\le U_n-W_n\le 4C_n,\qquad
 W_n+2C_n=
 \begin{cases}
   \displaystyle\binom{2t}{t}^2,&n=2t,\$$4pt]
   \displaystyle 2\binom{2t}{t}\binom{2t+1}{t},&n=2t+1 .
 \end{cases}                                                     \tag{1}
$$
Consequently $U_n\sim (2/\pi)4^n/n$. Even without Stirling's formula, (1) gives
$$
  4^n/(4n)\le U_n\le 3\cdot4^n/n\quad(n\ge64).
$$
This supplies the two coefficient bounds sufficient for the nonalgebraicity argument in Elizalde's Conjecture 6.2. [Original conjecture](https://arxiv.org/html/2002.12874#S6)

## Separations by a single Vandermonde convolution

Use $a_m,b_k$ and $M\sim{\rm Bin}(n-1,1/2)$ from [(1) of the exact moment proof](separations.md). Set $k=n-1-M$ and $d_j=\binom{2j}{j}/4^j$. At $t=1+u$, $a_m=1+u\,m d_{\lfloor m/2\rfloor}+O(u^2)$, by $\sum_{l=0}^j d_l=(2j+1)d_j$ and the one-dimensional recurrence there. The two-step difference of its coefficient of $u$ is
$$
 v_{2j}=d_j,\qquad v_{2j+1}=d_{j+1}=(2j+1)d_j/(2j+2).
$$
For $k=2b$, $b_k=d_b+u(1-d_b)+O(u^2)$, by the return series; it vanishes identically for odd $k$. In particular $d_{b+1}-d_b=-d_b/(k+2)$. Taking the constant and linear terms of the double-step identity and adding them cancels this last difference's standalone contribution. The result is
$$
 2\,4^{-n}(W_n+2C_n)=
 \mathbb E\left[\mathbf1_{\{k\ {\rm even}\}}d_{k/2}
       \left(v_M+\frac{M d_{\lfloor M/2\rfloor}}{k+2}\right)\right].
$$
Here the subscript $k/2$ is used only on the indicated event.

When $n=2t+1$, write $M=2a,\ k=2b,\ a+b=t$. The bracket is $d_a(t+1)/(b+1)$. Substituting
$$
 \binom{2t}{2a}\binom{2a}{a}\binom{2b}{b}
    =\binom{2t}{t}\binom ta^2,\qquad
 \sum_{b=0}^t\binom tb^2\frac{t+1}{b+1}=\binom{2t+1}t
$$
gives the odd case of (1). For $n=2t$, write $M=2a+1,\ k=2b,\ a+b=t-1$. The bracket is $(2a+1)d_a(t+1)/(2(a+1)(b+1))$. Now
$$
 (2a+1)\binom{2t-1}{2a+1}\binom{2a}{a}\binom{2b}{b}
    =(2t-1)\binom{2t-2}{t-1}\binom{t-1}{a}^2,\qquad
 \sum_{a+b=t-1}\frac{\binom{t-1}{a}^2}{(a+1)(b+1)}
    =\frac1{t^2}\binom{2t}{t-1}.
$$
The two sums are Vandermonde's identity after absorbing their denominators into one or two binomial factors. Substitution gives the even formula.

## An identity with the midpoint height

Let $H$ be the midpoint height of a uniform Dyck path of semilength $n$. The closed form in (1) gives the exact identity
$$
 \mathbb E E_n=\mathbb E H-1 \qquad(n\ge1).
$$
To prove it, let $m=n+1$, $p=(n-h)/2$. The number of nonnegative walks from 0 to $h$ in $n$ steps is the ballot number
$$
 B_n(h)=\binom np-\binom n{p-1}=\frac{m-2p}{m}\binom mp .
$$
The two halves ending at the same height can be chosen independently. Thus $C_n\mathbb E(H+1)=m^{-2}\sum_{p=0}^{\lfloor n/2\rfloor}(m-2p)^3\binom mp^2$. This finite sum telescopes. Put
$$
 Q(p)=m-4p+\frac{4p^2}{m-1},\qquad T(p)=(m-p)^2Q(p)\binom mp^2,\qquad T(-1)=0 .
$$
The identity $(m-p)^2Q(p)-p^2Q(p-1)=(m-2p)^3$ gives the successive differences of $T$. For even $n=2t$, $Q(t)=1$, yielding $m^{-2}T(t)=\binom{2t}{t}^2$. For odd $n=2t+1$, $Q(t)=(2t+2)/(2t+1)$, yielding $m^{-2}T(t)=2\binom{2t}{t}\binom{2t+1}{t}$. These are precisely $W_n+2C_n$ in (1). The empty path has both statistics zero.

## A uniform bound for the signed difference

Let $P_l(h,b)$ be the nonnegative simple-walk kernel, with $P_l(-1,b)=0$, and let $p_l(j)=2^{-l}\binom l{(l+j)/2}$ on the full line, zero outside its support. At a marked common height $h$ the two continuation vectors are $P_l(h+1,\cdot)$ and $P_l(h-1,\cdot)$. A common step gives the sum of their squared norms and a separating step gives twice their inner product. Each of the four ordered choices has probability $1/4$. Thus
$$
 4^{-n}(U_n-W_n)=\frac14\sum_{i+l=n-1}\sum_{h\ge0}P_i(0,h)^2
          \|P_l(h+1,\cdot)-P_l(h-1,\cdot)\|_2^2 .
$$
The norm here runs over nonnegative endpoints. Define the full-line difference $v(b)=p_l(b-h-1)-p_l(b-h+1)$. Reflection expresses the difference of the killed kernels as $v(b)-v(-2-b)$, including at $h=0$. Since the two sets of indices are disjoint, its squared norm is at most $2\sum_{b\in\mathbb Z}v(b)^2$. By convolution and symmetry the latter sum before multiplication by 2 is $2[p_{2l}(0)-p_{2l}(2)]=2C_l4^{-l}$. Also $\sum_hP_i(0,h)^2=P_{2i}(0,0)=C_i4^{-i}$. The Catalan convolution $\sum_{i+l=n-1}C_i C_l=C_n$ proves both bounds on $U_n-W_n$.

## Explicit coefficient bounds

The Wallis bounds $1/(4t)\le d_t^2\le 1/(t+1)$ for $t\ge1$ follow by induction from $d_{t+1}/d_t=(2t+1)/(2t+2)$: $td_t^2$ increases and $(t+1)d_t^2$ decreases. The upper bound also holds at zero. For even $n=2t$, $4^{-n}(W_n+2C_n)=d_t^2$; for odd $n=2t+1$ it equals $(2t+1)d_t^2/(2t+2)$. These imply $1/2\le n4^{-n}(W_n+2C_n)\le2$, including $n=1$ directly. Since $n4^{-n}C_n=n d_n/(n+1)\le1/\sqrt{n+1}$, (1) gives the displayed bounds from $n=64$. Stirling's formula $d_t\sim1/\sqrt{\pi t}$ gives the sharper constant $2/\pi$. The divergence comparison with $-\log(1-4z)$ and its implication for algebraicity are detailed in [the analytic proof](symmetry.md).
