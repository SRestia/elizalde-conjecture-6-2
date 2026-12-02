# A Maxwell law from the exact moments of a folded Dyck path

Choose a Dyck path of semilength $n$ uniformly. Fold its two halves onto each other, reading both from height zero towards the midpoint. Write $V_n$ for the number of common starting vertices of the $n$ pairs of steps, and $S_n$ for the number of common edges. Let $E_n=V_n-S_n$. This counts the steps at which the two paths leave the same height in opposite directions.

**Theorem.** For each fixed integer $r\ge0$,
$$
 \lim_{n\to\infty}\mathbb E(E_n/\sqrt n)^r
 =\frac{r!(r+1)}{2^r\Gamma(1+r/2)}
 =\frac{2\Gamma((r+3)/2)}{\sqrt\pi}.
$$
In particular $E_n/\sqrt n$ converges in law to the variable with density $4x^2e^{-x^2}/\sqrt\pi$ on $x>0$, the norm of three independent $N(0,1/2)$ variables. Its mean is $2/\sqrt\pi$ and variance is $3/2-4/\pi$. The proof uses a one-dimensional return generating function and an exact binomial identity.

## The finite identity

Use the folded coordinates $c=1+(h_1+h_2)/2,\ d=|h_1-h_2|/2$, so $0\le d<c$. One step moves exactly one coordinate by one unit. At $d=0$ there are two choices for leaving the boundary, each marked by $t$. A step onto $c=d$ is forbidden because the smaller unfolded height would become negative. The paths start at $(1,0)$ and end at an arbitrary $(c,0)$. This is also the folding used for Elizalde's common-edge statistic. [Original Dyck statistics, §6](https://arxiv.org/html/2002.12874#S6)

Let $T_t f(0)=2t f(1)$, $T_t f(j)=f(j-1)+f(j+1)$ for $j\ge1$, let $e$ indicate 0, and let $\mathbf1$ be the constant 1. Antisymmetric extension across $c=d$ turns the wedge operator into $T_t\otimes I+I\otimes T_t$ on the full nonnegative quadrant. The operators commute and the terminal indicator extends to $\mathbf1\otimes e-e\otimes\mathbf1$. Writing $D_n(t)=\sum_P t^{E_n(P)}$, put
$$
 A_m=(T_t^m\mathbf1)(0),\qquad B_m=(T_t^m e)(0),\qquad
 a_m=2^{-m}A_m,\quad b_m=2^{-m}B_m .
$$
For either terminal vector $f$, $2t(T_t^m f)(1)=(T_t^{m+1}f)(0)$. Consequently
$$
 2tD_n=\sum_{m+k=n}\binom nm(A_{m+1}B_k-B_{m+1}A_k).
$$
Set $N=n+1$. Swapping the two indices in the second term gives coefficient $\binom n{m-1}-\binom nm$ on $A_mB_{N-m}$. By Pascal's rule this is $\binom{n-1}{m-2}-\binom{n-1}{m}$, with out-of-range entries zero. Thus, for $n\ge1$, $M\sim{\rm Bin}(n-1,1/2)$, $k=n-1-M$,
$$
 2t\,4^{-n}D_n(t)=
 \mathbb E\big[(a_{M+2}-a_M)b_k-a_M(b_{k+2}-b_k)\big].                 \tag{1}
$$
The two-step difference keeps the return times on their original parity class.

## The one-dimensional factors

Put $t=1+u$ and denote $[u^j]a_m,[u^j]b_m$ by $a_{j,m},b_{j,m}$. The unmarked return series of the simple symmetric walk is $1/\sqrt{1-y^2}$. Separating successive first returns, each departure on a returning path contributes one factor $t$. Therefore, with $g=\sqrt{1-y^2}$,
$$
 \sum_{m\ge0}b_{j,m}y^m=\frac{(1-g)^j}{g^{j+1}}.
$$
Also $a_{0,m}=1$ and $a_{i,m+1}-a_{i,m}=b_{i-1,m}$ for $i\ge1$, because the total outgoing normalized weight changes from 1 to $1+u$ only at zero.

For even $k\to\infty$ define
$$
 C_j=\frac{2^{(1-j)/2}}{\Gamma((j+1)/2)},\qquad
 H_i=\frac{2^{-i/2}}{\Gamma(1+i/2)} .
$$
Then
$$
\begin{split}
 b_{j,k}&=k^{(j-1)/2}(C_j+o(1)),\\
 b_{j,k+2}-b_{j,k}&=k^{(j-3)/2}((j-1)C_j+o(1)).
\end{split}
$$
Both quantities vanish for odd $k$. Indeed the return series is a finite combination of $(1-y^2)^{-\lambda}$ with leading $\lambda=(j+1)/2$. At $k=2l$ the coefficients of each term are $(\lambda)_l/l!$, and their forward differences are the same coefficients times $(\lambda-1)/(l+1)$. This proves the difference estimate also for $j=1$, when its leading coefficient is zero. For either parity of $m$,
$$
 a_{i,m}=m^{i/2}(H_i+o(1)),\qquad
 a_{i,m+2}-a_{i,m}=m^{(i-2)/2}(iH_i+o(1)).
$$
For $i\ge1$ sum the preceding one-step recurrence, in which only every second return time contributes and $C_{i-1}=iH_i$. For $i=0$ the difference vanishes identically.

## Limit of each moment

In (1) take $[u^r]$. On $|M-(n-1)/2|\le n^{2/3}$, both $M$ and $k$ equal $n(1+o(1))/2$ uniformly. Outside that interval the binomial probability is exponentially small in $n^{1/3}$, whereas each fixed-order kernel coefficient and its differences are at most polynomial in $n$ by the formulas above. The probability of even $k$ is $1/2$ for $n\ge2$. It follows that $n^{(3-r)/2}[u^r](1+u)4^{-n}D_n(1+u)$ converges to
$$
 2^{-r}\sum_{i+j=r}
 \frac{i-j+1}{\Gamma(1+i/2)\Gamma((j+1)/2)}
 =\frac{2^{-r}(r+1)}{\sqrt\pi\,\Gamma(1+r/2)}.                     \tag{2}
$$
For the equality set $F_i=1/[\Gamma(i/2)\Gamma((r-i+1)/2)]$, taking $1/\Gamma(0)=0$. Each summand before the factor $2^{-r}$ is $2(F_i-F_{i+2})$. The four boundary terms give the displayed value, using $\Gamma(-1/2)=-2\sqrt\pi$.

At $r=0$, (2) agrees with $4^{-n}{\rm Cat}_n\sim n^{-3/2}/\sqrt\pi$. For $r\ge1$ the factor $1+u$ adds a coefficient of one lower index, negligible by induction on $r$. Division by the Catalan asymptotic gives the limit of $n^{-r/2}\mathbb E\binom{E_n}{r}$. Multiplying by $r!$ gives the ordinary moment limit since the lower powers disappear on this scale. The gamma duplication formula gives the moments in the theorem. The stated density has these moments and finite exponential moments for every real parameter, so the method of moments proves convergence in distribution.

## Joint law of the original two symmetry statistics

Let $X$ have the density in the theorem. Then
$$
 (S_n,V_n,E_n)/\sqrt n\ \Longrightarrow\ (X,2X,X)
$$
with convergence of all nonnegative integer mixed moments. In particular ${\rm Var}(S_n)/n\to 3/2-4/\pi$, ${\rm Var}(V_n)/n\to 6-16/\pi$, and ${\rm Cov}(S_n,V_n)/n\to 3-8/\pi$.

To see this, start two independent unconditioned simple symmetric walks at zero. Condition on both walks remaining nonnegative up to time $n$ and ending at the same height. Concatenating the first walk with the reversed second walk gives exactly the uniform Dyck law. The event has probability ${\rm Cat}_n/4^n\asymp n^{-3/2}$.

At each time the heights agree, use the next member of a preassigned sequence of independent fair coins to decide whether the two walks separate or take the same step. Another independent fair coin selects their directions within the chosen pair of possibilities. Away from equality use independent step pairs. This construction has the unconditioned walk law. If $J_k$ counts heads in the first $k$ equality coins, then $E_n=J_{V_n}$ and $S_n=V_n-J_{V_n}$ on the conditioning event. The random index can depend on the entire trajectory.

For any prescribed $b>0$, the probability under the Dyck law that some $k$ between $C_b\log(n+1)$ and $n$ has $J_k<k/4$ is $O_b(n^{-b})$. Indeed, sum the unconditional Hoeffding bounds over those $k$ and divide by the conditioning probability. Off this exceptional event $V_n\le 4E_n+C_b\log(n+1)$. Since $V_n\le n$, the moment theorem for $E_n$, with $b$ as large as needed, gives uniformly bounded moments of every fixed order for $V_n/\sqrt n$.

Fix $\varepsilon>0$. On $V_n\le n^{2/3}$, the event $|S_n-E_n|>\varepsilon\sqrt n$ implies $|2J_k-k|>\varepsilon\sqrt n$ for some $k\le n^{2/3}$. The unconditional probability is $O(n^{2/3}\exp(-c\varepsilon^2n^{1/3}))$ by another union bound, which still tends to zero upon conditioning. The probability of $V_n>n^{2/3}$ tends to zero by the moment bound. Thus $(S_n-E_n)/\sqrt n\to0$ in probability, and in every finite $L^q$ by the higher uniform moment bounds and $|S_n-E_n|\le V_n$. Since $V_n=S_n+E_n$, the joint convergence and convergence of all mixed moments follow.
