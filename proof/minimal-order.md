# The fifth order and degree 27 are both sharp

Let $D(s,z)=\sum_{n\ge0} z^n\sum_{P\in\mathcal D_n}s^{S(P)}$ be Elizalde's symmetric-edge series. Its least homogeneous linear differential order in $z$ over $\mathbb C(s,z)$ is **five**. Among order-five annihilators with coefficients in $\mathbb Q[s,z]$, the least possible maximum $z$-degree is **27**, and the least possible maximum $s$-degree is **18**. The same primitive operator attains both. [Original conjecture 6.2](https://arxiv.org/html/2002.12874#S6) · [Original candidate operator](https://github.com/lefttosolve2/open-math-agents/pull/157354)

The upper bounds use the [certified differential equation](elliptic-reduction.md). For the lower bound we exhibit five complex-linearly independent analytic continuations of the single germ $D(3,z)$. This is a computer-assisted proof with explicit truncation bounds and outward-rounded complex intervals. It uses analytic continuation of D-finite functions, following a standard approach to certified monodromy. [Mezzarobba, ISAAC 2016](https://arxiv.org/abs/1607.01967)

## Five continuations of one germ

Use the base point $b=i/32$ and represent a solution by its five numbers $8^{-j} f^{(j)}(b)/j!$ for $0\le j<5$. For real $x$, let $\gamma_x$ travel from $b$ through $3i/32$, then to $x+3i/32$ and $x+i/64$. From there go counterclockwise along the square of half-width $1/64$ centered at $x$, starting at the midpoint of its top side, and retrace the incoming path. Straight segments with repeated endpoints can be omitted. The program verifies that each continuation segment lies in a disk where the leading differential coefficient is nonzero.

Take the following words, traversing each from left to right.

| Germ | Sequence of loops |
| --- | --- |
| 1 | empty |
| 2 | $\gamma_{-1/4},\gamma_0$ |
| 3 | $\gamma_{1/4},\gamma_0$ |
| 4 | $\gamma_{-1/4},\gamma_{1/4}$ |
| 5 | $\gamma_{1/4},\gamma_{-13/32}$ |

The determinant of the five jets, each written as a row, satisfies
$$
 \left|\operatorname{Re}\det-36560.2299549982981868\right|<4\cdot10^{-17},\qquad
 \left|\operatorname{Im}\det+73492.0026282565155229\right|<5\cdot10^{-17}.
$$
No nonzero homogeneous linear ODE of order at most four with rational functions of $z$ as coefficients can annihilate this germ. Indeed, its continued germs also satisfy that equation by analytic continuation. At any nearby ordinary point its local solution space has dimension at most four. Restriction to that point preserves linear independence of analytic germs, including when the base point happens to be singular for the proposed smaller equation.

## Certified Taylor propagation

Write the specialized operator as $\sum_{i=0}^5 P_i(z)\partial_z^i$. For a step from $x$ to $x+\delta$, set $t=(z-x)/(2\delta)$ and
$$
 q_i(t)=(2\delta)^{5-i}P_i(x+2\delta t)=\sum_l q_{il}t^l .
$$
For $y=\sum b_m t^m$ the equation gives, for $m\ge5$,
$$
 q_{50}(m)_{\underline5}b_m
   =-\sum_{(i,l)\ne(5,0)}q_{il}(m-h)_{\underline i}b_{m-h},\qquad
 h=5+l-i.
$$
Terms with $m-h<i$ vanish. The falling factorial is $k_{\underline i}=k(k-1)\cdots(k-i+1)$. With $N=108$, use a segment only if
$$
 \frac{1}{|q_{50}|}\left(\sum_{l>0}|q_{5l}|+
      \sum_{i<5}\sum_l \frac{|q_{il}|}{(N-4)^{5-i}}\right)<7/8 .
$$
Otherwise bisect it. The first sum ensures that $q_5$ has no zero on $|t|\le1$. For terms present in the recurrence, writing $n=m-5$, the falling-factorial quotient is at most
$(n+1)^{-(5-i)}$. This follows by comparing the factors in $(n-l+1)\cdots(n-l+i)$ with the first $i$ of $(n+1)\cdots(n+5)$. Thus for $m\ge N$ the sum of absolute recurrence multipliers is less than one.

For each of the five initial unit jets compute $b_0,\ldots,b_{N-1}$. If $H$ is the largest lag $h$, an upper bound $B$ for the absolute values of the last $H$ computed coefficients bounds every subsequent $|b_m|$ by induction. For derivative coordinate $j$ at $t=1/2$, the resulting absolute tail bound is
$$
 3B \left|\frac{1/8}{2\delta}\right|^j\binom Nj 2^{j-N}.
$$
The ratio of successive positive tail terms is at most $(N+1)/(2(N+1-j))<2/3$. The program adds the full error separately to both components of each complex number. It composes the enclosed transition matrices along the polygons. On a reversed stem it solves the certified linear system for the inverse transport.

At the base point, the initial coefficients are computed through $n=160$ from pairs of nonnegative walks, applying weight 3 to each common edge. Since the total number of pairs is at most $4^n$ and their weights are at most $3^n$, the coefficients are bounded by $12^n$. The resulting geometric-binomial tail at $|b|=1/32$ bounds all five initial derivatives.

## Specialization and coefficient degrees

Any putative order-$\le4$ equation over $\mathbb C(s,z)$ can be cleared of denominators. Divide the polynomial coefficients by their common power of $s-3$ and specialize $s=3$. At least one coefficient remains nonzero. Each coefficient of $D$ in $z$ is a polynomial in $s$, so the specialization preserves the identity and contradicts the determinant bound.

For order five, two annihilators over $\mathbb Q(s,z)$ must be rational multiples. Subtracting after matching their leading coefficients would otherwise yield a nonzero annihilator of smaller order. The six coefficients in [operator.json](operator.json) have gcd 1 in $\mathbb Q[s,z]$, as checked by exact integer polynomial arithmetic in the verifier. Therefore every polynomial-coefficient order-five annihilator is a polynomial multiple of this one. Its top coefficient has degree 27 in $z$ and 18 in $s$. Both degrees are additive under multiplication by a nonzero polynomial.

## Reproduction

Run the following with Python and python-flint (verified with 0.9.0). The [second check](verify_monodromy_crosscheck.py) changes the base point to $3i/128$, uses scale $1/16$, 308-bit arithmetic and $N=112$. It computes the initial data using a different wedge walk, compares those data against direct Dyck-word enumeration, and verifies the recurrence through $z^{170}$. The two runs share the continuation routine. In the second normalization the real part of the determinant lies between 269 and 270 and its imaginary part between $-765$ and $-764$.

~~~sh
python verify_monodromy.py
python verify_monodromy_crosscheck.py
~~~
