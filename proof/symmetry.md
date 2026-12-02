# Dyck 路径的两种对称度均值与生成函数的非代数性

Elizalde 将一条半长为 $n$ 的 Dyck 路径在中线处分开，把右半段反射后与左半段比较。两条长度 $n$ 的非负路径都从 0 走到同一高度。记 $S$ 为完全重合的步数，$V$ 为时刻 $0,\ldots,n-1$ 中高度重合的次数。原论文猜想标记 $S$ 的二元生成函数 $D(s,z)$ 是 D-finite 且非代数。[Elizalde，第 6 节与猜想 6.2](https://arxiv.org/html/2002.12874#S6)

**定理。** 对均匀的半长 $n$ 的 Dyck 路径，
$$
  \mathbb E S\sim\frac2{\sqrt\pi}\sqrt n,\qquad
  \mathbb E V\sim\frac4{\sqrt\pi}\sqrt n.
$$
两个分别标记 $S,V$ 的二元生成函数都在 $\mathbb Q(s,z)$ 上超越。这证明了猜想 6.2 的非代数性部分。2026 年 11 月 30 日的平台讨论已经提出利用一条标记边、球票数及对数发散来证明非代数性，预测了标记总数的增长阶。下面求出精确首项，也处理对称顶点。[平台讨论](https://lefttosolve.com/api/desk/board?problem=arxiv-2002.12874) · [对应归约](https://github.com/lefttosolve2/open-math-agents/pull/157354)

## 一条标记的切分

设 $P_k(a,b)$ 是由 $a$ 到 $b$ 的非负简单随机游走转移核，每条合法步序列赋权 $2^{-k}$。这是在 $-1$ 处杀死的核。写 $B_i(h)=P_i(0,h)$，$Q_l(h)=P_{2l}(h,h)$，并令 $Q_l(-1)=0$。反射原理给出
$$
 B_i(h)=\frac{h+1}{i+1}\,2^{-i}\binom{i+1}{(i-h)/2},
 \qquad
 Q_l(h)=4^{-l}\left[\binom{2l}{l}-\binom{2l}{l+h+1}\right]\quad(h\ge0).
$$
非整数或越界的下标使二项式取零。标记时刻 $i$ 两条前缀到同一高度 $h$ 的权是 $B_i(h)^2$；后续 $l$ 步的两条独立路径只须在终点相遇，其权为 $\sum_bP_l(h,b)^2=Q_l(h)$。标记一条共同的步时，选定上行或下行的联合概率各为 $1/4$。因而，设求和遍及所有半长 $n$ 的 Dyck 路径，
$$
\begin{aligned}
 4^{-n}\sum V&=\sum_{i=0}^{n-1}\sum_{h\ge0}B_i(h)^2Q_{n-i}(h),\\
 4^{-n}\sum S&=\frac14\sum_{i=0}^{n-1}\sum_{h\ge0}B_i(h)^2
 \big[Q_{n-i-1}(h+1)+Q_{n-i-1}(h-1)\big].
\end{aligned}
$$

## 时间比例与高度的极限

取 $i/n\to t\in(0,1),\ l=n-i+O(1)$。固定 $e\in\{-1,0,1\}$。则
$$
 n^2\sum_{h\ge0} B_i(h)^2Q_l(h+e)
 \longrightarrow
 K(t)=\frac{1-(1-t)^{3/2}}{\pi\,t^{3/2}\sqrt{1-t}}.
$$
事实上，令 $v=h/\sqrt i$，只在 $h\equiv i\pmod 2$ 上求和。由 Stirling 公式，在每个固定的 $v$ 紧区间上，有一致的绝对误差 $o(1)$：
$$
 iB_i(h)=2\sqrt{2/\pi}\,v e^{-v^2/2}+o(1),\qquad
 \sqrt{\pi l}\,Q_l(h+e)=1-e^{-h^2/l}+o(1).
$$
第二式在 $h=0,e=-1$ 时由定义成立。和的网格宽度为 $2/\sqrt i$。令 $u=i/l$，积分因子为
$$
 \frac4\pi\int_0^\infty v^2e^{-v^2}(1-e^{-uv^2})\,dv
 =\frac1{\sqrt\pi}\left[1-(1+u)^{-3/2}\right],
$$
再乘上 $i^{-3/2}(\pi l)^{-1/2}$ 即得所述核。

以下界控制被丢去的高度尾部以及 $i/n$ 靠近 0、1 的两段。存在绝对常数 $c,C>0$ 使
$$
 B_i(h)\le C\frac{h+1}{(i+1)^{3/2}}e^{-ch^2/(i+1)},\qquad
 Q_l(b)\le \frac{C}{\sqrt{l+1}}\min\left(1,\frac{(b+1)^2}{l+1}\right)\quad(b\ge0).
$$
第一式来自上面的球票公式，先用中心二项式界，再将偏离中心的二项式与中心项之比写成逐项比值的乘积，使用 $1-u\le e^{-u}$。第二式中，$b+1\le l$ 时中央二项式与偏移项之差所占比例为
$$
 1-\prod_{j=1}^{b+1}\frac{l-j+1}{l+j}
 \le\sum_{j=1}^{b+1}\frac{2j-1}{l+j}\le\frac{(b+1)^2}{l+1}.
$$
其余 $b$ 用中央项界。因此 $\sum_h B_i(h)^2\le C(i+1)^{-3/2}$ 且 $\sum_h(h+2)^2 B_i(h)^2\le C(i+1)^{-1/2}$。对 $i\le n/2$，高度和至多为 $C(i+1)^{-1/2}(l+1)^{-3/2}$；对 $i\ge n/2$，至多为 $C(i+1)^{-3/2}(l+1)^{-1/2}$。乘以 $n$ 之后，离两个端点不超过 $\varepsilon n$ 步的总贡献为 $O(\sqrt\varepsilon+n^{-1/2})$。这些估计给出了极限和积分交换所需的控制。

利用 $\big(\sqrt{(1-t)/t}\big)'=-[2t^{3/2}\sqrt{1-t}]^{-1}$ 分部积分，得到
$$
 \int_0^1 K(t)\,dt
 =\frac3\pi\int_0^1\frac{1-t}{\sqrt t}\,dt
 =\frac4\pi .
$$
故两个标记总数分别满足 $\sum V\sim (4/\pi)4^n/n$、$\sum S\sim (2/\pi)4^n/n$。除以 Catalan 数 $\binom{2n}{n}/(n+1)\sim 4^n/(\sqrt\pi n^{3/2})$，即得均值公式。

## 非代数性

设 $D$ 是任一相应的二元生成函数，$M(z)=(\partial_s D)(1,z)$。上述正系数渐近由 $\sum_{n\ge1}u^n/n=\log(1/(1-u))$ 给出
$$
 M(z)\sim c\log\frac{1}{1-4z}\qquad (z\uparrow1/4),
$$
其中步标记时 $c=2/\pi$，顶点标记时 $c=4/\pi$。若 $D$ 代数，则特征零下 $\partial_s D$ 也代数。清除分母后，将其多项式关系的系数公因子 $s-1$ 除尽，再代入 $s=1$，可知 $M(z)$ 也是代数函数。逐系数代入合法，因为每个系数都是 $s$ 的多项式。代数函数的局部 Puiseux 展开若发散，其首项为非零常数乘以 $1-4z$ 的负有理次幂，与上式矛盾。

## 每个固定阶的标记生成函数都是 D-finite

对每个固定 $r\ge0$，两个级数
$$
  \sum_{n\ge0} z^n\sum_{P\in\mathcal D_n}\binom{S(P)}r,
 \qquad
  \sum_{n\ge0} z^n\sum_{P\in\mathcal D_n}\binom{V(P)}r
$$
都是有理函数的对角线，从而分别满足关于 $z$ 的多项式系数线性微分方程。该结论也适用于原二元系列在 $s=1$ 的每个固定阶导数。

令 $C_l(a,b)=2^lP_l(a,b)$。它是 $l,a,b$ 的多重二项式和，因为
$$
 C_l(a,b)=\sum_{u=0}^l\binom lu
 \left({\bf1}_{2u-l=b-a}-{\bf1}_{2u-l=b+a+2}\right).
$$
对 $r$ 条不同的标记边按时间排序。相邻标记边之间的一段由两个长度 $l$ 的非负路径构成，如果开始与结束时它们的共同高度为 $a,b$，这段有 $C_l(a,b)^2$ 种选择。标记边方向各有两种，须保证两端高度非负。最后一段开始时两条路径高度都是 $a$，而末端只需相等，故共有 $C_{2l}(a,a)$ 种选择。各未标记段长度与 $r$ 之和为 $n$。对于顶点标记，切分时没有固定方向的步，相邻标记顶点的时间必须相差至少 1，且最后一段长度至少为 1，以排除终点。这同样给出固定数目因子的有限乘积求和式；$r=0$ 直接得到 Catalan 数。

具体而言，所有长度和标记高度都在 $[0,n]$ 内。时间总和、方向和非负性限制均为整数仿射等式或不等式，可用 Kronecker 符号和它的有限部分和表示。对固定 $r$，所用的乘积及嵌套求和的个数与 $n$ 无关。因此每一列系数都是 Bostan、Lairez 与 Salvy 意义下的多重二项式和，其定理 3.5 给出所声称的有理对角线表示。[Bostan–Lairez–Salvy，《Multiple binomial sums》](https://arxiv.org/abs/1510.07487)

2026 年 12 月 2 日核对时，平台归约的 H1 为精确五阶算子递推，H2、H3 涉及上述非代数性。固定阶标记的二项式和描述可独立使用。另见[统一周期表示](period.md)、[椭圆部分证书](elliptic.md)和[其余留数证书](residues.md)，三者给出 $s$ 未定时的五阶方程。本文的核验采用解析证明和精确多项式运算。[原题](https://lefttosolve.com/p/arxiv-2002.12874)
