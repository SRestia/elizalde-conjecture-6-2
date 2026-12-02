# 五阶算子对积分核初等部分的验证

沿用[代数周期表示](period.md)，令 $c=s-1,\ v=1-w,\ A^2=w^2-4z^2,\ B^2=v^2-4z^2$。在物理支上，$z=0$ 时 $A=w,\ B=v$。将该周期被积函数记作 $K$，包括预因子 $1/s$。令 $K^+(w)=(K(w)+K(1-w))/2$。二者在正向 $|w|=1/2$ 上的积分相同。事实上，预解式卷积的每一项积分为 $\binom{j+k}{j}$，在交换 $w,1-w$ 后为 $\binom{j+k}{k}$。下文的积分均除以 $2\pi i$。

按更换 $A,B$ 符号的两种对合分解
$$
 K^+=R_0^*(w)+A R_A(w)+B R_B(w)+AB R_{AB}(w),
$$
右侧的四个 $R$ 都是有理函数。最后一项给出椭圆部分。本节求出前三项的积分 $E$，并证明公开候选五阶算子确实消去 $E$。可先取小的 $z>0,\ 0<c<1/4$，一般位置避开零分母，所得恒等式对解析函数芽延拓成立。

## 圆内极点和无穷远点

写 $r_w=(w-A)/(2z)$。$F_0(w)$ 的分母是 $A-cv$，其极点投影到方程
$$
 p(w)=w^2-c^2v^2-4z^2=0 .
$$
两根 $w_1,w_2$ 在圆内；交换 $w$ 与 $v$ 后的两根在以 1 为中心的另一侧。半径 $1/2$ 的两个圆在 $1/2$ 相切，留数论证时可取半径 $0.49$ 的不相交圆，适当缩小参数邻域即可。在 $w=2z$，物理支或另一支均有 $A=0,r_w=1$，$a(1-2z)F_0(w)=-1$，其中 $a=c/s$。所以 $U_h(w)$ 在分歧点最多有 $1/A$ 型奇性，关于 $A$ 的偶部正则。$w=-2z$ 没有该分母。相同论证适用于 $v=\pm 2z$。因此 $R_0^*$ 和 $X(w)=B R_B(w)$ 在圆内仅需计算 $p(w)=0$ 处留数。$X$ 所用的 $B$ 在圆内取 $z=0$ 时趋于 $v$ 的支。

对一个根 $w_i$，令 $q_+,q_-$ 分别为 $K^+$ 在 $A=cv$、$B=\pm\sqrt{v^2-4z^2}$ 的留数，正号为上述圆内物理支。在 $A=-cv$ 两个分支均无极点。于是 $R_0^*$ 的留数为 $(q_++q_-)/4$，$X$ 的留数为 $(q_+-q_-)/4$。同时 $A R_A(w)=X(1-w)$。换元并将围绕 1 的圆移至围绕 0 的圆，可得
$$
 \oint A R_A=\oint X+\operatorname{Res}_{\infty}X(w)\,dw .
$$
在两个小圆的外部，所用的 $B$ 在无穷远满足 $B\sim v$。无穷远处设两符号 $\sigma,\tau=\pm$ 分别指 $A\sim\sigma w,\ B\sim\tau v$。由 $F_0(w)=s/[A-cv]$、$F_1=r_wF_0$ 和 $U_h$ 的公式，$K^+$ 在相应支上的 $1/w$ 系数是
$$
 \frac{\mathbf1_{\{\sigma=-\}}-\mathbf1_{\{\tau=-\}}}{2(c-1)z}.
$$
取关于 $A$ 偶、关于 $B$ 奇的分量，得到 $\operatorname{Res}_{\infty}X(w)\,dw=-1/[4(c-1)z]$。因此
$$
 E=\sum_{p(w)=0}\frac{3q_+-q_-}{4}-\frac1{4(c-1)z}.
$$

## 极点处的显式值

在 $A=cv$ 令 $r=(sw-c)/(2z)$，则 $F_0(w)$ 的留数是 $s/(w/(cv)+c)$。另一坐标取 $r_v=(v-B)/(2z)$。代入 $K^+$ 直接得
$$
 q_\pm=\frac1{2(w/(cv)+c)}
 \left\{\frac{1-r}{v-2z}
 +\frac{a(1-2z)(1-2w)}{(w-2z)(v-2z)}(r-r_v)F_0(v)\right\}.
$$
这里的 $B$ 带相应符号。因为 $p(w)=0$，有
$$
 (B-cw)(B+cw)=(1+c^2)(1-2w),\qquad
 (r-r_v)F_0(v)=\frac{s}{2z}\left[1-\frac{s(B+cw)}{1+c^2}\right].
$$
从而，令 $B=\sqrt{v^2-4z^2}$ 取物理支，得到
$$
 Q(w):=q_+-q_-=
 -\frac{c^2s(1-2z)(1-2w)v B}
 {2z(1+c^2)(w-2z)(v-2z)(w+c^2v)}.
$$
为写出偶部的迹，设
$$
 T=\frac{-c^2+2cz+c-1}{2z(c-1)(1+c^2)} .
$$
在 $p(w)=0$ 处由上述留数代数式可得
$$
 \frac{q_++q_-}{4}=
 \frac12\left[T+\frac1{4(c-1)z}\right]
 +\frac{c+1}{4[c^2+4(1-c^2)z^2]}
       \left(w+\frac{c^2}{1-c^2}\right).
$$
此恒等式可通过通分后以 $(1-c^2)w^2+2c^2w-c^2-4z^2=0$ 消去 $w^2$ 核对。两根的和为 $-2c^2/(1-c^2)$，故
$$
 \boxed{\displaystyle E=T+\frac12\sum_{p(w)=0}Q(w).}
$$

## 精确多项式证书

设 $L=\sum_{i=0}^5P_i(s,z)\partial_z^i$ 为平台归约提出的算子。对于 $T$，通分后直接核验 $L(T)=0$。对于 $Q$ 可用同一个有理参数化同时处理两根。引入 $x$ 并令
$$
 D=2x+c(x^2+1),\quad t=c(1-x^2),\quad
 w=c(x^2+1)/D,\quad v=2x/D,\quad 2z=t/D.
$$
这满足 $p(w)=0$，且 $x=(w-2z)/(cv)$，故覆盖两根。设
$$
 k=x^2+1+2cx,\quad G=4x^2-t^2,\quad h=(1-x^2)(2x-t)k,\quad
 N_0=(1+cx)\bigl(2x-c(x^2+1)\bigr).
$$
把上式代入 $Q$ 即得 $Q=\mathrm{const}(c)\sqrt G\,N_0/h$，符号可并入所选根，且 $dz/dx=-ck/D^2$。令 $J=khG,\ M=ckJ$。若 $\partial_z^iQ=\mathrm{const}(c)\sqrt G\,N_i/(hM^i)$，则
$$
 N_{i+1}=-D^2\left[J N_i'
 +\left(-(i+1)kGh'+(1/2-i)khG'-2ihGk'\right)N_i\right],
$$
撇号表示对 $x$ 微分。因 $P_i$ 的 $z$ 次数至多 27，命题 $L(Q)=0$ 等价于以下多项式恒等式：
$$
 \sum_{i=0}^{5}(2D)^{27}P_i(c+1,t/(2D))\,N_i M^{5-i}=0.
$$
[验证程序](verify_elementary.py) 在 $\mathbb Q[c,x]$ 内精确检查该式和 $L(T)=0$。它们对两个代数根及其各个局部分支同时成立。这给出 $L(E)=0$。原公开 Lean 归约文件的 Git blob 为 $\mathtt{68abbda1050206ad56acd09b23c6fe162e192264}$。独立取出 $\mathrm{coefficientData}(28i+d)[j]$ 的所有 $6\times28\times19$ 个整数，与 [operator.json](operator.json) 的 $[i][d][j]$ 逐项相等。[算子来源及拟合范围](https://github.com/lefttosolve2/open-math-agents/pull/157354)
