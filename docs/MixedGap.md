# 同一点两种强制边的偏置至少相差 3/25

**命题。** 在任意奇数 \(n=2m+3\ge5\) 的最少活边极大反例中，设 \(iu\) 为 A 边（全正必为 1），\(iv\) 为 B 边（全反必为 0）。记其正面概率为 \(p,q\)，则
\[
 p-q>3/25.
\]
更精细地，共同乘子 \(\lambda\) 须满足
\[
 2^n H T\le
 \frac{8p(1-q)\lambda(1-\lambda)}
 {\sqrt{1+\big((\lambda-q)/(1-q)+(p-\lambda)/p\big)^2}} . \tag{1}
\]
不要求三点与其余人的图稀疏，也不要求边 \(uv\) 存在。

## 一　四个条件概率

沿用 SevenEdges.md、MixedCore.md 的二元规范形，\(H=T=w\)。由 ForcedOrder.md 有 \(q<\lambda<p\)。令 \(H_{ab},T_{ab}\) 是指定 \(iu=a,iv=b\) 后对其他骰子积分的两列。A 或 B 的定义给出 \(H_{0b}=T_{a1}=0\)。固定其中一枚骰子的偏置至端点，另一枚仍按原分布时，\(\lambda H+(1-\lambda)T\) 恒等于 \(w\)。分别取 \(iv=1\) 及 \(iu=0\)，再用原来的平均值，得到
\[
 A_0=H_{11}=\frac{w}{p\lambda},\qquad B_0=T_{00}=\frac{w}{(1-q)(1-\lambda)},\qquad
 H_{10}=A_0\alpha,\quad T_{10}=B_0\beta,
\]
\[
 \alpha=\frac{\lambda-q}{1-q},\qquad \beta=\frac{p-\lambda}{p}.
\]

## 二　分别对四个事件做逐骰 Cauchy–Schwarz

除 \(i,u,v\) 的其余玩家组成 \(Y\)。令
\(P=\prod_{j\in Y}\sqrt{\Pr(f_j=1)}\)，
\(Q=\prod_{j\in Y}\sqrt{\Pr(f_j=0)}\)，则 \(PQ\le2^{-(n-3)}\)。定义
\[
 r=\Pr(f_u=1\mid iu=1),\quad s=\Pr(f_v=0\mid iv=0),\quad
 z=\Pr(f_i=1\mid iu=1,iv=0).
\]
这些量均在原独立分布下计算。玩家 \(u\) 不看 \(iv\)，玩家 \(v\) 不看 \(iu\)，\(Y\) 不看这两枚骰子。固定它们后其余骰子仍相互独立，且每枚最多被两个因子使用。

取 \(a=A_0/P,\ b=B_0/Q\)。在 \(H_{11}\) 中只保留 \(u,Y\) 的成功要求，在 \(T_{00}\) 中只保留 \(v,Y\)；在 \(H_{10},T_{10}\) 中保留全部玩家。四次使用逐骰 Cauchy–Schwarz，得
\[
 a\le\sqrt r,\qquad b\le\sqrt s,\qquad
 a\alpha\le\sqrt{zr(1-s)},\qquad
 b\beta\le\sqrt{(1-z)(1-r)s}.
\]
令 \(c=ab\)。因 \(a,b\le1\)，再次用两项的 Cauchy–Schwarz，
\[
 c(\alpha+\beta)\le a\alpha+b\beta
 \le\sqrt{r(1-s)+(1-r)s}
 \le\sqrt{1-rs}\le\sqrt{1-c^2}.
\]
于是 \(c\le1/\sqrt{1+(\alpha+\beta)^2}\)。代入
\(w^2=p(1-q)\lambda(1-\lambda)PQc\)
即为式 (1)。

## 三　有理常数

题面构造取三角形单边正面概率 \(6527/10000\)，配对偏置 \(1/2\)，三角形两列都严格大于 \(139/500\)。故
\[
 2^n w^2>8(139/500)^2=19321/31250.
\]
置 \(d=p-q,\ t=1-q\)。式 (1) 给出
\(2^n w^2\le2pt\le(1+d)^2/2\)，故 \(d>14/125\)，并且 \(pt>19321/62500\)。

反设 \(d\le3/25\)，则 \(p+t\le28/25\)。若 \(\max(p,t)\ge63/100\)，则
\(pt\le(63/100)(49/100)<19321/62500\)，矛盾。于是
\[
 \alpha+\beta\ge d/\max(p,t)>(14/125)/(63/100)=8/45 .
\]
再用式 (1) 得
\[
 2^n w^2<\frac{392}{625}\frac{45}{\sqrt{2089}}<\frac{19321}{31250}.
\]
末式等价于 \(19600^2\cdot45^2<19321^2\cdot2089\)。这就证明了所述间隔。

这是驻值反例的必要条件。不能把它直接用于非驻值偏置，也未排除差距超过 \(3/25\) 的混合点。资料见 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)及 [Wang 的既有工作](https://doi.org/10.5281/zenodo.25133650)。
