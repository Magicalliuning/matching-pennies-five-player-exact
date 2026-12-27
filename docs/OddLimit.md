# 一般奇数值的极限、显式误差与有限判据

对奇数 \(k\)，令
\[
 W_k=2^{k/2}\,\operatorname{value}(k),\qquad
 U_k=2^{k/2}\max\sqrt{HT}.
\]
两者各自随奇数 \(k\) 不减，因为可加一对独立公平玩家。有限化及紧性保证取到。显然 \(W_k\le U_k\le1\)。令 \(U_*=\sup_{k\ {\rm odd}}U_k\)。

**定理。** 对任意 \(0<\varepsilon<1\)，令 \(K\) 为不大于 \(55+3744/\varepsilon^2\) 的最大奇数。则
\[
 (1-\varepsilon)U_*\le U_K,\qquad
 (1-\varepsilon)^2U_*\le W_n\le U_*
 \quad(n\text{ 为奇数且 }n\ge K+2\lceil925/\varepsilon\rceil).
\]
特别地，一般奇数博弈的归一化极限为 \(U_*\)，误差至多 \(O(n^{-1/2})\)。下面给出不要求先猜出极限值的证明。

## 一　有界人数逼近几何平均

VarianceStability.md、Reciprocal.md 及 Approximation.md 的证明中，标尺假设只用来保证 \(2^kHT>8/13\)。当 \(k\ge3\) 为奇数时，\(U_k\) 的极大策略同样满足该条件，因为可用 \(1-a=6527/10000\) 的三角形加公平对。故对每个 \(k\ge K\)，可以在两列各自损失至多相对 \(\varepsilon\) 的条件下，仅留下某个奇数 \(s\le K\) 人和若干独立对。每对对归一化几何平均的贡献为 \(2\sqrt{p(1-p)}\le1\)。把这些独立对去掉，再给 \(s\) 人添加公平对补到 \(K\) 人，得 \(U_K\ge (1-\varepsilon) U_k\)。取上确界即得第一式。

## 二　几何平均极大解的两列赔率有统一上界

选 \(U_k\) 的二元单调极大解，删去退化输入。对每条活边 \(e\)，内点驻值给出
\[
 2p_e=E[X_e\mid\text{全正}]+E[X_e\mid\text{全反}] .
\]
这是对 \(\log H+\log T\) 的偏导为零。令 \(D=-\log(2^kHT)<1/2,\ \delta_i=2h_i-1\)，\(F_+=\prod_i\sqrt{h_i}, F_-=\prod_i\sqrt{1-h_i}\)。由 Finner 及 \(F_+F_-\le2^{-k}\) 有
\(F_+/H,F_-/T\le e^D<13/8\)。

对每一对相互选择的 \(e=ij\)，令 \(s=\zeta_i+\zeta_j\)，其中 \(\zeta_i=1-\eta_i\) 如 Reciprocal.md。主张 \(|p_e-1/2|\le s\)。若 \(s\ge1/8\)，由 \((2p_e-1)^2\le\min(\zeta_i,\zeta_j)\) 即有 \(|p_e-1/2|\le\sqrt{s/8}\le s\)。

若 \(s<1/8\)，则 \(h_i,1-h_i,h_j,1-h_j>3/10\)，因为 \(\delta_i^2\le\zeta_i\)，对 \(j\) 同理。两端各有 \(b_{ie}>1/2\)，故 \(1-b_{ie}\le(2/3)\zeta_i\)。给定 \(X_e=0\)，全正需要两端都恒报正。把两端的恒正事件及其余人的正面事件一起用 Finner，有
\[
 \Pr(X_e=0\mid\text{全正})
 \le (1-p_e)\frac{F_+}{H}
 \frac{\sqrt{(1-b_{ie})(1-b_{je})}}{\sqrt{h_i h_j}}
 \le(1-p_e)\frac{65}{36}s.
\]
同理 \(\Pr(X_e=1\mid\text{全反})\le p_e(65/36)s\)。由驻值等式得 \(|p_e-1/2|\le(65/72)s\)。主张得证。

对以上互选对，\(|h_i-p_e|\le1-b_{ie}\le\zeta_i\)，故 \(|\delta_i|+|\delta_j|\le6s\)。未能互选者至多 55 名，且 \(\sum_i\delta_i^2\le 2D<1\)。再用 \(\sum_i\zeta_i<13\) 得
\[
 \sum_i|\delta_i|<78+\sqrt{55}.
\]
所以 \(\log(H/T)\le\sum_i\log(2h_i)+D\le\sum_i|\delta_i|+D<86\)。交换两列同样成立。结论是
\[
 |\log(H/T)|<86
\]
与人数无关。

## 三　平衡两列

取达到 \(U_K\) 的策略，写 \(\ell=\log(H/T)\)。加 \(r\ge1\) 对独立玩家，正面概率为 \(p=(1+e^{\ell/r})^{-1}\)，两列即相等。归一化以后
\[
 W_{K+2r}\ge U_K [2\sqrt{p(1-p)}]^r
 =U_K\cosh(\ell/(2r))^{-r}
 \ge U_K\exp(-\ell^2/(8r)).
\]
末步因 \(\log\cosh x\le x^2/2\)，可由 \(\tanh x\le x\) 对正数积分并用偶性证明。\(r\ge925/\varepsilon\) 时指数损失至多 \(\varepsilon\)，所以 \(W_{K+2r}\ge(1-\varepsilon)U_K\)，如所求。

## 四　与原猜想的可检验联系

题面右侧归一化极限等于
\[
 L=\sqrt8\max_{0\le x\le1}\sqrt{x^3(1-x)^2(1+2x)}
   =\sqrt{8x_0^3(1-x_0)^2(1+2x_0)},\qquad x_0=(1+\sqrt{17})/8.
\]
上界由几何平均和每对因子至多 1 得到。下界固定使三角形几何平均最大的 \(x_0\)，再用第三节的配对平衡。求导给出正根方程 \(4x_0^2-x_0-1=0\)。

因此找到任何有限奇数阶策略使 \(2^kHT>L^2\)，就能反证所有充分大奇数阶的题面等式。反过来，若 \(U_*>L\)，则已有某个有限阶策略超过该严格门槛，且可用有理偏置得到，因为严格不等式保持于小扰动。计算 \(U_K^2\) 在理论上也是有限的实代数优化，真值表有限，每张表上的目标是有理系数多项式。本文没有算出 \(U_*\)，也没有由极限相等推出逐阶相等。

资料见 [GitHub main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)、[Wang 既有工作](https://doi.org/10.5281/zenodo.25133650)。
