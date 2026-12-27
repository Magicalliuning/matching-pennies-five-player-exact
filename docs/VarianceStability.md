# 任意人数的定量限制，单枚骰子解释的方差

取独立有偏比特、单调确定响应，令 \(h_i=E f_i\)，\(V_i=h_i(1-h_i)\)。设 \(n=2m+3\ge5\)，\(\min(H,T)\ge V_m\)。本文的结论不需要驻值。由 OddCycle.md 的有限化，若有反例，也有满足这些条件的二元反例。

对每条入边 \(e\)，令 \(b_{ie}\) 为固定其他比特后玩家 \(i\) 恰好复制该比特的概率。定义
\[
 \eta_i=4\max_{e\ni i}\operatorname{Var}(E[f_i\mid X_e])
       =4\max_{e\ni i}p_e(1-p_e)b_{ie}^2,\qquad
 D=-\log(2^n HT).
\]
没有入边时最大值按 0 计。单调二元表的条件均值差就是 \(b_{ie}\)。有以下与玩家数无关的限制：
\[
 0\le D<\tfrac12,\quad
 \sum_i(1-2h_i)^2\le2D,\quad
 \boxed{\sum_i(1-\eta_i)\le26D<13.} \tag{1}
\]
因此，例如至多 25 名玩家能在每枚关联骰子上都以至多 \(1/\sqrt 2\) 的概率复制该比特。对每人选一个实现最大值的 \(e_i\)，还有
\[
 \sum_i\Pr(f_i\ne X_{e_i})\le\sum_i(1-b_{i e_i})\le\sum_i(1-\eta_i)<13.
\]
这只限制总误差，不要求任何一个误差等于零。

## 一　整体损失

由题面取 \(1-a=6527/10000,\ p=1/2\)，可得 \(V_m>2^{-m}139/500\)。故 \(2^n HT>8(139/500)^2>8/13>e^{-1/2}\)，最后用 \(e^{1/2}>1+1/2+1/8\)。Finner 给出 \(2^n HT\le\prod_i 2\sqrt{V_i}\le1\)，所以 \(D\ge0\) 且 \(V_i>0\)。由 \(-\log(1-x)\ge x\) 得式 (1) 前两项。

## 二　任意分割的损失

固定一个玩家，暂省下标。将输入分成两部分 \(x,y\)。在两侧的加权 \(L^2\) 空间选以常数 1 起首的正交归一基。对应于核 \(f\) 与 \(1-f\) 的系数矩阵分别为
\[
 K=\begin{pmatrix}h&v^\top\\ u&W\end{pmatrix},\qquad
 K'=\begin{pmatrix}1-h&-v^\top\\-u&-W\end{pmatrix}.
\]
令 \(a=\|u\|^2,\ b=\|v\|^2,\ c=\|W\|_{\rm HS}^2\)。则 \(a+b+c=V\)。若 \(d=2\|K\|_{\rm op}\|K'\|_{\rm op}\)，则
\[
 1-d\ \ge\ c+\frac{ab}{V}. \tag{2}
\]
证明如下。记 \(M(K)\) 为全部二阶子式平方之和。Cauchy–Binet 或奇异值分解给出 \(M(K)=\sum_{r<s}\sigma_r^2\sigma_s^2\)。令 \(z=\|K\|_{\rm op}^2\)，则
\(M(K)\le\|K\|_{\rm HS}^2(\|K\|_{\rm HS}^2-z)=h(h-z)\)，因为所有成对乘积都至少含一个非最大下标，且 \(f\) 为零一表。对 \(K'\) 同理。仅取含常数行和常数列的二阶子式，有
\[
 1-d\ge1-\|K\|_{\rm op}^2-\|K'\|_{\rm op}^2
 \ge\frac{\|hW-uv^\top\|_{\rm HS}^2}{h}
    +\frac{\|(1-h)W+uv^\top\|_{\rm HS}^2}{1-h}
 =c+\frac{ab}{V}.
\]
这也适用于一侧为空的分割。

## 三　对随机玩家次序平均

对全体玩家均匀随机排列。在每个玩家处，按邻点先后分割入边。OrderedNorm.md 的单人有序积分给出每个排列均有
\[
 D\ge\sum_i-\log d_i\ge\sum_i(1-d_i).
\]
只需计算单人的平均下界。给每枚非退化比特选归一化的中心化基函数，乘积基展开 \(f\)，记非空边集 \(S\) 的系数平方为 \(w_S\)。则总和为 \(V\)，单点权 \(w_e=\operatorname{Var}(E[f\mid X_e])\)。\(a,b\) 各为完全落在该侧的非空项之和，\(c\) 为跨两侧项之和。

\(|S|\ge2\) 时，对应邻居与该玩家的相对次序均匀。该项跨两侧的概率为 \(1-2/(|S|+1)\ge1/3\)。任意不同入边 \(e,f\) 分别在前、后两侧的概率为 \(1/6\)。令 \(r=\sum_e w_e/V,\ s=\max_e w_e/V\)，则
\[
 E(1-d)\ge\frac{V}{3}(1-r)+\frac{V}{6}\left(r^2-\sum_e(w_e/V)^2\right)
 \ge\frac V6(1-s).
\]
最后用了 \(2(1-r)+r^2=1+(1-r)^2\) 和 \(\sum_e(w_e/V)^2\le sr\le s\)。所以 \(\sum_i V_i(1-s_i)\le6D\)，而
\[
 1-\eta_i=(1-2h_i)^2+4V_i(1-s_i).
\]
求和即得式 (1)。

**界限与来源。** 这里只限制接近最优时的总方差缺口，没有把近似复制换成精确配对。原始可测策略使用此结论时先取同时支配的二元表，结论针对化简后的表。参见 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)及 [Wang 的既有工作](https://doi.org/10.5281/zenodo.25133650)。
