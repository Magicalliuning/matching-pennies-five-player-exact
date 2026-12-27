# 任意奇数人数的有误差归约，只保留有界人数的非配对部分

**定理。** 设 \(n=2m+3\ge5\)，给定任意可测策略，且两列胜率均至少为 \(V_m\)。对任意 \(0<\varepsilon\le1\)，存在一个新策略，除至多
\[
 55+3744/\varepsilon^2
\]
名玩家外，其余玩家均为互不相交的独立对，可取同一偏置。新旧两列分别满足
\[
 H'\ge(1-\varepsilon)H,\qquad T'\ge(1-\varepsilon)T .
\]
保留的人数界与原始人数无关。特别地，若将上确界限制到上述“有限人数加配对”类，受限值与原题值之比至少为 \(1-\varepsilon\)。这是相对误差界，并非无损化简。

## 一　选取准备抽出的配对

先按 OddCycle.md 有限化为同时支配原策略的单调二元表。以下以其两列胜率记为 \(H,T\)。沿用 VarianceStability.md、Reciprocal.md 的记号。每人 \(i\) 选择最大解释方差的边，设
\(\eta_i=4p_e(1-p_e)b_{ie}^2,\ \zeta_i=1-\eta_i\)，其中 \(b_{ie}\) 为固定其他输入后玩家恰好复制此比特的概率。已知总缺口 \(Z=\sum_i\zeta_i<13\)，未相互选择者至多 55 人。

令 \(\tau=\varepsilon^2/144\)。在全部互选对中，仅选取满足 \(\zeta_i+\zeta_j\le\tau\) 的对，组成集合 \(M\)。其余未抽出的玩家记为 \(S\)，人数至多 \(55+2Z/\tau\)。每条 \(e=ij\in M\) 满足
\[
 |2p_e-1|\le\sqrt{\tau}\le1/12,\qquad
 a_e^+=\frac{1-p_e}{p_e}\le\frac{13}{11}<\frac65,\quad
 a_e^-=\frac{p_e}{1-p_e}<\frac65 .
\]
这是因为 \(4p_e(1-p_e)\ge\eta_i\)。

## 二　两端同时改报才可能产生额外收益

固定除 \(M\) 内部比特以外的所有边。令 \(D_e^+\) 为两端都不管内部比特如何都报正的指示量，\(D_e^-\) 为两端都恒报反的指示量。因为两端的其他输入彼此独立，且 \(1-b_{ie}\le\zeta_i\)，有
\[
 E D_e^\pm\le\zeta_i\zeta_j,\qquad
 \sum_{e\in M} E D_e^\pm\le \frac{\tau}{4}\sum_i\zeta_i<13\tau/4.
\]
最后用了 \(4\zeta_i\zeta_j\le(\zeta_i+\zeta_j)^2\)。固定其他边后，若不是两端都恒报正，则两端同报正的条件概率至多 \(p_e\)，因为各自只可能恒报正、恒报反或复制该比特。因此该对的条件正列至多 \(p_e(1+a_e^+D_e^+)\)，反列同理。

令 \(I^+\) 为 \(S\) 中全正的指示量，\(I^-\) 为全反的指示量。把每对改为直接复制本对内部比特，保持 \(S\) 的其他响应，原先通向抽出玩家的边作为私人输入积分回原题概率函数。则对正列，
\[
 H\le\left(\prod_{e\in M}p_e\right) E\!\left[I^+\prod_{e\in M}(1+a_e^+D_e^+)\right],\qquad
 H'=\left(\prod_{e\in M}p_e\right) E I^+ .
\]
这里暂时未作对间偏置的平均。定义
\[
 A=\prod_{e\in M}p_e\prod_{i\in S}\sqrt{h_i},\qquad
 B=\prod_{e\in M}(1-p_e)\prod_{i\in S}\sqrt{1-h_i}.
\]
则 \(AB\le 2^{-n}\)。

## 三　同时控制全部抽对的误差

令 \(z=3/\varepsilon\ge1\)。对非负数 \(x_e\) 展开乘积，逐次项比较给出
\[
 \prod(1+x_e)-1\le z^{-1}\prod(1+z x_e).
\]
取 \(x_e=a_e^+ D_e^+\)。把 \(I^+\) 展为 \(S\) 内各人指示量的乘积，把抽出的一对视为一个因子。每枚余下的独立骰子仍至多进入两个因子。逐骰 Cauchy–Schwarz 给出
\[
 H-H'\le\frac{A}{z}K_+,\qquad H\le A K_+,\qquad
 K_+=\prod_{e\in M}\sqrt{1+[2za_e^++z^2(a_e^+)^2]\,E D_e^+}.
\]
第二式用了 \(z\ge1\)。同理 \(T-T'\le BK_-/z,\ T\le B K_-\)。统一估计
\[
 \log K_\pm \le
 \frac{13\tau}{8}\left(\frac{12}{5}z+\frac{36}{25}z^2\right)
 \le \frac{13}{1152}\left(\frac{36}{5}+\frac{324}{25}\right)
 <\frac14\le\log\frac43 .
\]
由 VarianceStability.md 的标尺下界，\(HT>(8/13)\,2^{-n}\)。因此
\[
 A/H=(AB/HT)(T/B)<(13/8)(4/3)=13/6 ,
\]
且 \(B/T<13/6\)。于是两列相对损失均严格小于
\[
 \frac{13}{6}\frac{4}{3z}=\frac{26}{27}\varepsilon .
\]
最后对所有抽出的对用偏置算术平均，正反两列的乘积因子都不减。有限化不降低原来的两种胜率，故定理成立。原题值由有限化和有限张表的紧性达到，故也得到受限值的结论。

**边界。** 当 \(\varepsilon\) 趋于零，人数界变大。此处没有把任意误差的界替换成一个固定阶数的精确结果。资料见[题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)及 [Wang 先验结果](https://doi.org/10.5281/zenodo.25133650)。
