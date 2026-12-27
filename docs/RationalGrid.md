# 相对误差只需每枚骰子 O(√n/ε) 个有理偏置

**结论。** 给定任意 \(n\) 人可测策略，若两列满足 \(2^nHT>8/13\)，则对于任意正整数 \(D\)，有一个确定、单调的二元策略，其每枚骰子的偏置都属于以下同一张有理表：
\[
 \mathcal G_D=\left\{\frac{j^2}{2D^2},\ 1-\frac{j^2}{2D^2}:0\le j\le D\right\}.
\]
偏置表共 \(2D+1\) 个不同数。其两列 \(H',T'\) 同时满足
\[
               H'\ge(1-c)H,\qquad T'\ge(1-c)T,\qquad
               c=\frac{9\sqrt n}{5D}.                              \tag{1}
\]
这里是**相对**误差。即使胜率随人数指数下降，格点数也无需按其倒数增长。结论没有把指数多的离散表选择变成多项式时间算法。

## 一　逐骰无偏取整

先按 OddCycle.md 第一节以单调确定二元剖面同时支配两列，下文仍以 \(H,T\) 记新的两列。若 \(c\ge1\) 结论直接成立。以下设 \(c<1\)，删去退化边，偏置均在开区间。对每个偏置 \(p\) 在相邻格点 \(a,b\) 上独立随机取值 \(P\)，令 \(EP=p\)。在格点上直接保持原值。则
\[
 \rho_e=\frac{\operatorname{Var}(P)}{p(1-p)}
       =\frac{(p-a)(b-p)}{p(1-p)}\le D^{-2}.                        \tag{2}
\]
在下半区间，右侧分式至多为 \(2(a+b-p-ab/p)\le2(\sqrt b-\sqrt a)^2=1/D^2\)，上半区间翻色。下文用 \(H',T'\) 表示取整后按各自新偏置计算出的胜率，视为这些格点选择的随机函数。多仿射性给出 \(EH'=H, ET'=T\)。

## 二　两个副本的谱

在原乘积概率上，以每边的常数和标准化中心变量
\(\phi_e=(X_e-p_e)/\sqrt{p_e(1-p_e)}\)
作正交归一基。全正事件的指示函数 \(F=\prod_i f_i\) 写为
\(\sum_S \widehat F_S\prod_{e\in S}\phi_e\)，全反指示函数 \(G\) 同样。对取整给出的新独立偏置取期望，各 \(\phi_e\) 换成 \((P_e-p_e)/\sqrt{p_e(1-p_e)}\)。这些变量彼此独立且均值为零。于是
\[
 \frac{E[(H')^2]}{H^2}
   =\sum_S\frac{\widehat F_S^2}{H^2}\prod_{e\in S}\rho_e
   \le R_F(D^{-2}),\qquad
 R_F(t)=\sum_S\frac{\widehat F_S^2}{H^2}t^{|S|}.
\]
左端分子表示平方的期望。常数项为 1，其余系数均非负。以 \(T,G\) 同样定义 \(R_G\)。

对 \(t\in[0,1]\)，独立逐边生成一对比特 \(X_e,Y_e\)。先取原比特 \(X_e\)，以概率 \(t\) 令 \(Y_e=X_e\)，否则重新独立抽取。正交展开给出
\[
 R_F(t)H^2=E[F(X)F(Y)].
\]
每个成对坐标 \((X_e,Y_e)\) 仍然只被两人读取。把 \(f_i(X)f_i(Y)\) 当成同一名玩家的零一因子，逐骰 Cauchy–Schwarz 得
\[
 R_F(t)H^2\le\prod_i\sqrt{h_i^2+tV_i},\qquad
 R_G(t)T^2\le\prod_i\sqrt{(1-h_i)^2+tV_i},
\]
其中 \(h_i=E f_i,\ V_i=h_i(1-h_i)\)。事实上局部展开中非空项的系数平方和为 \(V_i\)，每项乘 \(t^{|S|}\le t\)。

两列相乘，每人的因子正好是
\[
 \sqrt{tV_i+(1-t)^2 V_i^2}\le(1+t)/4,
\]
因为 \(V_i\le1/4\)。由此
\[
 R_F(t)R_G(t)\le\frac{(1+t)^n}{(2^nHT)^2}.                    \tag{3}
\]
该式消去了所有单个边际的下界要求。

## 三　同时得到两个误差保证

令 \(A=\operatorname{Var}(H')/H^2,\ B=\operatorname{Var}(T')/T^2\)。因 \(D^{-2}\le1/n\)，有非负系数的多项式 \(R_F R_G\) 除常数外的每项从 \(1/n\) 到 \(1/D^2\) 至多保留原来的 \(n/D^2\) 倍。故
\[
 A+B\le R_F(D^{-2})R_G(D^{-2})-1
 \le\frac{n}{D^2}\left[\frac{(1+1/n)^n}{(2^nHT)^2}-1\right]
 <\frac{162}{25}\frac{n}{D^2}=2c^2 .
\]
最后仅用 \(e<11/4\) 和 \((11/4)(13/8)^2-1=1603/256<162/25\)。指数界可由幂级数第四项起按公比 \(1/5\) 上界后续尾和得到。

单侧二阶矩不等式给出
\[
 \Pr(H'<(1-c)H)\le\frac{A}{A+c^2},
 \qquad \Pr(T'<(1-c)T)\le\frac{B}{B+c^2}.
\]
例如对 \(Z=1-H'/H\) 用 \((Z+A/c)^2\) 的马尔可夫界。两个上界之和严格小于 1，通分后等价于 \(AB<c^4\)，由上式与 AM–GM 成立。故至少一种取整同时满足 (1)。

## 四　原题的有限有理上下界

记 \(B_{n,D}\) 为只枚举单调布尔表及 \(\mathcal G_D\) 偏置得到的最大最小胜率。原题奇数 \(n\ge5\) 由构造有 \(2^n\operatorname{value}(n)^2>8/13\)，故对一列逼近上确界的剖面应用 (1) 即得
\[
  B_{n,D}\le\operatorname{value}(n)\le B_{n,D}/(1-c)
  \quad(c<1).
\]
只需有理上界时，把 \(\sqrt n\) 换成向上取整的整数并保证新 \(c<1\)。每个固定剖面两列均为分母整除 \((2D^2)^{\binom n2}\) 的有理数。固定偏置和局部表后可直接枚举各配置的整数质量。

结合 QuadraticExtraction.md，对满足题面标尺的两列，在给定相对容许误差 \(\varepsilon\in(0,1)\) 时先以 \(\varepsilon/2\) 抽对，保留 \(K=O(1/\varepsilon)\) 名玩家。在其第五节的归约中，即使 \(n\le K\) 直接保留，剩余者仍有 \(2^kH_RT_R>8/13\)。再用 (1) 将其偏置限制到每边 \(O(\varepsilon^{-3/2})\) 个有理选择，全部抽出对共用的单个偏置可继续保留为实参数。两次相对损失合起来至多 \(\varepsilon\)。这不代表一般最优值等于题面标尺。

资料见 [GitHub main](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303) 及 [Wang 的先验结果](https://doi.org/10.5281/zenodo.25133650)。
