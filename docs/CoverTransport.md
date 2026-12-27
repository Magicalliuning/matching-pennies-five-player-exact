# 成功分布之间的边覆盖与偏置导数下界

允许任意人数。取单调确定的二元表，全部偏置 \(0<p_e<1\)，两列成功事件 \(A,B\) 分别是上集、下集，概率 \(H,T>0\)。记 \(\mu_+,\mu_-\) 为给定 \(A,B\) 的两个条件分布。下文不要求两列平衡，直至最后一节才用驻值。假设每条保留边在至少一个成功事件中起作用，最少活边极大解必然满足。

## 一　带指定质量的单调配对

令
\[
 d_e=E_{\mu_+}X_e-E_{\mu_-}X_e
 =p_e(1-p_e)\left(\frac{\partial_e H}{H}-\frac{\partial_e T}{T}\right)>0,\qquad
 \epsilon=\min_e\left(d_e\prod_{f\ne e}\min(p_f,1-p_f)\right).
\]
存在联合分布 \((X^+,X^-)\)，边际分别为 \(\mu_+,\mu_-\)，满足逐边 \(X^+\ge X^-\)，且至少有质量 \(\epsilon\) 配到 \((\mathbf1,\mathbf0)\)。

证明。对任意非空、非全的上集 \(U\)，取其一个起作用的坐标 \(e\)，令 \(P(U)\) 为原独立分布下的概率。给定 \(X_e\) 后对其余坐标使用正关联，得到
\[
 \operatorname{Cov}(1_A,1_U)\ge
 p_e(1-p_e)\,\partial_e H\,\partial_e P(U),
\quad
 -\operatorname{Cov}(1_B,1_U)\ge
 -p_e(1-p_e)\,\partial_e T\,\partial_e P(U).
\]
这是协方差分解，第一项由条件正关联控制，条件均值的协方差恰为所写乘积。正关联可按 OppositePetals.md 第一节的逐坐标归纳证明。分别除以 \(H,T\) 后相加，有
\[
 \mu_+(U)-\mu_-(U)\ge d_e\partial_e P(U)\ge\epsilon.
\]
末步因至少有一组其他坐标使 \(e\) 关键。用 \(U=\{\mathbf1\}\) 或 \(U=\{\mathbf0\}^{\rm c}\)，知两端均有足够质量。分别扣去 \(\epsilon\delta_{\mathbf1},\epsilon\delta_{\mathbf0}\) 后，两剩余测度总质量相同，上集不等式仍成立。

用有限运输 LP 将下侧配置 \(y\) 的质量送往上侧配置 \(x\ge y\)。任意下侧点集的质量不超过其上闭包的下侧质量，又不超过该上闭包的上侧质量。因此按最大流最小割，全部质量都能送完。具体地，从源点到各 \(y\)、各 \(x\) 到汇点的容量分别为待送与待收质量，允许的 \(y\to x\) 弧容量取 2，每个有限有意义的割恰受上式保证。补回指定质量即可。

## 二　边覆盖的线性证书

在任何一对配到的成功配置中，令 \(C=\{e:X_e^+=1,X_e^-=0\}\)。每一玩家在两配置上的输出不同，故至少看到一条取值不同的边。于是 \(C\) 是覆盖全部顶点的边集。由单调配对，\(\Pr(e\in C)=d_e\)。任给实权重 \(w_e\)，记 \(\tau_w\) 为所有边覆盖的最小权和，则有
\[
 \sum_e w_e d_e\ \ge\ (1-\epsilon)\tau_w+\epsilon\sum_e w_e .
\]
实际检验可以取任意顶点集 \(S\)，对至少一端在 \(S\) 的边集 \(J(S)\) 赋权 1，其他为 0。有
\[
 \sum_{e\in J(S)} d_e \ge
 (1-\epsilon)\lceil |S|/2\rceil+\epsilon|J(S)|.
\]
对独立集 \(S\) 还能将下取界中的 \(\lceil |S|/2\rceil\) 换为 \(|S|\)。特别地，若 \(n=2m+3\)，活边总数 \(M>m+2\)，则有严格的奇数人数条件
\[
 \sum_e d_e\ge m+2+\epsilon(M-m-2)>m+2 .
\]
这也等于把所有偏置的对数赔率同时平移同一参数时，\(\log(H/T)\) 在零点的导数。若在整条平移路径上比较，作用性不受有限平移影响，故任意正向平移 \(s>0\) 使赔率比 \(H/T\) 严格增加超过原来的 \(e^{(m+2)s}\) 倍。

## 三　只含偏置及共同乘子的必要条件

若 \(H=T=v\)，且 \(F=\lambda H+(1-\lambda)T\) 对全部偏置导数为零，\(0<\lambda<1\)，则
\[
 E_{\mu_+}X_e=p_e+(1-\lambda)d_e,\quad
 E_{\mu_-}X_e=p_e-\lambda d_e,\qquad
 d_e\le \min\left\{\frac{1-p_e}{1-\lambda},\frac{p_e}{\lambda}\right\}.
\]
在全正强制边上第一项取等，在全反强制边上第二项取等。自由边两项都严格大于 \(d_e\)。这将上节任一非负权下界转成仅含偏置和乘子的检验。例如完整五人图必须满足
\[
 \sum_{e=1}^{10}\min\{(1-p_e)/(1-\lambda),p_e/\lambda\}>3 .
\]
不满足的偏置与乘子组合可整体剔除。此条件对一般非驻值策略没有给出偏置本身的限制。

**界限。** 这些是偏置与影响量的必要不等式，单独不能证明主上界。资料见 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)及 [Wang 既有工作](https://doi.org/10.5281/zenodo.25133650)。
