# 删除一对并重接外边的相对熵不等式

取任意奇数 \(n\ge5\) 的最少活边单调二元极大解，所有保留的比特非退化。记独立骰子律为 \(\pi\)，两列成功概率 \(H=T=w\)，两列成功后的条件配置律为 \(P,Q\)，混合律为 \(R_t=tP+(1-t)Q\)。共同乘子满足 \((R_\lambda)_f=\pi_f\)。这里给出涉及多名玩家同时重接的必要条件。

## 一　任意重接都必须满足的凸检验

任取一条活边 \(e=ij\)，令 \(p=p_e\)。记 \(H_0\) 为固定 \(e=0\) 的全正概率，\(T_1\) 为固定 \(e=1\) 的全反概率，令
\[
 \alpha=H_0/H,\quad\beta=T_1/T,\qquad
 B_e=\max\{\alpha\log(1/p),\,\beta\log(1/(1-p))\}.
\]
从原分支删去 \(i,j\)，在其余 \(n-2\) 人之间把原来的 \(E\setminus\{e\}\) 分成若干组 \(G\)。每组分配给剩下两人的一枚共享骰子，保证每个原来见到该组中某一坐标的**剩余**玩家都仍能看见它。即两个端点都剩下的边必须保留在原来的两人间，只有一端剩下的边可交给该端与别的任一剩余玩家。一对剩余玩家只用一组，没用到的对可以没有组。每组至多五条原边。

**定理。** 对每一种上述重接，至少有一个 \(t\in[0,1]\) 同时满足
\[
 \boxed{\displaystyle
 D_{\rm KL}(\mathrm{Ber}(t)\Vert\mathrm{Ber}(p))+
 \sum_G D_{\rm KL}((R_t)_G\Vert\pi_G)
 \ \le\
 t\alpha\log(1/p)+(1-t)\beta\log(1/(1-p))\ \le B_e .}              \tag{1}
\]
左边凸、右边中项仿射。变量 \(t\) 可随重接选择。这个标量检验不要求对原策略重求偏置，也不要求两个被删端点各自只能使用 AND。

**证明。** 在 EntropyMinimax.md 的可分编码中，把原来的一对玩家改成单独配对的两人，用一枚恰等于来源标记 \(Y\) 的坐标。其余人保留原来输出所需的输入。先在两个条件律中对 \(X_e\) 取边际消去，再把各组作为新的单坐标。得到一组合法编码。这里允许编码本身有相关性，回到游戏时每组只用一枚独立均匀骰子实现选出的边际分布。

新编码内层函数记为 \(\Psi(t)\)。设 \(X_{-e}\) 是未删坐标。则
\[
 \Psi(t)=h(t)+\sum_G\mathcal H((R_t)_G)
             -t\mathcal H_P(X_{-e})-(1-t)\mathcal H_Q(X_{-e}).
\]
按原始律 \(\pi\)，已知 \(X_{-e}\) 后，全正事件对 \(X_e\) 或无要求，或要求 1，或不可能。给定全正时第一种情形的概率恰为 \(\alpha\)，因为其原始概率是 \(H_0\)。链式分解散度得到
\[
 D_{\rm KL}(P_{-e}\Vert\pi_{-e})=-\log w-(1-\alpha)\log(1/p),
\]
对偶式为 \(D_{\rm KL}(Q_{-e}\Vert\pi_{-e})=-\log w-(1-\beta)\log(1/(1-p))\)。以 \(t,1-t\) 混合这两式，用 \(\pi_{-e}=\prod_G\pi_G\) 展开，得
\[
 \Psi(t)+\log w=
 t\alpha\log(1/p)+(1-t)\beta\log(1/(1-p))
 -D_{\rm KL}(\mathrm{Ber}(t)\Vert\mathrm{Ber}(p))
 -\sum_G D_{\rm KL}((R_t)_G\Vert\pi_G).
\]
原值极大以及熵极小极大式要求 \(\max_t\Psi(t)\ge-\log w\)，故有 (1)。

## 二　回到同一个最优混合律

令 \(\operatorname{TV}\) 为总变差距离，记
\(d_f=P(X_f=1)-Q(X_f=1)\ge0\)。若最大组大小为 \(b\le5\)，则所有重接都满足
\[
 \boxed{\displaystyle
 \sum_G\operatorname{TV}((R_\lambda)_G,\pi_G)^2
       \le \frac{(1+\sqrt b)^2}{2}\,B_e.}                           \tag{2}
\]
特别地，若重接时只在组内保留同一选定对的两条原外边和剩余两人间的一条原边，则可用 \(b=3\)，条件是所有组都遵守这个大小限制。

证明。散度至少为两倍总变差平方。可先按第一测度比第二测度大的点集作二分，使用对数和不等式，再用二元散度关于第一参数的二阶导数 \(1/[x(1-x)]\ge4\)。组相对乘积律的散度等于全相关量加上各坐标边际散度之和。于是 (1) 给出的同一个 \(t\) 满足
\[
 \sum_G\operatorname{TV}((R_t)_G,\pi_G)^2\le B_e/2,\qquad
 (t-\lambda)^2\sum_{f\ne e}d_f^2\le B_e/2,\qquad
 (t-p)^2\le B_e/2 .
\]
用 CoverTransport.md 的单调联合分布，对应的两个配置在坐标 \(f\) 上不同的概率即 \(d_f\)。故 \(\operatorname{TV}(P_G,Q_G)\le\sum_{f\in G}d_f\)，于是
\[
 \sum_G\operatorname{TV}((R_t)_G,(R_\lambda)_G)^2
 \le b(t-\lambda)^2\sum_{f\ne e}d_f^2\le bB_e/2.
\]
在组下标上用二范数三角不等式即得 (2)。

## 三　可直接做加权匹配的检验

给每个剩余玩家 \(k\) 收集原来连接 \(i,j\) 的至多两条边，记为 \(L_k\)。任取剩余玩家间一个匹配 \(M\)。每个 \(kl\in M\) 可把 \(L_k,L_l\) 和原 \(kl\) 边一起装入一组（若原边缺失则省去）。未匹配玩家的外边组可另交给任意剩余伙伴，不必加入已配组，因为每个未匹配玩家都不是已配边的端点。于是赋权
\[
 w_{kl}=\operatorname{TV}\big((R_\lambda)_{L_k\cup L_l\cup\{kl\}},
                      \pi_{L_k\cup L_l\cup\{kl\}}\big)^2
\]
时，最大权匹配必须满足
\[
                   \max_M\sum_{kl\in M}w_{kl}\le(3+\sqrt5)B_e .
\]
无边的组权取零。权只涉及至多五枚原比特。若 \(\alpha,\beta\) 很小，所有这些互不交叠的重接所得总偏差也必然很小。这里没有假定全体玩家能够使用公共开关。

**范围。** (1) 是多名玩家可同时更换策略时的必要条件，没有证明每个非构造剖面必违反某次重接。资料见 [GitHub main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303) 与 [Wang 的先验结果](https://doi.org/10.5281/zenodo.25133650)。
