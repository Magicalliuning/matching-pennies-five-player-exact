# 三人组加 m 对的精确标尺

对象是 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean) 右端。令 \(x=1-a\)，\(A=x^3,\ B=(1-x)^2(1+2x)\)，\(P(x)=2x^2/(1+x)\)。每个整数 \(m\ge1\) 有唯一 \(r\in(0,1)\) 满足
\[
A(r)P(r)^m=B(r)(1-P(r))^m=V_m .
\]
左式严格增、右式严格减，端点次序相反。去分母即
\(2^m r^{2m+3}=(1-r)^{m+2}(1+2r)^{m+1}\)。

**全局最优性。** 写 \(q=P(r)\)。若 \(x,p\) 两种胜率均大于 \(V_m\)，对各自与 \(V_m\) 的比值取对数，逐因子用 \(\log u\le u-1\) 得
\[
0<3(x-r)/r +m(p-q)/q,\quad
0<[-2/(1-r)+2/(1+2r)](x-r)-m(p-q)/(1-q).
\]
分别乘 \(q\) 和 \(1-q\) 相加恰等于零，矛盾。若两者均不小于 \(V_m\)，处处必须取等，故仅 \(x=r,p=q\) 达到最大值。端点至少一侧为零。这个上界仅用于给定策略族。

**五人 LP。** 固定 \(x\in(0,1)\) 时，行方一对选 H、T，列方魔鬼选 H、T，收益矩阵为 \(\operatorname{diag}(A,B)\)。双方选 H 的概率同为 \(B/(A+B)\) 给出鞍点与值 \(AB/(A+B)\)。这里只固定三人策略，不把整队的独立骰子策略集合凸化。证书在 \(r\) 的有理下端点处给出原始与对偶可行解，严格超过题面例子。

**复核。** 用 Python 标准库运行 `python3 verify_exact_rational.py benchmark.json`。核验器独立计算端点处的两种胜率，利用单调性包围 \(V_m\)，并测试六种篡改和负对照。生成器只用整数与有理数。五人有
\(0.13907686438003851829594<V_1<0.13907686438003851829595\)。
一般策略超过右端点足以反驳题面。

**既有文献与增量边界。** Yuanhongde Wang (2026-12-13), *"Pairwise Shared Randomness in Matching Pennies: The Even Optimum and an Odd Counterexample"*（[`zianyan233/dicey-matching-pennies-parity`](https://github.com/zianyan233/dicey-matching-pennies-parity)，[Zenodo DOI 10.5281/zenodo.25133650](https://doi.org/10.5281/zenodo.25133650)）已给出偶数最优及 LICS 2026 奇数猜想（Conj 36）反例（五人下界 `0.139070939...`）；本稿标尺 `V_m` 覆盖全体 `m ≥ 1` 精确最优根，且五人值严格更高（`0.139076864...`，见 `OddCycle.md`），一般可测策略上界仍开放。
