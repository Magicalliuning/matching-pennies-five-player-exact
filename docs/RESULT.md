# 双人共享骰子的 Matching Pennies

**结论范围**　五人完整博弈已得到精确值。任意奇数阶已证明下界、若干图类的等式，以及无图形限制的乘积上界。**一般奇数 \(n\ge7\) 的等式仍未证明，也没有得到反例。** 本目录的证明文件没有宣称完成原题 main。

[GitHub main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean) 的本地快照为 [Statement.lean](Statement.lean)，Git blob 为 `8bd5eb84be92ba21c6ce176862dd3f70d96d6717`。快照保留原文末尾占位，所有证明都从不含该占位的定义出发。参见[问题页](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice)、[Brice、Henzinger、Thejaswini 的 Dicey Games](https://arxiv.org/abs/2601.18303) 和 [Wang 的偶数最优及旧奇数猜想反例](https://doi.org/10.5281/zenodo.25133650)。本题对三人组和配对两处偏置一并优化。

## 1　先读这几份

令 \(H=\Pr(\text{全正}), T=\Pr(\text{全反}), v_n=\sup\min(H,T)\)。每条无序边一枚独立均匀骰子，只让它的两端读数。题面允许可测策略和独立私人随机。令 \(n=2m+3,\ m\ge1\)。

| 结论 | 证明和复核入口 |
|---|---|
| 构造族的最大值 \(V_m\) 与 \(v_n\ge V_m\) | [Benchmark.md](Benchmark.md)、[Construction.lean](Construction.lean) |
| 原题五人完整图 \(v_5=V_1\) | [FivePlayers.md](FivePlayers.md)、[合并账目](K5.audit)、[复算](replay_five.sh) |
| 任意阶有一个奇分支 \(k\) 人、\(M\) 条实际共享边，且 \(2M-k\le13\)，则 \(\min(H,T)\le V_m\) | [Sparse13.md](Sparse13.md)、[Sparse.md](Sparse.md)、[复算](replay13.sh) |
| 所有奇数 \(n\ge3\) 的无条件上界 | [Gap82.md](Gap82.md)、[复算](replay82.sh)、[先前的 83/100 证明](Gap83.md) |
| 原题逐 \(n\) 等价于纯自然数全称命题 | [IntegerBound.lean](IntegerBound.lean) 中的 integerBound_iff |
| 候选策略的双人鞍点，反序极小极大和原行动次序的熵表示 | [PairSaddle.md](PairSaddle.md)、[GameDual.lean](GameDual.lean)、[ReverseGame.lean](ReverseGame.lean)、[EntropyMinimax.md](EntropyMinimax.md) |

各阶段送审流水和独立复核状态见 [PROGRESS.md](PROGRESS.md)，校读细节见 [ReviewNotes.md](ReviewNotes.md)。各代码同名日志为笔记本运行记录，独立审核以队列回执为准。

## 2　精确值和剩余差距

取 \(x=1-a\)，\(p(x)=2x^2/(1+x)\)。令 \(x_m\in(0,1)\) 为
\[
 x_m^3 p(x_m)^m=(1-x_m)^2(1+2x_m)(1-p(x_m))^m
\]
的唯一根，则两侧共同值就是 \(V_m\)。三人各对两枚独立偏置 \(x_m\) 的组内比特作 AND，其他 \(m\) 对各自复制一枚偏置 \(p(x_m)\) 的共享比特。讨论偏离时，需区分偏离人数和行动次序。

**五人。** \(x=x_1\) 满足 \(2x^5=(1-x)^3(1+2x)^2\)。在全部十枚骰子都允许使用的原模型中，
\[
 \boxed{v_5=x^3p(x)\in
 (0.13907686438003851829594,\ 0.13907686438003851829595)} .
\]
这是解析化简加整数分支证书。七、八、九边分别覆盖 18、721、28,443 组，完整十边覆盖 30 型、8,274 个半盒。十边合并后为 298,523,539 个节点，未决数为零。保留原始中止行与单行补算，见 [FirstForced.md](FirstForced.md)。独立审核五人汇总和结构均 PASS，审核注明 forcedC、forcedB、ztail 三批浅层为抽查。五人上界未译入 Lean，不能由一次结构检查推断数值树已全量重放。

**任意阶。** 若总共享边数至多 \((n+13)/2\)，恰可达到 \(V_m\) 且不能超过。还有两类上界，分别见[纯 AND 或整体反色](AllAND.md)和[一个奇分支中至多三人度大于二](ThreeHubs.md)。无图限制时 [Gap82.md](Gap82.md) 给出
\[
                 2^nHT\le41/50,\qquad
                 V_m\le v_n\le\sqrt{41/50}\;2^{-n/2}.
\]
乘积界控制的是几何平均。即使求出最佳乘积，也要处理两列是否平衡。[OddLimit.md](OddLimit.md) 和 [QuadraticExtraction.md](QuadraticExtraction.md) 证明 \(2^{n/2}v_n\) 沿奇数收敛，误差 \(O(1/n)\)，没有认定极限等于三人乘积最优值。

## 3　博弈论和搜索

* [Search.md](Search.md) 用 10,000 个起点做双人响应凸包和有理网格搜索，逐项整数复核纪录。未发现反例。五人上界使用单独的覆盖证明。
* [PairSaddle.md](PairSaddle.md) 覆盖任意两人同时更改可测策略。魔鬼以 \(p(x_m)\) 报正，三角形偏离者固定公共骰子后，在条件响应率 \(u,v\) 处的加权损失正好是
\[
 (1-p)^{m+1}x_m(1-x_m)\bigl(u(1-v)+v(1-u)\bigr)\ge0 .
\]
  这给出双人鞍点与分散式纳什均衡，无法排除任意多人联合偏离。魔鬼先公布混合概率 \(w\) 时，全队最优响应为 \(\max(w,1-w)\)，反序值 \(1/2\) 严格大于奇数阶原值。
* 原次序有另一精确公式。取两个配置分布 \(P,Q\)，每个玩家所见坐标上的两投影支持不交，\(R_t=tP+(1-t)Q\)。[EntropyMinimax.md](EntropyMinimax.md) 证明
\[
 -\log v_n=\min_{P,Q}\max_{0\le t\le1}
 \left[h(t)+\sum_e \mathcal H((R_t)_e)-\mathcal H(R_t)\right].
\]
  这里 \(h\) 为二元熵，\(\mathcal H\) 为离散熵。可取每边一个比特。附加必要条件见 [双人最小割与乘子](PairNecessity.md)、[熵与森林](EntropyForest.md)、[重接](EntropyRewire.md)、[强制边覆盖](ForcedCover.md)。

## 4　Lean 的证明边界

下表按依赖顺序读。对同名日志可检查打印的公理列表。分支起点是 [PureFinite.lean](PureFinite.lean)。[Finner.lean](Finner.lean) 和 [Scalar.lean](Scalar.lean) 各自独立，重复部分题面定义，不要把它们同 Construction 一起导入。

| 模块 | 所证结论 |
|---|---|
| [Construction](Construction.lean) → [Binary](Binary.lean) → [PureFinite](PureFinite.lean) | 原题构造下界、二点切片、求和公式、同时排序、存在单调确定二元最优表 |
| [Rational](Rational.lean) → [FiniteQ](FiniteQ.lean) → [CrossCover](CrossCover.lean) → [IntegerBound](IntegerBound.lean) | 严格反例可取有理数，消去确定表和分母，得到逐 \(n\) 充要条件 |
| [Rigidity](Rigidity.lean) | 若正负两列的 Finner 界同时正取等，则人数为偶数。对奇数 \(n\ge3\)，原值严格小于 \(2^{-n/2}\) |
| Rigidity → [Pareto](Pareto.lean) → [UniformGap](UniformGap.lean) → [ReverseGame](ReverseGame.lean) | 两列同时不降的归约、任意连续坐标单调目标的取到性、逐 \(n\) 存在 \(C_n<2^{-n}\) 使 \(HT\le C_n\)、反序值 |
| Rigidity → [Stationary](Stationary.lean) → [Critical](Critical.lean) → [GameDual](GameDual.lean) | 两列平衡、所有活边共用一个乘子、驻值归约、每条活边的对偶唯一性、三角形条件博弈的鞍点代数 |

五人和稀疏图的分支覆盖、统一界的显式常数以及可测双人偏离的完整切片论证由文稿和计算证书支持。Lean 中的三角形条件博弈从已经归约的两条收益式出发。

### 还差一个什么整数命题

令 \(A,B\) 是完全图上两个比特配置族。要求对任意 \(x\in A,y\in B\)，有向差集 \(\{e:x_e=1,\ y_e=0\}\) 的边覆盖全体顶点。取整数 \(0\le u_e\le d_e,\ d_e>0\)，令
\[
 W(A)=\sum_{x\in A}\prod_{e:x_e=1}u_e\prod_{e:x_e=0}(d_e-u_e).
\]
对所有整数 \(0\le r\le s,\ s>0\)，记 \(J=s(s+r),\ L=2r^2\)。所需的上界恰为
\[
 \min\{W(A),W(B)\}\,s^3 J^m
 \ \le\ \max\{r^3 L^m,(s-r)^2(s+2r)(J-L)^m\}\prod_e d_e .
\]
这里取最大值是因为沿 \(p(x)\) 一列递增、另一列递减，两列最大值的下确界正是交点值。Lean 已证明这条全称命题与 main 的等价性。参数分母无统一上界，所以它没有把一般证明变成有限次网格检查。

## 5　复算导航

在独立 Linux 复核目录中保留同名源码、输入及日志。只选所需入口，依次单进程运行。全部复算需相应硬件和充足时间。

```sh
bash replay82.sh
bash replay_five.sh structure
bash replay13.sh structure
# 另行执行全数值树复算时使用以下两行
bash replay_five.sh full
bash replay13.sh full
```

前一项逐字节比较六份小型整数或有理检查器的输出。两项 structure 核对输入生成和树记录，对应的 full 才重新运行数值搜索。编译选项和架构要求见 [五人文稿](FivePlayers.md) 与 [稀疏图文稿](Sparse13.md)。独立审核记录中，\(2M-k=13\) 的两批均已全量重放。

Lean 版本为 4.33.1。已编译 Mathlib 的路径及依赖须在 LEAN_PATH，另加当前目录。依赖先后见上表。各模块分别以 `lean -j1 -DautoImplicit=false -DwarningAsError=true -o Name.olean Name.lean` 编译。公理输出为 propext、Classical.choice、Quot.sound。独立冷编结果和待审文件分列在进度记录中。
