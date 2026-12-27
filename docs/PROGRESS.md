# matching_pennies 进度

台北时间 2026-12-27。仅在指定笔记本 WSL2 槽位做数学计算，Mac 用于文本、SSH 回收及指定入队命令。07:30 停开长计算，07:50 前结束。

## 交付摘要

**五人原题已给出数学及整数证书。一般奇数 n≥7 的等式仍未解决，未找到反例。** [题面快照](Statement.lean) 的原始占位保留，不在任何证明依赖中。

| 范围 | 结果及独立复核 |
|---|---|
| 完整五人游戏 | [FivePlayers.md](FivePlayers.md) 和 [结构入口](replay_five.sh) 已 PASS。唯一根满足 2x⁵=(1−x)³(1+2x)²，v₅=2x⁵/(1+x)，有理隔离区间为 (0.13907686438003851829594, 0.13907686438003851829595)。forcedC、forcedB、ztail 三批浅层被抽查。 |
| 任意奇数 n≥3 | [Gap78.md](Gap78.md) 已 PASS。2ⁿHT≤39/50，故 vₙ≤√(39/50)·2^(−n/2)。[14 个检查器的重放](replay78.sh) 已独立 PASS。 |
| 一般图类 | [Sparse13.md](Sparse13.md) 已 PASS。一个奇分支满足 2M−k≤13 即有题面上界，故总边数≤(n+13)/2 的受限游戏达到构造值。 |
| Lean 与极小极大 | [IntegerBound.lean](IntegerBound.lean) 的纯自然数等价式、[Pareto.lean](Pareto.lean) 的双列支配、[Critical.lean](Critical.lean) 的共同乘子、[GameDual.lean](GameDual.lean) 的三角形对偶、[ReverseGame.lean](ReverseGame.lean) 的反序值均已独立 PASS。没有把五人上界、稀疏图覆盖或显式 39/50 常数译入 Lean。 |

[小型复核包](MatchingPennies-39over50-Lean.zip) 含 16 个 Lean 证明模块、题面及一般界的 14 份检查器和配套日志。包内 [合订稿](UniversalBound.md) 将原有分段论证集中阅读，五人、稀疏图的大型搜索附件留在本目录。较早的 [RESULT.md](RESULT.md) 是 07:31 送审索引，未改动其历史上界，最新结果以本页和 [Gap78.md](Gap78.md) 为准。

## 按时间记录

- 02:50　经 GitHub 连接器读取 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)，回收原文 `Statement.lean`，WSL2 上 git blob 为 `8bd5eb84be92ba21c6ce176862dd3f70d96d6717`。原文末尾含待证占位。对照[问题页](https://lefttosolve.com/p/matching-pennies-pairwise-shared-dice)及[原论文 §§3,6](https://arxiv.org/abs/2601.18303)，本题优化 a,p，强于原奇数猜想的构造。
- 02:54　已确认笔记本 Lean 4.33.1 + Mathlib 可用。先封闭右侧极值，再研究任意可测策略。尚无独立审结。
- 02:55　送审 `matching_pennies-benchmark`（精确证书）。给出全体 m≥1 构造族最优根、五人固定三人策略的 LP 鞍点和七个有理区间。五人目标在 (0.13907686438003851829594, 0.13907686438003851829595)。
- 02:59　送审 `matching_pennies-scalar-lean`。笔记本以 `-j1 -DautoImplicit=false -DwarningAsError=true` 编译 `Scalar.lean`，`benchmark_max` 公理输出为三条标准公理。与题面左侧的联系另证。
- 03:03　送审 `matching_pennies-main-lower`。单文件 `Construction.lean` 已包含标尺，在 main 原定义上证明 `main_lower` 与 `remaining_iff`，编译日志三标准公理。一般可测剖面的上界仍待证。
- 03:04　送审 `matching_pennies-odd-cycle`。可测策略若共享图有一个最大度至多二的奇数阶分支，则最小胜率不超题面右端。短环加一对的注入证明见 `OddCycle.md`。
- 03:09　主下界取得审核 PASS。送审 `matching_pennies-five-search`。五人 10000 个起点双人策略块搜索使用整数概率质量和有理凸包，未发现反例。非穷举。
- 03:10　送审 `matching_pennies-pair-saddle`。最优构造与正面概率 p 的魔鬼构成分散式纳什均衡，允许任意双人联合偏离。全队先给魔鬼分布的极小极大值为 1/2，不能交换次序。
- 03:13　送审 `matching_pennies-and-five-windmill`。四环凸消边与共顶点三角形严格改进，给出五人任意图 AND/统一反色 OR 类上界。
- 既有工作见 [Wang 的偶数最优与奇数反例](https://doi.org/10.5281/zenodo.25133650)，经审核组提示列入归功。这里针对优化后的奇数问题。
- 03:18　送审 `matching_pennies-one-hub`。奇数分支中至多一个度>2的玩家时，可测策略全解。另送审 `matching_pennies-read-two-lean`，`Finner.lean` 证明原定义下带私人噪声的乘积上界及一般上界 √((1/2)^n)。
- 03:21　送审 `matching_pennies-two-hubs`。若奇分支恰有两个高度点，可剥离偶数个低度点并化为同色 AND。五人时此类已封闭。
- 03:27　送审 `matching_pennies-five-seven-edges`。五人至多七条实际共享边，除解析情形外 18 组表用有理二分验证内点必要条件不成立，最深 23 层。八边同类计算进行中。
- 03:30　队列显示 benchmark、scalar-lean、main-lower、odd-cycle、five-search、pair-saddle、and-five-windmill、one-hub、two-hubs 已由独立审核标为 PASS。均有各自范围，未声称主定理。
- 03:32　送审 `matching_pennies-five-eight-edges`、`matching_pennies-boxes-integrity`。新增 721 组，10,155,711 节点，最大深度 27。审核队列已将七边、八边、附加结构检查均标为 PASS。
- 03:41　送审 `matching_pennies-equal-bias`。完全五人图无强制边同偏置时，上界为 279/2048。用似然比排除一段非同偏置驻值邻域，尚非任意偏置。
- 03:45　送审 `matching_pennies-nine-free`。九边图全自由型 216000 组表按图自同构与翻色化成 9403 类，任意偏置的驻值二分均闭合，前缀文件已回收。其余九边表仍在同一进程依序跑。
- 03:49　送审 `matching_pennies-conditional-pairs`。一般可测策略的成对二范数损失与保留中心的配对判据，限于充分条件。队列显示同偏置和九边全自由批次已独立 PASS。
- 03:53　送审 `matching_pennies-two-hubs-all`。新二阶扰动给出悬挂三角形辐边概率 ≤2/3，两个不交组推出 2^n HT≤405/896，补齐任意阶至多两名高度点奇分支的上界。
- 03:56　送审 `matching_pennies-three-and`，队列已独立 PASS。排除共中心双悬挂三角形，任意阶纯 AND／整体反色 OR 奇分支可有三名高度点。
- 03:59　送审 `matching_pennies-ordered-norm`。以任意有序分组的积分算子乘积给出一般可测策略上界，含两对与单人核的判据。配对条件判据已独立 PASS。
- 04:01　送审 `matching_pennies-mixed-core`。任意混合最少活边极大反例的每个奇分支含 h≥3 个高度点，人数至多 h²+4h。此为必要条件。排序算子界队列已独立 PASS。
- 04:03　送审 `matching_pennies-pair-necessary`。任何最少边极大解的共同双人鞍点、有限最小割 LP、偏置混合 Hessian 与正相关条件。
- 04:04　九边图全批次完成，WSL2 单进程用时 30m24s。177 种边型、28,443 组表，0 个 open。立即回收后送审 `matching_pennies-five-nine-edges`。五人尚缺完整十边情形，已开始联合表筛的短试验。
- 04:05　送审 `matching_pennies-audit-nine` 与 `matching_pennies-ten-counts`。九边合计 1,634,991,725 节点、最大深度 35，日志结构检查拒绝 6 次篡改。十边计数为 119 个边型、3,803,822 个表轨道。混合奇分支规模限制已独立 PASS。
- 04:09　十边全自由联合分支送审 `ten-same-half`、`half-proof`、`ten-minority-one`、`ten-adjacent-two`、`ten-star`（均有 matching_pennies- 前缀）。其中 tiny.log 覆盖 0、1、3、7、15，均无未决盒。余下 13 种形状正在笔记本单进程运行，未决盒另存。
- 04:11　审核独立 PASS 九边图 28,443 组全重放、九边日志核验、十边计数及任意阶双人鞍点必要性。已送审 `forced-order` 与 `ten-intersecting`。仅验证机由独立审核侧使用，本槽未登录。
- 04:13　本槽首次 13 形状试算到 28 时，浅层权重网格在同一偏置盒下产生百万级待定策略。核对 WSL 当前目录、可执行文件、标准输入与输出后仅终止本槽该次试算，保留前四形状的完整记录，改用精确权重区间。
- 04:14　送审 `ten-first-deep`，掩码 19、20、21、23 的 187 个深层盒均已严格闭合。另送审 `ten-shapes`，同色四环与混合点限制后共 30 种边型、8274 个半盒，其中无强制边 18 个。
- 04:15　送审 `ten-deep-proof`。权重筛改为角点阈值区间精确比较，28 号形状转为 11,176 个深层盒。星形族、相交族及强制偏置次序已独立 PASS。
- 04:16　送审 `independent-neighbors`。独立集的邻居不足时立即严格低于标尺，等数时可抽成独立对，混合奇分支人数≤6h−3。
- 04:17　送审 `opposite-petals`，双翼驻值要求与正关联矛盾，排除同中心异色悬挂三角形，人数进一步≤4h−1。
- 04:18　掩码 28 经精确权重重跑，浅层 4,715,115 节点，11,176 个深层转交全部闭合并送审 `ten-mask28`，后获独立 PASS。其余 8 种全自由偏置形状正用相同整数方法处理。
- 04:22　送审 `cover-transport`。以精确 LP 运输两种成功条件分布，并给出奇数人数的边覆盖导数下界。已独立 PASS。首批深层盒、30 型计数、深层证法、独立集界及双翼排除也已独立 PASS。
- 04:25–04:28　送审 `variance-stability`、`reciprocal`、`bounded-core`。二元策略达标时，单边方差缺口总和<13，至多 55 名玩家没有互选。允许每列损失相对 ε，即可仅保留 55+3744/ε² 人，其余抽为同偏置独立对。这里尚有误差。
- 04:30　方差估计、互选上限与有误差归约三项已获独立 PASS。送审 `odd-limit`，给出归一化奇数值极限为所有奇数阶归一化几何平均的上确界，以及显式 O(n^(-1/2)) 误差。未确定极限常数。
- 04:31　八种剩余全自由掩码浅层计算完成，送审 `ten-last8-shallow`。已独立 PASS，转交 108,181 个盒给深层求解。
- 04:34　送审 `free-matching`。奇数分支中的自由边若组成非空匹配，可同时消掉偶数人一侧的强制颜色并缩边。一般奇数极限及 O(n^(-1/2)) 速率已独立 PASS。
- 04:37　送审 `ten-last8-deep` 与 `ten-all-free`。最后 108,181 个盒全 closed，18 个偏置形状合计 99,735,260 节点。重放入口 TenFree.md，结构联查拒绝 13 个变造。尚剩含强制边的 29 型。
- 04:44　队列已独立 PASS 非空自由匹配排除及 108,181 个全自由深层盒。强制边旧试算 forcex 在第 33 型产生逾五百万待定盒。核对本槽 PID、目录、程序与标准输入输出后仅终止该次试算，未完成日志不作证书。开始测试共同乘子与合并决定位的新版本。
- 04:45　回收旧试算中完整的第 26、27、29、30、31 型前缀，送审 `ten-forced-first-shallow`。1242 个半盒、17,322,172 节点、184,067 个转交盒。浅层已独立 PASS，深层单进程正计算。
- 04:48　送审 `mixed-gap`。同一玩家的 A、B 强制边在任意奇数阶最少活边极大反例中，偏置差严格大于 3/25。用 4 次固定信号后的 Cauchy–Schwarz 与同一驻值乘子证明。
- 04:50　独立审核已 PASS 全自由 18 形整合与混合点偏置差 >3/25。送审 `poisson-pair`，相邻两个 AND 端点若无共同邻居，用新的独立边同步两侧的反面信号可严格改进。
- 04:53　送审 `bow-tie`，共点的两个强制三角形用乘积保持扰动排除度四中心。在纯 AND 分支中，中心的每条对边两端正面边际之和 >1。
- 04:55　送审 `pure-and-all`。AllAND.md 给出任意奇数人数、无图限制的纯 AND 及整体对偶类精确极值证明。第一枚 0 的条件分解得每人正面边际不超过乘子，三角形度二点的边际最小，再用 Hall 匹配与 Finner 排除其余图。此时等待独立全链审核，尚未覆盖一般混合策略。
- 04:59　旧深层第 157049 号盒达到 100000 节点预算，保留 open 标记，待逐项复算。
- 05:00　送审 `ten-forced-first3`，第 26、27、29 型的 118975 个转交盒已全部闭合。独立审核已 PASS 泊松配对、共点扰动、纯 AND 任意奇数阶上界完整证明。
- 05:02　送审 `conditional-stars`。任意可测策略若一奇分支在成功后每人分别所见的入边联合独立，则该分支全体入边联合独立，可从成功密度的乘积结构化为纯 AND。
- 05:06　逐人条件独立推广与第 26、27、29 型深层前缀均获独立 PASS。首五型旧深层共 184067 行，只有 157049 号一行达到预算，原始检查已按预期拒绝。
- 05:07　送审 `forced-rescue`。以整轴端点插值精确控制偏导，第 157049 号用 789 节点闭合，保留原始与重放记录。
- 05:08　送审 `ten-first5`。第 26、27、29、30、31 型共 1242 半盒，184067 个转交盒与补算结果联查全部闭合，合计 23548197 节点。开始运行余下第 33 型及更高编号的 13 型。
- 05:09　送审 `forest-reduction`，一奇分支中非乘积响应的玩家若诱导森林，其余玩家可逐边因子化，则按叶子逐次条件化可化成纯 AND；此项已独立 PASS。
- 05:10　第 33 型及以上共 13 个有效边型全部闭合，送审 `ten-ztail`。3837 个半盒，17118 个转交盒，合计 8365409 节点。第 6、7、8、12、13、15、20 型在跑。
- 05:14　队列已独立 PASS 整轴导数补算、首五强制型合并与后 13 型。五人十边已有 19 型复核通过，余 11 型。三高度点不带度二桥点的混合情形，已将一阶及二阶必要条件化为有理盒检验，准备在本次单进程完成后验证。
- 05:19　送审 `ten-c-shallow` 与 `ten-c-final`。第 6、7、8、12、13、15、20 型共 2329 半盒、99128 转交盒，深层 0 个 open，合计 50172839 节点。
- 05:20　送审 `three-wings`。三个高度点无桥点的同色、异色三翼分别用 4903、55721 个有理盒全闭合。
- 05:21–05:22　送审 `three-hubs-replay`、`three-hubs-all`。两个度二桥点的 78 种剖面全部 closed。ThreeHubs.md 合并两类，给出一奇分支至多三人度超过二时的上界，等待全链审核。
- 05:27　送审 `quadratic-extraction`。同时控制互选对的两个端点及其余人的投影方差，单次抽对相对损失 O(1/n²)，归一化值收敛 O(1/n)，允许两列误差 ε 时保留 O(1/ε) 人。未识别极限值。
- 05:27　送审 `ten-b-final`。第 2、3、4 型合计 700 半盒、18034 转交盒，合计 37490178 节点全闭。启动最后第 1 型 148 半盒。
- 05:32　队列已独立 PASS `ten-c-final`、`three-wings`、`three-hubs-replay`、`three-hubs-all` 和 `quadratic-extraction`。目前最后第 1 型浅层 93/148，深层待启。
- 05:34–05:36　独立审核已 PASS `ten-b-final`。送审 `conditional-matching`，给出逐端点条件常值概率的显式阈值，可无损消掉跨配对骰子，及每个中心的完美匹配排除判据。
- 05:39　条件配对化简独立 PASS。送审 `log-density`，最少活边极大反例每个奇分支有偏置加权的边数下界。若其非互选边的两个取值概率均有统一正下界，至少需 Ω(k log k) 边。
- 05:42　最后一型 148 个半盒浅层完成，用时 14m57s。送审 `ten-a-shallow`，97,434 个盒转交深层。
- 05:45　送审 `ten-a-final`。最后第 1 型 97,434 个转交盒无未决，浅层 78,717,040 节点，深层 494,616 节点。开始合并全部 K5 边型、半盒与深层输入，检查统一重放入口。
- 05:46　回收 K5.audit、replay_five.sh，送审 `five-complete`。FivePlayers.md 整合五人完整图任意可测策略的精确值。K5 共 30 型 8274 个半盒、298,523,539 个节点，合并后无未决。原始 open 行与补算均保留。统一入口正在 WSL2 实测结构模式。此为数学与整数证书，未声称五人 Lean 上界或一般奇数阶已解。偏置加权边数界独立 PASS。
- 05:48　统一结构模式耗时 1m54s，输出 check5.log，送审 `five-structure`。最后一型浅层已获独立全量重放 PASS。Lean 正尝试形式化任意可测策略到二点骰子的归约。
- 05:51–05:52　送审 `density9-tables`、`density11-tables`、`sparse11`。任意阶总边数不超过 (n+11)/2 或存在奇分支 2M−k≤11 时，279 组精确有理盒全闭。结论允许奇分支外有独立对。
- 05:54　独立审核队列已 PASS `ten-a-final`、`five-complete`。确认五人值精确区间及 K5 全覆盖。第 1 型浅深全量复算，审核意见注明 forcedC、forcedB、ztail 的浅层采用抽查，`five-structure` 单列。
- 05:58　送审 `rational-grid`。两列达到 2^n HT>8/13 时，经双副本谱与 Finner 估计，每边 2D+1 个有理偏置可达同时相对误差 9√n/(5D)。D=13 的图分批试算中，另有 26,657 组五人分支及 1,090 组七人或九人分支。两处 D 各按对应文稿定义。
- 05:59　`five-structure`、`density9-tables`、`density11-tables`、`sparse11` 均独立 PASS。送审 `density13-pilot`，2M−k=13 的两份输入与 236+50 组间隔抽样，全闭。尚非 13 全覆盖。
- 06:00–06:02　有理取整理论独立 PASS。送审 `finite-route` 和 `binary-lean`。Binary.lean 在原定义上把任意可测严格反例化到每骰两个取值，尚可包含私人随机化。笔记本单线程编译输出三条标准公理。下一份 Lean 正把胜率化为有限和、逐骰确定并排序。
- 06:05　送审 `pure-finite-lean`。PureFinite.lean 已依次形式化有限和、可测上确界取到、逐骰同向阈值、存在确定单调二元最优解、主命题等价于这些表上的显式多项式上界。六个定理三标准公理，依赖 Construction.lean、Binary.lean。纸面简化路线与 D=13 抽样已独立 PASS。
- 06:08　送审 `density13-free`。D=13 的五人九边全自由标记，9,403 个策略轨道按部分真值表放松，在 37 个对称半盒全部闭合。Lean 二元化与单调化在独立复编队列中。
- 06:10　送审 `density13-early`。五人九边第 1 至第 5 型共 806 个对称半盒全闭，全程只启动本槽位单个计算进程。
- 06:12–06:13　一次 Lean 重编外部终止，内存仍超过 12 GiB，无 OOM 记录。单进程重试成功，送审 `rational-lean`。Rational.lean 证明每个奇数 n≥5 的命题等价于仅检查有理偏置与有理标尺参数，公理为三标准项。
- 06:15　送审 `finite-q-lean`。FiniteQ.lean 的 ratBound_iff 已在笔记本 Lean 4.33.1 编译通过，依赖三标准公理。原命题逐 n 等价于无实数、无积分的 RatBound n，未证该全称不等式。启动 D=13 五人九边其余 56 型。
- 06:16–06:18　独立审核逐字节复算 PASS 第 0 至第 5 型。送审 `density13-k5`，五人九边 62 标记族、26657 个表轨道、14237 半盒、65229967 节点，最大深度 33，0 未决。开始 D=13 的 1090 组七或九人分支。
- 06:22　送审 `forced-cover`，所有奇数阶极大解的最少活边代表，配对外强制图有至多 165 人顶点覆盖，强制边线性多。共同乘子偏离 1/2 至多 11/(n−165)（n>165）。此项不约束剩余自由边。
- 06:23–06:25　`density13-k5` 已获独立全量重放 PASS。送审 `entropy-forest`，在给定成功列后，对任意森林的条件全相关量可同时求和。对任意玩家次序，前后两组所见比特在两列成功下的总变差均≤1/2 的玩家至多三名。
- 06:28–06:30　森林熵界与强制边 165 人覆盖均已独立 PASS。送审 `entropy-minimax`，证明 −log v_n=min_{两列可分编码} max_{t} [二元熵 h(t)+混合分布的全相关量]，极小值可在二元有向覆盖编码中取到。给定编码时内层为单变量凹函数，最优 t 即极小极大乘子。
- 06:31–06:34　熵极小极大式独立 PASS。送审 `entropy-rewire`，抽一对后任意外边重接的必要条件，给出单变量相对熵检验与每组至多五比特的最大权匹配界。
- 06:37　送审 `odd-gap`。OddGap.md 对任何奇数 n≥3 的任意可测策略给出 2^n HT≤15/16 和 v_n≤√15/4·2^(−n/2)，与人数无关地严格改进 Finner 上界。尚未达到题面标尺。
- 06:39　送审 `density13-k7`，D=13 的七或九人分支 1090 组、430530218 个节点全部闭合，最大深度 37，耗时 21m08s。多人重接检验独立 PASS。
- 06:40　送审 `sparse13`，Sparse13.md 合并两批及 D≤11 得任意 n 的 2M−k≤13 奇分支定理。replay13.sh structure 在笔记本重建两份配置输入、分组与树检查，用时 37.7 秒。full 为独立数值复算入口。
- 06:41　独立审核 PASS `binary-lean`、`pure-finite-lean`、`rational-lean`、`finite-q-lean`。五份依赖冷编 0 警告、leanchecker 均正常，内核重放 228 条、0 跳过。原题文件的占位未导入。`odd-gap` 一般 15/16 上界独立 PASS。
- 06:42–06:43　送审 `cross-cover-lean`、`gap90-box`、`odd-gap90`。CrossCover.lean 把主命题等价为两组二元配置的有向差覆盖不等式。Gap90.md 用每个中心的亲和系数和强配对边，将一般奇数乘积上界从 15/16 改进为 9/10，局部事实由三变量 64129 个整数节点证书支持。
- 06:45　送审 `integer-bound-lean`。IntegerBound.lean 已从原题逐 n 推到充要的纯自然数全称命题，两族配置满足交叉有向边覆盖，双方权重之较小者直接与显式整数标尺交叉相乘。标准三公理。
- 06:46–06:50　独立复核 PASS `density13-k7`、`sparse13`（两批逐字节重放，14,237+1,090）、`gap90-box` 及 `odd-gap90`。交叉覆盖与整数等价式等待独立复编。为加强至 7/8，核对本槽进程后仅终止运行过慢的 g875e.py 试算。所有未决试算不作证书。
- 06:52–06:53　送审 `gap875-box` 与 `odd-gap875`。改用成对核精确平方差，控制两端边际符号和二次误差。g875l.py 共 43,009 节点、最大深度 29，0 未决。Gap875.md 给出任意奇数 n≥3 统一上界 2^n HT≤7/8，等待独立复核。
- 06:55–06:58　送审 `split67`、`split67-sharp`、`three-trace67`、`odd-gap67`。强配对核的共同复制与三人分组四次矩给出 2^n HT≤6/7。Gap67.md 全证，局部 g67a.py 8111 节点及 tri67check.py 三式有理正系数。仍待独立审核。
- 07:00–07:04　独立复核已全部 PASS `gap875-box`、`odd-gap875`、`split67`、`split67-sharp`、`three-trace67` 和 `odd-gap67`。新送审 `split84`、`power84`、`mean-variance` 和 `odd-gap84`。Gap84.md 用排序方差与 8/5 次 Hölder 直接退回一人或三人，得到 2^n HT≤21/25。两份检查器 8697、8151 节点，等待审核。
- 07:05–07:11　`split84`、`power84`、`mean-variance` 和 `odd-gap84` 均独立 PASS。送审 `rigidity-lean`，笔记本单线程 Lean 4.33.1 已编译 Rigidity.lean，六项打印仅三标准公理，证明 Finner 正等号刚性及原定义的 value_strict_of_odd。交叉覆盖、纯整数等价仍在独立复编队列。另送审 `power83` 与 `split83` 两条单边估计。
- 07:12–07:14　送审 `heavy87`、`light91`、`const83`、`odd-gap83`。Gap83.md 用三次矩、弱边合并和三人内外随机性的两种矩得到 2^n HT≤83/100。独立复编已 PASS `cross-cover-lean`、`integer-bound-lean`。正在形式化最少活边代表的共同乘子。
- 07:17–07:18　送审 `stationary-lean`、`critical-lean`，共同乘子和驻值剖面等价式已在笔记本 Lean 4.33.1 编译通过，三标准公理。独立审核 PASS `split83`、`power83`、`heavy87`、`light91`、`const83` 及 `odd-gap83`。旧 const83.py 中 6 处 assert 在优化模式会跳过，独立审核另做显式 6/6 数值核对。留旧版，新增显式退出及系数输出的 arith83.py，送审 `arith83-hardened`。
- 07:23–07:24　优化模式加固脚本 arith83.py 独立 PASS。送审 mean-checked、proof-notes、game-dual-lean、pareto-lean。GameDual.lean 证明驻值代表的单轴对偶唯一性和候选三角形条件博弈的极小极大。Pareto.lean 证明任意可测两列可同时不降地化成单调确定二元表，涵盖非严格比较。笔记本编译通过，仅三标准公理，独立审核另计。
- 07:25–07:29　独立审核 PASS 校读补记与 mean-checked。送审 uniform-gap-lean、reverse-game-lean。前者给可测乘积逐 n 的严格界，后者证明魔鬼先报混合分布时反序值为 1/2 且与奇数阶原值严格分离。新送审 end82、weak90、cost82、odd-gap82。Gap82.md 在组内保留任意匹配，并用低值边相交和排序损失，推得所有奇数阶 2^n HT≤41/50。试验 try82、tryPower82 未闭，不用于结论。
- 07:29–07:30　六项 41/50 检查器在 WSL2 依次用 -OO 执行，6/6 与归档相同，耗时约 6 秒，送审 gap82-replay。end82、weak90 已独立 PASS。07:30 时本槽位无运行中的计算，已停止启动长计算。
- 07:31　独立审核已 PASS odd-gap82（41/50）、cost82、rigidity-lean。Rigidity.lean 的 value_strict_of_odd 已独立冷编和内核核验。写入 RESULT.md 作证明及复算导航。
- 07:32–07:36　独立审核 PASS 41/50 的全部 6 项复算和 result-index。仅做限时 5 CPU 秒的短有理判定，无长计算。送审 end80b、gamma87、split89、gamma96、cost80strict 和 odd-gap80，Gap80.md 改进到 2^n HT≤4/5。固定合并组排首位、排除七种情形，五人只用四条组内边的谱质量和及二副本矩。试算 end80、split88 未闭，cost80 初稿有整零参与除法，全部不用，常数以 cost80strict 的分数余量为准。
- 07:36–07:39　独立审核已 PASS odd-gap80（4/5）及配套证书，送审 ang79、gamma95、cost79、odd-gap79。固定首组再保留与其余输入的混合投影质量，七种排序损失均用有理数比较，得 2^n HT≤79/100。
- 07:40–07:43　独立审核已 PASS odd-gap79 及有关单边与常数程序。新增并送审 sum93、gamma85、spoke80、spoke78b、cost78 和 odd-gap78（Gap78.md）。组内保留一对时可把其 d_e³ 与其他人的二副本因子同时放入乘积。任意奇数 n≥3 的新送审界为 2^n HT≤39/50，不依赖五人枚举。尚待独立核验，不作自审结论。所有短算均限制为单进程 CPU 至多 5 秒。未闭的门槛试算不作证书，正式依赖见 Gap78.md 第 6 节。
- 07:43–07:45　已独立 PASS odd-gap78（V03 B71，逐节核对 2^n HT≤39/50）和 gap78-replay（V05 B53，-OO 14/14 逐字节一致），全部新增的五份局部附件亦 PASS。笔记本 replay78.sh 各项 CPU 限 5 秒，实测总墙时 9.571 秒。Stationary、Critical、GameDual、Pareto、UniformGap、ReverseGame 六份 Lean 全部独立冷编、leanchecker 与内核复核 PASS，至此各 Lean 审件已审结。显式 39/50 尚未形式化。
- 07:46–07:47　回传并排队 universal-manuscript 和 compact-kit。UniversalBound.md 合并正文与 A–D 四附录。MatchingPennies-39over50-Lean.zip 共 67 个条目，含 SHA256SUMS、16 个证明模块、题面快照、14 份检查器及日志。WSL2 打包时检查每个条目的内容和 CRC，再回传。小包仅作便携副本，不含五人和稀疏图的大树。SHA-256 为 df1fe2c8d653539e5b92629ca13aeea6c124c273a55bacd108ae9dc9bba9f6ab。pack78.py 是笔记本的构建记录，输入 handoff_UniversalBound.md 与 handoff_Gap78.md 分别为同名无前缀文稿的副本。复核直接使用包中 README.md。
- 07:48　已核对独立审核回执。五人的 five-complete 与 five-structure、稀疏图 sparse13、一般界 odd-gap78 与 gap78-replay，以及全部 16 个 Lean 模块均已独立 PASS。两份最新的汇编与分发副本另计，未据此增列数学结论。当前最小未决人数为 7。稀疏图界说明此时可能的严格反例至少要 11 条实际共享边，且每个奇分支至少 4 名玩家度超过 2。仍需处理高密度混合策略，或证明 IntegerBound.lean 的全称不等式。
- 07:48　交付检查完成。最新回执中 matching_pennies-universal-manuscript 与 matching_pennies-compact-kit 仍为 PENDING，分别是已审结果的合订稿和分发副本。仅原题快照 Statement.lean 第 99 行保留原始占位。笔记本本槽运行锁已确认空闲，无遗留计算，未启动新的长任务。原始工作与送审记录均保留。
