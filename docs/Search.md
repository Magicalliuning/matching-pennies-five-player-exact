# 五人双人策略块搜索

每边成功概率在 {0,1/64,…,1}。用两个 64 位无符号整数表示 H,T 的分子，公分母 64^10。乘积比较用无符号 128 位，最大为 2^120。枚举每个玩家对其余三条边的 20 个单调布尔响应，两个玩家给出 400 个确定性响应点。求东北侧上凸包，用双方共同骰子在相邻两点上取 65 个网格权重，保留改进。该搜索未枚举网格上非相邻点之间的混合。每次更新后重算全部 1024 个骰子配置作断言。

以固定种子从 10000 个偏置和单调表起点出发，每个模式最多 80 轮，先提升乘积，再提升最小值。mode 0、1 分别记录两个模式的终态纪录，2、3 限于互相确实读取的边构成连通图的终态。编号按 (01,02,03,04,12,13,14,23,24,34)，玩家真值表由其他玩家编号升序对应低位至高位。日志与 Python 逐条重算只确认记录的策略，不代表连续可行域或离散网格的穷举。没有发现超过标尺的剖面。

在独立审核环境可用 `clang -O3 -std=c17 blocks.c -o blocks`，`./blocks 10000`，`python3 replay_search.py search.log`。重算器独立解析状态、求两种全员胜率、检查连通性标注和递增纪录。重现轨迹及统计数应重跑 C 程序。

**既有文献与增量边界。** Yuanhongde Wang (2026-12-13), *"Pairwise Shared Randomness in Matching Pennies: The Even Optimum and an Odd Counterexample"*（[`zianyan233/dicey-matching-pennies-parity`](https://github.com/zianyan233/dicey-matching-pennies-parity)，[Zenodo DOI 10.5281/zenodo.25133650](https://doi.org/10.5281/zenodo.25133650)）已给出偶数最优与奇数猜想（Conj 36）反例；本搜索用于检验五人双人策略块是否存在严格超过本槽标尺 `V_1`（严格高于上述既有反例下界，见 `Benchmark.md` 与 `OddCycle.md`）的剖面。
