# 五人除完整十边图以外的精确上界

**定理。** 五名玩家的实际共享图只要缺任意一条边（两端中至少一人忽略该边），任意可测策略都满足 \(\min(H,T)\le V_1\)。此类中存在取等构造。特别地，严格反例若存在，在有限化与最少边化简后必须保留完整十边图。

## 证明与重放

SevenEdges.md 第一、三节把此类的极大反例归约到非退化单调二元表，\(H=T=v>V_1>139/1000\)，并有共同驻值乘子。至多八条活边的情况已由 SevenEdges.md 和 EightEdges.md 覆盖。九边时图是 \(K_5\) 去一条边。统一 A 型或统一 B 型用 Windmill.md 的五人定理。其余情况按下述枚举，不假定所有边自由。

按 scan.py 中 graphs[9] 的顺序，枚举 \(3^9\) 个 A、B、自由三色标记，取保图置换和同时翻色下的最小代表。对每一名玩家使用 SevenEdges.md 第一节的自由表限制，逐一枚举所有合格的单调布尔表。去掉有空菜单的型、统一 A/B 的型后，尚有 **177 个边型**。对每个边型，使用 orbits.py 枚举其稳定子群，包括保型的翻色与重标号复合。按实际邻边位置计算自由输入的置换，若翻色则将输入与输出一起取反，给各表元组取轨道中字典序最小的代表。即使两个代表偶然产生同一胜负串，也均保留。得 **28,443 组表**，首 9,403 组为 NineFree.md 的无强制边子批次。

各代表展开全部 512 个配置，1 为全正，2 为全反，0 为其他。对完整偏置立方体运行 NineFree.md 与 SevenEdges.md 的逐盒必要条件排除，前 26 层用 32 位整数快速筛，深层用 64 位分子、128 位交叉乘法。每组独立二叉树都必须为 closed，未决叶数为 0。程序无需接受任何外来浮点解。每条日志都可从对应胜负串独立重算。没有一组能容纳所需的内点驻值，故定理成立。

以下是复算命令。审核环境若支持 AVX-512，可用 clang 编译 vector.c 替代 station_fast.c，两者采用同一分裂规则。审查命令使用新文件名以保留原始记录。

```sh
python3 orbits.py 9 > regenerated9.txt
cmp s9.txt regenerated9.txt
cc -O3 -std=c17 station_fast.c -o verify9
./verify9 5000000 26 < regenerated9.txt > replay9.log
cmp replay9.log station9.log
head -n 9403 replay9.log > prefix9.log
cmp station9_free.log prefix9.log
```

**界限。** 此处没有假定完全图上必有一条边可消去。十条活边仍需单独处理。[GitHub main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)的下界见 Construction.lean。可测有限化沿用[原论文](https://arxiv.org/abs/2601.18303)的切片思想，偶数最优与旧奇数猜想的反例归于 [Wang](https://doi.org/10.5281/zenodo.25133650)。
