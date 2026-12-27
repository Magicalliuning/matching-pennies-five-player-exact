# 五人八边的增补证书

在 SevenEdges.md 的同一必要条件下，反设至多八条实际共享边的五人剖面可超标，取最少活边的最大剖面。若边数不超过七，直接用前一结论。八边时补图为两条边，或相邻或不相邻，原图度序只有 43333 与 44332。一种形状没有度二玩家，另一种含一名度二玩家，因此没有略去无低度点的八边图。scan.py 的下标 7、8 覆盖二者。

同一规范化与图自同构、翻色归约给出 44332 的 187 组和 43333 的 534 组非统一 A 表。统一 A 型由 Windmill.md 定理 A 处理。721 棵树均以整数检查排除内点 \(H=T\ge139/1000\) 且存在共同驻值乘子的可能。故五人至多八条实际共享边时，极大值恰为 \(V_1\)。未排除九、十条有效边。

复算入口与 SevenEdges.md 相同，命令改为
```sh
python3 prepare.py 7 8 > regenerated8.txt
cc -std=c17 -O3 station.c -o station
./station 200000 50 1 < regenerated8.txt > replay8.log
cmp regenerated8.txt s8.txt
cmp replay8.log station2.log
```
深度上限 50 时最大权重分量仍小于 \(2^{60}\)，交叉乘法小于 \(2^{120}\)。本结论使用 [Brice 等人的切片法](https://arxiv.org/abs/2601.18303)，另见 [Wang 的偶数最优及旧奇数猜想反例](https://doi.org/10.5281/zenodo.25133650)。
