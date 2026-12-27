# 五人九边的无强制边规范形

在 SevenEdges.md 的极大反例归约中，若五人有九条活边，原图必为完全图去一边。两端度三，其余度四。本批**只排除九条均为自由边**的规范形。偏置各自任意，不要求同分布。自由意味着没有任何边被全正强制为 1 或被全反强制为 0。

## 表代表

度三点只能用三位多数。度四点在输入权小于二时为零、大于二时为一，六个平局位中任选，去掉四张忽略一位的三位多数，余 60 张。故原始表有 \(60^3=216000\) 组。用图自同构及“所有输入与输出一起翻色”识别同一轨道。orbits.py 的 stabilizer 对每个保边型的重标号及是否翻色计算局部自由表真值的显式置换。canonf 只保留字典序最小的表元组。首个边型为全自由，正好 9403 个代表。每个代表由位集直接展开全部 \(2^9\) 个输入的两种成功指示值，写法等价于 profiles.py 的逐配置枚举。

## 整数区间验证

station_fast.c 为便携版，vector.c 为在笔记本上运行的单线程 SIMD 版。浮点数未参与任何判定。根及每次二分的角点分子与 SevenEdges.md 相同。下述第一层只是预先筛掉容易排除的盒，若失败则仍然继续分裂。在深度 26 以前，先验两列的各自最大值。再试一个或两个权重 \(a/32\)，若每个角点都有
\[
  a H_{\rm num}+(32-a) T_{\rm num}<\left\lceil139\cdot32\cdot2^d/1000\right\rceil ,
\]
就由凸组合排除。选哪个权重或哪个分裂轴不影响严谨性。分子至多 \(2^{25}\)，权至多 32，因此 32 位无符号运算足够。深度达到 26 后使用原本的两列、权重间隙、驻值乘子和面条件四步，64 位分子与 128 位交叉乘法，深度上限 48。日志字段依次是编号、是否闭合、节点数、最深层、未决叶数、八类剪枝计数。第 4 类保留为零。

## 复算

输入为 s9_free.txt，日志 station9_free.log。审核机可直接用便携版，速度较慢。也可在支持 AVX-512 的环境用 clang 和 vector.c。两版选择相同的轴和权重，应逐字一致。

```sh
python3 orbits.py 9 > all9.txt
head -n 9403 all9.txt > regenerated.txt
cmp regenerated.txt s9_free.txt
cc -std=c17 -O3 station_fast.c -o verify9
./verify9 5000000 26 < regenerated.txt > replay9.log
cmp replay9.log station9_free.log
```
至此排除该标准形下 \(H=T\ge139/1000\) 的内点驻值候选。九边中含强制边的部分单列，十边图不在本批结论内。

资料见[题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)及 [Wang 先验结果](https://doi.org/10.5281/zenodo.25133650)。
