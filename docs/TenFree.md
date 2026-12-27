# 五人十条边全部自由的精确排除

**结论。** 在任意可测策略中，反设五人主上界失效。选最少活边的二元单调极大解。NineEdges.md 已排除至多九边。若十条边中没有全正必为 1 的边，也没有全反必为 0 的边，则这样的极大解不存在。由此，五人严格反例若存在，化简后必须有强制边。下面的四批合在一起才覆盖所有无强制边的偏置。后续对强制边另行处理。

## 代表与分支

度四的每个玩家必须在输入权重小于二时报反、大于二时报正，六个平局位有 60 种合法的全依赖决定，见 SevenEdges.md、NineFree.md。按玩家重标号及正反全局翻色，将十偏置闭立方体切成 \(2^{10}\) 个半盒的 18 个轨道。每个代表允许独立选择全部合法表，不需要再次对表取轨道代表。famgen.py 只对偏置取代表。families10.py 对无强制边型生成同样的 18 个掩码，决定位顺序与 HalfBoxes.md 一致。

| 日志前缀 | 掩码 | 程序 | 每盒节点预算 | 深层调参 |
|---|---|---|---:|---:|
| tiny | 0、1、3、7、15 | fam | 5000000 | 无需深层 |
| free4 | 19、20、21、23 | farch | 50000000 | 4 |
| q28 | 28 | exactfast | 20000000 | 4 |
| last8 | 29、31、54、58、59、62、126、220 | exactfast | 30000000 | 1 |

HalfBoxes.md 说明部分表上界和角点分支，DeepBoxes.md 说明权重区间、导出与未定决定的驻值检查。前三批的转交盒数分别为 0、187、11,176，末批为 108,181。深层调参只改变选择偏置轴还是继续填表，不参与排除。浅层每一行都要求二叉树完整、预算未触及，导出的每个盒原样交给第二程序，深层每一行都必须为 closed。未定表的上下界与导数区间允许同时排除大量补全，因此无需直接枚举 \(60^5\) 组表。

## 复算

以下命令在独立审核环境中执行，工作目录应含所引源码与记录。浅层使用支持 AVX-512 的 clang 目标。编译后的向量仅指整数向量。建议将所有输出加新前缀，以保留原始证书。

```sh
python3 famgen.py > check_shapes.txt
cat small.txt free4.txt q28.txt last8.txt > check_partition.txt
cmp check_shapes.txt check_partition.txt
python3 families10.py 0 > check_groups.txt
cmp check_groups.txt allgroups.txt
head -1 check_groups.txt > check0.txt
cmp check0.txt trivial.txt
for f in fam farch exactfast; do
  clang -O3 -std=c17 -march=znver4 "$f.c" -o "check_$f"
done
cc -O3 -std=c17 refine.c -o check_refine
./check_fam 5000000 8 0 10 0 < small.txt > check_tiny.log
cmp check_tiny.log tiny.log
./check_farch 50000000 8 0 10 0 check_free4.holes < free4.txt > check_free4.log
./check_exactfast 20000000 8 0 10 0 check_q28.holes < q28.txt > check_q28.log
./check_exactfast 30000000 8 0 10 0 check_last8.holes < last8.txt > check_last8.log
for f in free4 q28 last8; do
  cmp "check_$f.log" "$f.log"
  cmp "check_$f.holes" "$f.holes"
  python3 make_refin.py check0.txt "check_$f.holes" > "check_$f.in"
  p=4
  if [ "$f" = last8 ]; then p=1; fi
  ./check_refine 100000 "$p" < "check_$f.in" > "check_$f.deep"
  cmp "check_$f.deep" "$f.deep"
done
python3 audit10.py
```

audit10.py 检查输入覆盖、盒身份、日志树结构和 13 个负对照，不能替代上述二分不等式的重放。对照 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)、[Wang 的既有工作](https://doi.org/10.5281/zenodo.25133650)。
