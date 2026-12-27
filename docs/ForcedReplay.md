# 强制边型的深度 30 联合分支复算

分支方法见 StationaryCuts.md、DeepBoxes.md、HalfBoxes.md。浅层 forceq.c 采用全部整轴、成对及逻辑蕴含检验。深层 refinez.c 从分母指数 30 的盒重建四列。每个前缀的 txt 是 allgroups.txt 中若干整行的原样子集。每个前缀有独立的日志和审计统计。

| 前缀 | 边型编号 |
|---|---|
| ztail | 33、34、36、40、44、47、53、57、76、77、83、84、100 |
| forcedC | 6、7、8、12、13、15、20 |
| forcedB | 2、3、4 |
| forcedA | 1 |

表中仅说明每个前缀的输入范围。应依各批实际回传的文件单独核验，表中列出并不表示每一批都已经完成。

在独立复验目录中令 f 为本批前缀。编译浅层的 clang 目标需支持 AVX-512。独立重放示例使用 ztail。

```sh
f=ztail
python3 families10.py 0 > groups_replay.txt
cmp allgroups.txt groups_replay.txt
clang -O3 -std=c17 -march=znver4 forceq.c -o check_forceq
cc -O3 -std=c17 refinez.c -o check_refinez
./check_forceq 30000000 8 0 10 0 replay.holes < "$f.txt" > replay.log
cmp "$f.log" replay.log
cmp "$f.holes" replay.holes
python3 make_refin.py groups_replay.txt replay.holes > replay.in
cmp "$f.in" replay.in
./check_refinez 100000 1 < replay.in > replay.deep
cmp "$f.deep" replay.deep
python3 auditplus.py "$f" > replay.audit
cmp "$f.audit" replay.audit
```

auditplus.py 从头重建全部局部合法表及偏置代表，检查每批描述子完整、每个盒出现在预定树中、所有日志无截断、每个转交盒都从属于正确的半盒且深层树完整闭合。全批合并时另验组号无遗漏、无重叠。

资料见 [题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)和 [Wang 的既有工作](https://doi.org/10.5281/zenodo.25133650)。
