# 五人十边强制型，第 26、27、29、30、31 型

原始浅层的 1242 个半盒都完整结束。原始深层有 184067 行，序号从 0 开始，第 157049 行到达预算，未宣称原始日志全闭合。该行的转交盒经整轴导数界重建，789 个节点闭合，最大偏置深度 40。原始日志和补算日志各自独立保存，合并版仅将补算结果的序号恢复至原始输入行，检查所有键、预算和树。

## 复算入口

以下在独立复验目录运行。复制文件时保留原始证书用于 cmp，编译浅层需要支持整数 AVX-512 的 clang 目标。推理见 SevenEdges.md、DeepBoxes.md 及 StationaryCuts.md。

```sh
python3 families10.py 0 > replaygroups.txt
cmp allgroups.txt replaygroups.txt
sed -n '/^26 /p; /^27 /p; /^29 /p; /^30 /p; /^31 /p' replaygroups.txt > replay.txt
cmp origp.txt replay.txt
clang -O3 -std=c17 -march=znver4 forcex.c -o replay_forcex
cc -O3 -std=c17 refine.c -o replay_refine
cc -O3 -std=c17 refinez.c -o replay_refinez
./replay_forcex 30000000 8 0 10 0 replay.holes < replay.txt > replay.log
cmp origp.holes replay.holes
cmp origp.log replay.log
python3 make_refin.py replaygroups.txt replay.holes > replay.in
./replay_refine 100000 1 < replay.in > replay.deep
cmp origp.deep replay.deep
python3 rescue.py replay split
cmp origp.indices replay.indices
cmp origp.fixholes replay.fixholes
python3 make_refin.py replaygroups.txt replay.fixholes > replay.retryin
cmp origp.retryin replay.retryin
./replay_refinez 1000000 1 < replay.retryin > replay.retry
cmp origp.retry replay.retry
python3 rescue.py replay join
cmp origp.linked replay.linked
python3 auditplus.py origp > verify.audit
cmp origp.audit verify.audit
```

五类均属于有强制边的十边表，未涉及其余强制型。后三种文件保留同一键 31561，含义是组 30、半盒掩码 841。核验时不得跳过原始未决行或对其余行重新排序。资料见 [GitHub main](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[原论文](https://arxiv.org/abs/2601.18303)及[Wang 的先验工作](https://doi.org/10.5281/zenodo.25133650)。
