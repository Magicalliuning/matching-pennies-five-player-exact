# 校读补记与复算说明

本页和新增程序保留各批送审时的原始文稿、日志与哈希。以下补充可同原稿一起阅读。

* **两个不同阈值。** [OddGap.md](OddGap.md) 首段的乘积反例可以先取两个不同的严格阈值。对积分分别减去各自阈值，再将 [Binary.lean](Binary.lean) 的 ordered_atoms 用在共同阈值 0。因为积分对常数平移，两个原始阈值同时保留。逐坐标迭代时用原来的有界函数，只有单轴取两点时才减去阈值。
* **人数范围。** [OrderedNorm.md](OrderedNorm.md) 首段描述原题的人数条件，但按序算子范数估计对任意正人数成立。每步都只把先前已经读到的坐标作为输入，空组坐标空间为常数，最后得到两列概率。三人时同样适用。
* **同偏置。** [EqualBias.md](EqualBias.md) 末段的同偏置 \(a\) 可在原偏置的最小、最大值之间取到，由两列沿对角线的连续性与相反单调性得到。邻域估计逐项用 \(|p_e-a|\le2/100,\ a(1-a)\ge2499/10000\)，共十项，故和至多 \(40/2499\)。这是较宽松的必要条件，任意偏置五人上界见 [FivePlayers.md](FivePlayers.md)。
* **共点三角形。** [BowTie.md](BowTie.md) §3 若有跨侧边 \(ac\)，同色四环可直接取 \(a,c,d,o,a\)，四条边依次为 \(ac,cd,do,oa\)。原列的 \(a,c,o,b,a\) 也使用了已知边 \(ac,co,ob,ba\)。任取一种均能排除 \(ac\)，所以 \(D_1\) 对应的外部输入不涉及 \(c,d\)。
* **悬挂三角形。** [TwoHubsComplete.md](TwoHubsComplete.md) §2 的 \(A,B,C\) 全为删去所列边后的交事件概率，均不作条件归一化。外接边 \(uv\) 为 0 时，\(u,v\) 自动覆盖，贡献 \((1-q)LA\)。为 1 时要 \(v\) 已覆盖，贡献 \(q[L(A-B)-CR]\)。两项相加就是 \(T=L(A-qB)-qCR\)。\(T>0\) 推出 \(A-qB>0\)，而 \(C\le A-B\)。固定两辐边之积后若偏置不同，沿减小其对数差的任意充分小扰动即可使两边之和变小，\(L\) 严格增大而 \(R\) 不变，所以内点局部极大要求两者相等。
* **赔率常数。** [OddLimit.md](OddLimit.md) §2 中 \(e^D<13/8\) 直接由 §1 所用 \(2^kHT>8/13\) 取倒数。仅有 \(D<1/2\) 不足以推出该数值。极限的较强误差界见 [QuadraticExtraction.md](QuadraticExtraction.md)。
* **形式化范围。** [Sparse13.md](Sparse13.md) 的组合覆盖和数值分支树，以及 [FivePlayers.md](FivePlayers.md) 的上界证书均未译入 Lean。其可测到有限的归约及驻值条件可另对照 Lean 文件。题面快照 Statement.lean 的占位保留，未被任何证明文件导入。
* **优化模式。** [arith83.py](arith83.py) 和 [mean_checked.py](mean_checked.py) 分别复算 const83.py 和 meanVcheck.py 的常数，所有断言改为显式条件失败，Python 优化模式也执行。前者增加齐次多项式系数输出与四项直接比较，使用独立的新日志。

出处见 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[Brice、Henzinger、Thejaswini 原论文](https://arxiv.org/abs/2601.18303) 与 [Wang 的先验工作](https://doi.org/10.5281/zenodo.25133650)。
