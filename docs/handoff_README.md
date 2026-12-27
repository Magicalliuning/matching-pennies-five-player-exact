# 双人共享骰子的 Matching Pennies

这是 2026-12-27 的小型复核包，包含一般奇数阶的乘积界和本批 Lean 4 证明。无须五人全图枚举即可检查乘积界。一般奇数 n≥7 的题面等式仍未证明，也没有得到反例。

## 一般奇数阶上界

对奇数 n≥3，任意可测私人随机策略的两列概率满足 2ⁿHT≤39/50，故 vₙ≤√(39/50)·2^(−n/2)。

* [合订稿](UniversalBound.md) 含正文和四个证明附录。[送审原稿](Gap78.md) 对应独立核验项目 matching_pennies-odd-gap78。原稿中通向较早版本的交叉引用使用完整工作目录，本包中对应推导统一收入合订稿。
* 在独立的 Linux 复核目录运行 `bash replay78.sh`。脚本依次用 Python 标准库重建 14 份日志并逐字节比较，需可读 /proc/meminfo、至少 12 GiB 可用内存。每项 CPU 上限 5 秒，慢机上限时失败不表示数学反例。手工逐项命令见合订稿第 6 节。
* [重放记录](recheck78.log) 对应 matching_pennies-gap78-replay。核对文件完整性可用 `sha256sum -c SHA256SUMS`。哈希不代替数学审核。

## Lean 证明

[main 快照](Statement.lean) 的原始占位保留，未被任何证明导入。已验证版本是 Lean 4.33.1，使用配套 Mathlib，包内不含工具链或编译缓存。可在已编译 Mathlib 的独立环境将当前目录和依赖纳入 LEAN_PATH 后按下列顺序逐文件编译。每个模块均有同名日志。
 
```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 RAYON_NUM_THREADS=1 LEAN_NUM_THREADS=1
for name in Construction Binary PureFinite Rational FiniteQ CrossCover IntegerBound Rigidity Stationary Critical GameDual Pareto UniformGap ReverseGame Scalar Finner; do
  nice -n 19 lean -j1 -DautoImplicit=false -DwarningAsError=true -o "$name.olean" "$name.lean" || exit 1
done
```

* Construction 给出构造族最大值和可测博弈下界。Binary、PureFinite、Pareto 的二元归约涵盖任意可测私人随机策略。
* IntegerBound 的 integerBound_iff 给出主命题与全称自然数加权覆盖不等式的等价性，未证明这条全称不等式。
* Rigidity、UniformGap 证明奇数阶的严格差距，显式的 39/50 常数由数学和有理证书支持，未译入 Lean。
* Critical、GameDual 对应最少活边极大解的共同乘子、单轴对偶和三角形条件博弈。ReverseGame 证明反序值为 1/2。Scalar、Finner 单独编译，与 Construction 有重复定义。

## 独立于本包的五人证书

完整工作目录另有 FivePlayers.md、K5.audit、replay_five.sh、Sparse13.md、replay13.sh。五人完整图的精确值在 (0.13907686438003851829594, 0.13907686438003851829595)。五人上界来自解析化简和整数分支，独立审核注明 forcedC、forcedB、ztail 三批浅层抽查。该证明与稀疏图的数值树不包含在本包。

资料见 [main 题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/matching-pennies-pairwise-shared-dice.lean)、[Dicey Games](https://arxiv.org/abs/2601.18303) 和 [Wang 的既有工作](https://doi.org/10.5281/zenodo.25133650)。
