# SU(3) 的四维 N=1 超杨–米尔斯构造 · 复核指南

本次提交有 103 项候选论证。正式分只计算独立复核通过、且所需上游已通过的项目。初次打包时通过 0 项。请在解压后打开 [复核索引](review.html)，或运行下方命令查询当前状态。

[独立跨模型交叉审核与修补报告](INDEPENDENT_CROSS_AUDIT.zh.md) · [构造的目标和适用范围](proofs/ground.md) · [装配与取极限的顺序](proofs/join.md) · [计分约定](CONTRACT.md) · [迁移增量](migration.tsv) · [文献和版本](proofs/sources.md)

## 读分数

沿用 SU(2) Map 1.40 的 75 个父项和 103 个原子项。计分起点锁定在 d4968ea。每项同时要求原验收条款、父项的共同条件和迁移增量。沿用结果时，复核者须查明新对象、常数、定义域和极限顺序满足原定理的假设。通用定理本身不重复得分。各项只计一次。

| 组 | 原子项 | 分值 | 主要迁移问题 |
|---|---:|---:|---|
| A | 9 | 12 | 伴随八维，单个 Majorana 场，中心背景与指标 |
| B | 21 | 12 | 反射正性、秩二平坦联络、相互作用下的 Ward 标定 |
| C | 19 | 32 | 规范固定、八重态逐层积分、共同标架与误差 |
| D | 20 | 16 | 剩余质量、重构、完整局域可观测量和真空选择 |
| E | 24 | 20 | 新不变张量、接触项、反常与共同谱阈值 |
| F | 10 | 8 | 超荷、定义域、伴随、代数和整套构造的相容性 |

## 优先核对的步骤

1. **A09**　从[通量](proofs/flux.md)追到[光滑场上的指标](proofs/spectralindex.md)。核对由三阶中心背景到秩三提升的步骤、手征符号和 $\nu\equiv2q(b)\pmod6$。有限算例覆盖 729 个背景类，光滑极限仍须读证明。
2. **C16 与 C14.2**　检查[共同标架](proofs/repair.md)里自旋映射和参考投影是否使用同一细场，物理端是否保留原始投影。再查[连通分量估计](proofs/components.md)、[轨迹](proofs/trajectory.md)和[原始归一化](proofs/vacuum.md)中的常数能否控制无界层数。有限盒、两步积分的估计各有自己的范围。
3. **D01.2**　按[剩余质量](proofs/residual.md)中的顺序选参数。两种谱窗、Ward 读数、接触减除和空源分母都必须使用同一个 $m=a\rho$。先固定物理边长取连续极限，再放大边长。检查对角选取是否保留这些结论。
4. **E15.2 与 E16.2**　从[六个零模](proofs/sixmodes.md)、[三重插入](proofs/triple.md)和[非消失](proofs/nonzero.md)追到[下降论证](proofs/descent.md)。[共同正阈值](proofs/threshold.md)依赖这些解析输入。须在选定极限上证明同一个 $d>0$ 可用，才能在[接触项](proofs/family.md)中使用相应的低动量展开。
5. **F05 与 F10**　分开检查[无谱隙假定的滤波](proofs/filter.md)与[共同定义域](proofs/domains.md)，以及得到正阈值之后的[同半径乘积](proofs/sametime.md)。若前者借用了后者，须重开相关条款。最后检查 [F10](proofs/join.md) 的输入能否同时成立。

## 复算和记录

在解压后的 n1/su3 目录运行下列命令。前三条与引用校验只需要 Python 3.10 或更新版本的标准库。最后一条的有限检查还使用 NumPy 和 SymPy。

~~~sh
python3 -IB score.py --baseline
python3 -IB score.py
python3 -IB score.py --gate C16
python3 -IB audit.py --tree ../..
python3 -IB verify.py
~~~

独立复核者可用 score.py --list 取得每项的摘要值，逐条记录采用的命题、假设匹配、论证和异议。记录办法见 [README](README.md)。评审记录可以重开条款。文件、依赖图和算例检查均不能代替解析证明的审读。压缩包已完整包含全部直接引用的仓库文件与自包含紫外基础证明包（见[文献和版本](proofs/sources.md)，外部手稿依赖为 `0`）。
