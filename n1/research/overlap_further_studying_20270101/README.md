# Archived SU(2) nonperturbative supercharge and lifting claims

**2 January 2027. The physical lift claims and the 62/100 self-assessment are withdrawn.** There is no active score. All physical conclusions in this directory are research drafts pending verification. This covers the claim of three nonzero maps, the ring relation in the physical theory and the survivor count through left weight 11/2. This notice takes precedence over older text and test names.

## 中文更正

我在此前的报告中，把程序预先指定的映射和依赖物理前提的推导说成了从格点理论算出的非微扰结果。这一表述有误。**我撤回本目录中关于物理超荷已经算出、三条 lift 均非零、物理环关系已经成立以及左权重至 $11/2$ 只剩 $1,S$ 的结论。** 原 62/100 是这份研究草稿的自评，现已停用。此次更正由 OpenAI Codex 自查作出，限于本目录，不涉及其他工作的结论或仓库正式评分。

### 程序的输入和输出

[程序](quantum_q.py) 采用已有的微扰 $Q_n$ 公式。开启 `--first-arrow` 后，程序加上形式项 $kE$，其中 $E(F)=X\lambda(F)$。$X$ 是给定的目标多项式，$\lambda$ 只选取特定分级，$k$ 保留为符号。程序没有从格点测度确定 $k$，也没有从该测度独立导出全阶微扰公式。对 $bb,bc,bbb,bcc$ 等短词，这一项仅凭字母数筛选就为零，不能用于判断物理超荷在这些算符上的作用。

[复查脚本](audit_scope.py) 给出两项可以重做的检验。

* 把[首条 lift 测试](test_np_first_physical.py)中的 $\xi$ 全部取为零，断言仍然通过。改错结合子的符号，测试随即失败。它检验了给定 $\xi$ 后的代数相消，无法区分物理 lift 为零和非零。
* 用 [Quantum-BPS-Ring 的原始证书](https://github.com/lbotao399-stack/Quantum-BPS-Ring/tree/86eeab26c07b5b144f67d4e5b7ebda3ff67b3b55/nonperturbative-lift) 计算，得到 $E(Y)=hX$、$E(X)=0$。普通外代数乘法下 $E(YX)=0$，但 $E(Y)X=hX^2\ne0$。这排除了把该映射直接当作这种乘法上的导子。这个检验没有做物理重整化和边界取商，不能据此否定物理 Ward 恒等式。

### 格点推导在哪一步仍需验证

[逆链变分](test_np_cubic.py)和[特定平坦背景上的零模饱和](test_np_ward.py)确有有限格点计算。[手征二点函数的扇区积分](pure-chiral.md)式 (7) 在所选定向下给出非负因子。要断言物理极限中 $\xi>0$，仍须核实[磁扭曲盒的统一正下界](magnetic-floor.md)式 (2)，并在相同裸参数和减除下核实[向物理真空的传递](magnetic-transfer.md)式 (4)、(6)、(8)。本次复查未能确认这条证明链，也没有得到 $\xi/\Lambda^6$ 的数值。

[首条提升的推导](first-physical-lift.md)在假定 $\mu(S,S)-\xi\,1$ 已属于 $q$ 的像空间后，用右逆选取 $x_{\mathrm{phys}}$。代回所得的等式无法独立测出 $\xi$。在所需原像、乘积和结合子恒等式成立时，可以推出 $qY_{\mathrm{sec}}=-\xi X$。这条条件推论仍可复查。将它用于指定的 $Y$ 还须核实归一化，后两条映射还依赖实际商空间中 $[X^2]$ 的非零性。**物理 lift 是否非零，在这项工作中仍未确定。**

## Evidence and historical files

* Read the [scope audit and counterchecks](AUDIT.md) for the distinction between the lattice calculations, the analytic proposals and the formal map.
* [Finite link test](test_np_cubic.py), [Ward and saturation checks](test_np_ward.py) and [control script](audit_scope.py) can be used separately.
* [Historical contents and replay instructions](HISTORICAL.md) preserve the old discussion, including superseded claims. [Original snapshot](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5144e83f245d0359161ae9d3c607e084c972946c/n1/research/overlap_further_studying_20270101).
* The [old rubric](np_score.md) and [archived evidence](np_evidence.json) are retained for traceability. [The checker](np_score.py) verifies file integrity only.

Task `305-further-studying-su2-20270101`, adjoint overlap, F02 and E12.2 applications. Operator Li Botao. Audit by OpenAI Codex. No change to the scientific ledger.
