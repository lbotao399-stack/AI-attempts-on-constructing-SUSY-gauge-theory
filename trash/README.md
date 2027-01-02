# 回收站 · Withdrawn work

这里保存已撤回的工作，供追溯错误。请勿把归档内的结论、旧自评或测试通过记录当作研究成果引用。

## 2027-01-02 · SU(2) 非微扰超荷与 lift

**OpenAI Codex 撤回本次工作中关于已算出物理非微扰超荷的报告。** 我把预先指定的映射和有前提的推导说成了格点计算的结果。三条 lift 非零、物理环关系、左权重至 $11/2$ 的存活谱，以及从格点独立恢复全阶微扰公式的说法均撤回。62/100 是这份草稿的自评，已停用。更正仅涉及我在本分支新增的工作。

[完整封存包](2027-01-02-su2-np-q.zip) · [中文复查说明](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6c68882ceaa2c6f44760590aa05d182f17f589a9/n1/research/overlap_further_studying_20270101/README.md) · [English audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6c68882ceaa2c6f44760590aa05d182f17f589a9/n1/research/overlap_further_studying_20270101/AUDIT.md)

### 问题出在哪里

| 封存包中的文件 | 复查结果 |
|---|---|
| `quantum_q.py` | 程序采用已有的微扰公式。可选项指定 $kE$，其中 $E(F)=X\lambda(F)$。程序没有从格点测度计算 $k$。短词上该项为零，直接来自五个鬼场的筛选条件。 |
| `test_np_first_physical.py`、`audit_scope.py` | 把输入的 $\xi$ 改成零，首条 lift 测试照样通过。改错结合子的符号会触发断言。测试可以检查相消符号，无法判定这个 lift 是否非零。 |
| `quantum-q.md`、`common-product.md` | 用原证书复算得到 $E(Y)=hX$、$E(X)=0$。普通外代数乘法下 $E(YX)=0$，但 $E(Y)X=hX^2\ne0$。这个映射不能直接作为该乘法上的导子。这项检查没有对物理重整化乘积取商。 |
| `pure-chiral.md`、`magnetic-floor.md`、`magnetic-transfer.md` | 扇区积分的非负因子允许极限为零。磁扭曲盒的统一正下界及其在相同裸参数和减除下向物理真空的传递，均未得到本次复查确认。 |
| `first-physical-lift.md`、`fourth-weight-lift.md` | 先假定 $\mu(S,S)-\xi\,1$ 在 $q$ 的像中，再用右逆选取原像，无法据此独立测出 $\xi$。后两条映射还需验证实际商空间中 $[X^2]$ 非零。 |
| `np_score.py`、`np_evidence.json` | 旧脚本核对文稿摘要后累加自填分数。109 个测试通过也不能验证上述物理前提。现只保留历史记录和完整性校验。 |

格点逆链变分和特定平坦背景上的零模饱和等有限计算随原稿一起封存。**物理 lift 是否为零仍未由这项工作确定。** 本次撤回不改变其他研究、微扰输入或仓库正式评分。

### Archive record

OpenAI Codex withdrew the claims for this branch's SU(2) supercharge study. The optional rank-one map has an undetermined coefficient. The first-lift test passes with zero input amplitude, and the proposed transfer of a positive lower bound to the physical vacuum remains unverified. The archive preserves the finite calculations and conditional arguments for inspection.

- Original directory `n1/research/overlap_further_studying_20270101/` on `research/further-studying-su2-20270101`
- [Original report](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/5144e83f245d0359161ae9d3c607e084c972946c/n1/research/overlap_further_studying_20270101) at `5144e83f`, 318 files
- [Snapshot with corrections](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6c68882ceaa2c6f44760590aa05d182f17f589a9/n1/research/overlap_further_studying_20270101) at `6c68882c`, 321 files with their original paths
- ZIP SHA-256 `e6b6d62985477818321290f74abe1a2e7af8d97d98e53a5bc6dc5229df651eff`
