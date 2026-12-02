# 独立 AI 数学审稿：finite curved defect 下一层 physical pin

最后核对：2026-12-02。Issue #138 / PR #274 / Wilson–Majorana / C15。
输入 pin：`c64603920bde112039193f27b9392c11a34f9faa`。
被审稿：`curved_pin_result.md`、`conditional_bad_radius.md` 及两份最终交付验证脚本。审稿者：独立 OpenAI Codex 子agent；父agent补充的实际调用配置为 `gpt-6.1-sol` / `reasoning_effort=high`，本子agent上下文未单独回显底层型号。这属于内部 AI 审查，不是外部人类评审或 Lean 形式验证。

## 结论与接受范围

手工核对未发现新定理 (6)–(12) 的实质数学错误。接受的窄范围是：从原 bare Wilson–Majorana、`W=0` 出发的一次实际 elementary `L=3` gauge stage，在原共同实质量区间及实际 admission 的交集内，原 body-normalized tagged posterior 所产生的零源 retained quadratic，与下一次 elementary `L'=3` 的实际 physical pin 之和具有所述正实部下界。

这一接受以稿件明确引用的既有 all-flat theorem 为输入；我核对了提供的输入文稿和来源定义，没有在本次审查中从头重建其完整 Haar/Pfaffian 定理。有限计算也不能替代该输入的手工解析证明。

曲背景扩展允许非零、非交换曲率，但要求：同一规范中总 target link tilt `a` 有限且满足 `βpa≤1/4`；或满足给定 flat-boundary、非 wrapping 有限立方体缺陷条件和 (12)。允许曲率显式随 `β` 收缩。外部体积可增大，固定缺陷预算类上的常数不变；缺陷数、半径或总预算不可无条件随体积增长。

**不接受**由此推导：一般非周期弱曲或 rough target 的同样 gap、任意多坏块免费、固定非零曲率低温极限、后续全 calendar、incoming effective interactions、完整 physical sources 的支持/导数估计、critical trajectory、C15/C16 完成或评分提升。conditional good-site posterior estimate 仍没有在一般目标类上闭合。

## 逐项数学核对

1. **逐历史负质量移位正确。** 使用原 path Poincaré `||u||²≤||Qu||²+27E`，`Qu=v-d` 给出 `||u||²≤2||v||²+2||d||²+27E≤2||v||²+54y`。Schur 恒等式因此给出
   `v* (Re G+6xI)v ≥3(1−54x)y≥0`。
   原区间 `x≤1/2592` 足以保证系数非负。此步骤无需 fine history 光滑，也不删除 tag。

2. **真实同质量 posterior tilt 正确。** `Block.lean` 中 `frames/connector/prediction/likelihood` 不依赖 target `V`；target 只经 `noise` 进入 density。`noise` 的 Haar normalizer 不依赖 `V`，同一 `m,β,J,p` 比较时完全抵消。对每个原 `(U,k)`，target log-ratio `ℓ` 满足 `|ℓ|≤βpa`，故 body normalization 后 `dν_V/dν_0≥exp(−2βpa)`。likelihood 的 hard zeros 在两侧一致。没有比较不同质量、没有重抽 tags、没有单独归一化某 tag 或 good sector。

3. **矩阵序比较正确。** 对逐历史正矩阵 `H=ReG+6xI` 作 posterior minorization，再减去固定移位，得到 (7)。不能直接把可能有负实部的 `ReG` 当作正矩阵，这里所用移位恰好修复该问题。

4. **physical pin 的归一化正确。** 既有 `next_pin_at_twisted_zero.md` 给出的 kernel 系数 `3` 与 dilation `1/√3` 使加入当前 quadratic 的量恰为 `Q'^TQ'`。`Q'` 的 `1/9` 系数、81 sites 和最长路径4均一致。一般曲场只需 `||Q'||≤1`，稿件未误用 coisometry。

5. **pin 误差的平方代价正确。** fundamental chord 到 adjoint operator norm 的因子2，配合至多4个 links，给出 `||Q'_V−Q'_0||≤8ε`。不同 centered blocks 不交，row Cauchy–Schwarz 的系数 `sqrt(81)/9=1` 不引入体积因子。由
   `||a+b||²−s||a||²+s||b||²/(1−s)=||sqrt(1−s)a+b/sqrt(1−s)||²`
   得到所述 Gram 比较。AP signs 在两目标相同路径上逐项相同，不改变 norm bound。

6. **数值常数正确。** all-flat 损耗 `562464S`、`17496x` 各至多 `1/1296`，因此 `δ0=1/648`。取 `s=1/2` 时，`βpa≤1/4` 给出 minorization 至少 `1/2`；`ε≤1/576` 的 pin 损耗为 `1/5184`，质量损耗 `3/22674816<1/5184`，故最终下界至少 `1/2592`。逆范数结论来自有限维严格 accretivity。

7. **非交换立方体规范几何成立。** 每个 coordinate-path elementary swap 的误差是某个 conjugated plaquette；fundamental chord 的 unitary invariance 和 telescoping 足以逐次相加，无需 Abelian Stokes。内部 link 需至多 `3r` 次交换。边界顶点有全边界 monotone 路径；坐标段置换的保守上界为 `6r²` faces，因此 `d(τ_z,I)≤6r²w`。原边界 links 为 identity，这个条件不可删除。跨 B 边的误差为单个边界端点规范变换；内部 link 和跨边界 link 统一受 `6r²w` 控制。

8. **缺陷支撑和体积常数正确。** 所有可能改变的 positive bonds 均与 B 相接。以“起点在B”和“起点在外、终点在B”计数，至多 `4(r+1)^4+4(r+1)^3≤8(r+1)^4`。故 `a≤48r²(r+1)^4w`；(12) 正好蕴含 (8)。多个不交 collar 的缺陷要付总和预算，稿件已明确。

9. **holonomy、frame 和规范恢复。** 全局平坦背景无需 trivial holonomy；contractible lifted collar 内可平凡化。对 target 的有限支撑 periodic gauge transformation，可以选 fine gauge transformation 在嵌入 roots 上取同值，并任意补全（例如各前层 cell 内常值），从而应用 `Covariant.lean` 的 `covary`。fine Haar、Wilson action、原定向 Pfaffian和物理 `Q` 的协变性一并给出 retained operator 的 unitary conjugacy。规范变换只作用 color，thermal spin seam 不改变；若使用 seam relocation，应配对重相位所有 fine/coarse fields 和 `Q`。

## 要求完善的文字

这些要求用于使现有正确证明可逐行复核，不改变技术路线：

- 已修正：明确 `τ_z` 的乘法方向，把 z 的颜色运回0，使 `g_z=τ_z` 与 `V^g_xy=g_xV_xy g_y^{-1}` 相容。
- 已修正：写出 `H≥3(1−54x)y≥0`，使 `6x` 移位与质量范围的联系显式可见。
- 已修正：说明 periodic coarse gauge 可提升到 fine cells，并连同 fermion `Q` 使用 gauge covariance。
- 已核对调用归属：父agent提供实际 spawn 配置，稿件可据该工具记录署名 `gpt-6.1-sol/high`，而非由模型自身名称推断。

## 补充审查：conditional 坏区半径定理

已独立审查 `conditional_bad_radius.md` §§1–4。主推导及常数未发现硬伤，接受其为明确依赖未证明假设 (P) 的条件命题。

- 任意 history 的 root averaging error `18 sqrt(E_X)` 是保守有效的；五项平方估计与每 cell 八次粗边 incidence 给出 `40||d||²+14175 E_f≤28350y`。长3的正向 root-to-root paths 使用互不重叠的 fine edges，周期 seam 仅保留 unitary sign。
- good next block 的局部 Poincaré 使用同一个实际 `Q'`。对 deterministic `v`，posterior RMS 假设 (P) 的误差系数为 `2·27·4=216`；`τ²≤1/432` 可吸收一半 `||v_G||²`，因此 `3061800` 正确。这里没有把随机 inverse vector 放进 deterministic-vector RMS estimate。
- 幅度梯度只用 reverse triangle inequality，允许 arbitrary/noncommuting transport。坏区路径估计得到 `56700 RK E y`；`κ=1020600(1+2M)+18900 RK` 正确。最终 pin coefficient 的剩余非负性由 `κ≥1020600(1+2M)` 保证。
- 已在最终交付修正两项量词：路径可取 simple paths，或让 `K` 计数总穿越次数；否则自交路径会在 Cauchy–Schwarz 后漏计 multiplicity。另，固定质量 `x` 的 (P) 只支持该质量点；要得到整个 signed interval，必须在该区间逐质量成立且常数统一。已核对最终交付：simple paths/loop erase 和逐质量 uniform (P) 均明确写入，无待修项。

这一条件 theorem 不供应 (P)，不把 positive-density good roots 换成 bounded bad radius，也不从小曲率自动推出 posterior moment。局部 resampling 的 boundary action expense 尚未克服；没有实际 gap failure counterexample。

## 本次已读取的源与验证边界

已读取 固定源输入的 `{AGENTS,NOVEMBER-CONSTRUCTION-PRIORITY,COORDINATION,CONTRIBUTING}.md`；逐项核对 `next_pin_at_twisted_zero.md` §§1–4、`signed_mass_composed_window.md` 的原标量/能量及负质量移位、`actual_local_rms_bridge.md` §§1–3、7、`coarse_lift_reference.md` §§1、2、5，及原 October `Block.lean`、`Covariant.lean`。

已独立执行 `python -I -B outputs/verify_curved_pin.py`，退出码0，5276项 exact checks 通过；`r=2` / `r=3` 非交换 rational quaternion fixtures 分别检查432 / 1280条 incident bonds。已通读脚本，其用途确实限于有限曲率/规范几何、路径面积、edge 数、代数常数、physical pin 系数和负控制；没有进行真实 Haar posterior 积分。有限 exponential partial sums 也没有被误标为全阶解析证明。

已独立执行 `python -I -B outputs/verify_bad_radius.py`（最终交付版本；亦重放其最初草稿），退出码0，259项 exact finite controls 通过。已通读该脚本，只验证 centered block normalization、period-six root-path counting、能量/质量常数和 factor-2 regression；未验证 (P)。period-six 检查并未实例化 October 全部 patch margins。

没有执行 Lean 编译，没有把 script passing 称作 Haar posterior 或体积统一性的形式证明。

