# 真实 tagged posterior 两项 barrier 的独立数学审查

最后核对：2026-12-02。Issue #138 / PR #274 / Wilson–Majorana C15，数学输入 pin `c64603920bde112039193f27b9392c11a34f9faa`。本文件由本聊天独立 Codex 子 agent 编写，实际审查模型为 `gpt-6.1-sol`、`reasoning_effort=high`。这是内部 AI 数学审查，非外部人类审稿、非完整 Lean 形式验证。仅在本地输出目录写本审查，未执行 GitHub 写入、push、评论或配置修改。

**结论：题述 root-orbit thermal lower bound 与单边 noncentral rough-target frustration lower bound 均成立。** 第一项的新下界为 `τ_b²≥3/(1+2βp)`，故 `(P)` 必须满足 `βp≥1295/2`。第二项在明确有限参数下给 `max_{b∈∂q}τ_b²≥49/256`。第二项阈值依赖固定环面的 `N_f`，不得称为体积统一低温定理。两项均没有证明实际下一层 pinned operator 无 gap，也没有反驳把粗缺陷及其 collar 排除之后的 exterior `(P)`。

## 1. 来源和对象

独立阅读了同父任务保存的 `Block.lean`、`Covariant.lean`、`next_pin_at_twisted_zero.md`、`actual_curved_periodic_entropy.md`、`actual_local_rms_bridge.md`，以及先前 `conditional_bad_radius.md`。本审查先完成独立数学核对，再完整阅读 `astra_local_posterior.md` 成稿；两份推导相互吻合。Astra 稿的 `(4a)` augmented joint 正确处理了 orbit conditional，并未错误地把原 posterior 与独立 Haar 的乘积当作 gauge-rotated posterior。一般角度公式 `(17)` 亦通过独立代数核对。

October 原始 [Block.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean) 定义完整 site/bond tag likelihood、prediction 和归一化 noise，`chosen` 对所有 tags 的和恰为一；[Covariant.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Covariant.lean) 的 `covary` 证明中逐 tag 给出 likelihood gauge invariance 和 prediction endpoint covariance。这比仅有 summed density covariance 更强，正是第一项需要的输入。

固定原 bare elementary `L=3`、`W=0`、实际 kernel/Branches/patch order、同一 admitted signed mass、同一 AP seam、所有 fine Haar 变量及 tags。使用来源已证明正性的原定向 `f_m`，没有以绝对 Pfaffian 代替原模型。共同 bare 正性窗取 `|m|≤1/2592`；如果实际 stage admission 更严，取其交集。温度比较始终固定这个 `m` 和 `f_m`。

`τ_b²=E_{ν_{V,m}}||W_b(U)−s'_b Ad(V_b)||_op²`，其中 `W_b` 是相同 root 坐标、相同 AP sign 下长度三的 fine root-to-root signed adjoint 直路径。该定义不是 predictor mismatch，也不是任意 fine-link 最大误差。

## 2. Root-orbit lower bound：通过

选边 `b` 的一个 endpoint root `X`，让 fine gauge 在其整个 cell 上取同一个 `q∈SU(2)`，其他 cells 为 identity。原 nondegenerate-neighbor geometry 保证八条 incident coarse positive/incoming bonds 两两不同；cell 不是整个环面且没有 coarse self-loop。若放宽至退化几何，需重新列出受影响 factors，不能未经检查复用 `8`。

Wilson action gauge invariant。真实 shortest-path fermion average 满足 `Q_{U^q}=G_c Q_U G_f^{-1}`，故 `M_{U^q}=G_f M_U G_f^{-1}`。实 adjoint gauge 矩阵每 site 行列式为一，并与 charge/spin 矩阵交换，因此原定向 Pfaffian `f_m` 不变。逐 tag likelihood 亦不变。Gauge prediction 按 coarse endpoints 变换，固定 `V` 后只有八个 incident noise factors 改变。

令 `t=βp`。对固定其余变量，`price=1−Re(g)` 和 quaternion multiplication 的实线性性给出 orbit weight

`noise(qU,V)=constant × exp(h·q)`, `q∈S³`, `|h|≤8t`.

每个 incident factor 的 quaternion coefficient 长度为一；incoming factor 中的 `q^{-1}` 仍为 `q` 的正交实线性函数，因此同一界适用。Signed AP factors 不进入 fundamental noise，也不妨碍以下 adjoint distance 公式。

可以完全避免选 orbit quotient 的可测截面：以 gauge-invariant base measure `dπ=e^{−βS_W}f_m likelihood dU` 对每个 history 作 Haar orbit averaging；先在固定 history 的加权 `q` 积分证明 lower bound，再乘 `dπ` 积分。Haar 变量变换把两边恢复成原始真实 posterior 积分。Likelihood 为零的 tags 自动有零权重，不需除以该 likelihood，也没有 conditioning away rough histories。

在所选边上存在 unit quaternion vector `a∈S³`，使

`e_b(q)²=4[1−(q·a)²]`.

这是 `||Ad(g)−I||_op²=4(1−Re(g)²)` 和左右 quaternion multiplication 保持 `R⁴` 欧氏范数的直接结果。相同 signed sign 在相减时消去。

旋转坐标使 `h=(h,0,0,0)`，`h≥0`。设 `A(h)=E_h q_0`。分布绕轴旋转对称，二阶矩特征值为纵向 `M=E_h q_0²` 和三个横向 `(1−M)/3`。纵向最大：对 symmetric Haar，tilt 在偶函数积分中等价于 `cosh(hq_0)`；该权重随 `|q_0|` 单调，故 `M≥E_0 q_0²=1/4`。由此任意 `a` 的二阶矩不超过 `M`。

`S³` 轴坐标的 Haar 密度正比于 `sqrt(1−x²)`。对 `(1−x²)^{3/2}e^{hx}` 作一维 IBP，端点项为零，得到

`h E_h(1−q_0²)=3A(h)`.

因此 `E_h e_b²≥12A(h)/h`。又 `A'=E q_0²−A²=1−A²−3A/h`。令 `l=h/(h+4)`、`F=A−l`，准确代入得

`F'+(A+l+3/h)F=5h/(h+4)²`.

尽管系数在零点有 `3/h`，结论仍严格成立：乘 integrating factor `h³ exp(∫_0^h(A+l))`，零点边界项为零（`A(h)=h/4+O(h³)`，`l=h/4+O(h²)`），右边非负，故 `F≥0`。于是

`E_h e_b²≥12/(h+4)≥12/(8βp+4)=3/(1+2βp)`.

`h=0` 处用连续极限，精确二阶误差为三。经过上面的 Haar averaging，这个不等式对原真实 posterior 的每条 eligible bond 成立。解 `3/(1+2βp)≤1/432`，正好得到必要条件

`βp≥1295/2`.

该结果揭示有限 pin strength 下 root gauge orbit 的不可消除波动；它在 `βp→∞` 时趋零，与来源 all-flat large-β admission 相容。

## 3. 单边 noncentral rough target：通过

固定足够大的 eligible torus。在一个真实 next `3^4` block 内选择完整 coarse plaquette `q`；四条边都必须为该 next block 的内部边。只将其中一个正向 coarse link 置为 `A=iσ₃`，其余全为 `I`。该 face 的 target adjoint holonomy 与 identity 的 operator distance 为二；contractible AP sign 乘积为正一。选 central `−I` 无法得到这个 barrier，因为其 adjoint holonomy 恒等。

对每个 history，四边 telescoping 后，再用真正非交换、有序且 conjugated 的 `3×3` fine plaquette filling，得到

`2≤Σ_{b∈∂q}e_b(U)+2Σ_{f∈fill(q)}d(U_f,I)`.

填面有九个 faces，`||Ad(g)−I||≤2d(g,I)`。同一 posterior 下 Minkowski 和 finite Cauchy–Schwarz 给

`2≤Σ_{b∈∂q}τ_b+6sqrt(2 E S_W)≤4 max_{b∈∂q}τ_b+6sqrt(2 E S_V)`.

这里的 `S_W` 是全细格 Wilson action；以全能量上界控制一个指定填面只使用非负性，没有把能量密度冒充局部期望。

以 fine identity 为 Haar-ball 中心，取角半径 `δ=β^{−1/2}`。所有 tags 同时满足 `d(P_b,I)≤C_pin δ`，每个 fine face 的 price 至多 `8δ²`。特殊边有

`price(A P_b^{-1})≤1+sqrt(2)C_pin δ+C_pin²δ²/2`.

最后的二次项已在全 `4N_c` coarse links 的常规二次预算中。故球上

`S_V≤N_f K_pin/β+p+sqrt(2)p C_pin/sqrt(β)`,

其中 `K_pin=48+2p C_pin²/L⁴`。球的 probability Haar 质量至少 `(δ³/24)^{4N_f}`。用同一 `f_m` 的原正上下界，以及每个 history 的 tag sum 一，得到

`E S_V≤p+sqrt(2)p C_pin/sqrt(β)+(N_f/β)[A_0+6logβ]`,

`A_0=6log(10/γ)+K_pin+4log24`.

这是精确 identity `E_{νβ}exp(βS_V)=Z*(0)/Z*(β)` 的 Jensen 推论。`Z*(0)` 只是辅助积分，保持物理 `m,f_m,p` 和 tag rule 不变；不需要声称 β=0 的物理模型通过任何 admission。

取 `p=1/2304`，`A*=N_f A_0`，`B*=sqrt(2)pC_pin+6N_f`。对 `β≥1` 使用 `logβ≤sqrtβ`，若

`β≥max{1,4608A*,(4608B*)²}`,

便有 `E S_V≤p+1/4608+1/4608=1/1152`。因此

`6sqrt(2 E S_V)≤1/4`, `max_{b∈∂q}τ_b≥7/16`,

即 `max_{b∈∂q}τ_b²≥49/256>1/432`。全部常数核对通过。

`p` 的存在性选择使用原 kernel family 仅要求正 penalty 的权限。若应用对象事先固定为另一个数值 `p`，本例不能被改写成任意该数值 `p` 上都已证明同一个 barrier。

## 4. 验证和命题范围

独立重跑本次主任务的有限检查脚本：285 项 exact rational checks 全部通过。检查覆盖 Riccati comparison residual、thermal threshold、`1/1152` 和 `49/256` 常数、central adjoint-blind negative control，以及四组 noncommuting `3×3` fine filling 的精确有序恒等式和错误顺序 negative control。这不是实际 Haar posterior 数值积分，也不是完整形式验证；解析 orbit 和 entropy 步骤以本文件证明为依据。

两项结论在同一个原 tagged posterior 下成立。第一项不要求 target 有曲率，给出 `(P)` 的必要 thermal 条件。第二项在一个固定 eligible torus 上对全部充分大 β 给真实 conditional moment 反例，其 β threshold 含 `N_f`。作为反驳覆盖所有 targets/volumes 的 universal `(P)`，一个固定 eligible torus 已经足够，但不能据此宣称低温阈值 volume-uniform。

已核对 Astra 最终修订：`(4a)` 明确给出正确 augmented joint；页首区分 PR base 与实际读取的 main；按真实贡献说明主 Codex 与 Astra 的推导分工；明确选择同一 next block 内部的 plaquette 四边；`s=0` 正确表述为辅助积分而非物理低温 stage。五点均已修正。本审查最终状态为**已修正通过，无待处理文字修订请求**。这些修订未改变数学证明或检查脚本，因此没有重复运行既已通过的 285 项有限检查。

只有把选中缺陷 plaquette 的四条内部边都放入 good next block，才和该 block 的 `(P)` 直接矛盾。允许把缺陷及 collar 判为 bad 后，这个 filling 不给 exterior good edges 的非零 lower bound。两项结果也不产生 `D_out+Q'^*Q'` 的负方向或零模；moment supplier 失败与 actual pinned gap failure 是不同数学命题。一般 curved/rough exterior supplier、坏区几何、full sources/contacts、changing calendar 和完整 C15 仍需额外研究。
