# 固定负质量端点：一个真实 numerator supplier 的严格排除

最后核对：2026-12-02（Asia/Shanghai）。任务：Issue #123，L1/C16；Wilson–Majorana 路线。所有新文件仅在本聊天 outputs，GitHub 只读。

**结论：本次没有证明原 probe `u`、物理时钟 `t=N/3`、固定负质量 lower face 上的 `P<0` 或显式负裕量，也没有得到该目标的真实反例。** 得到的是一个可检查的、依赖当前 owner 源定理的严格排除：最新短时钟校准在它自己的整个负质量带内，给出的原始、两个独立积分历史的 numerator 最终统一为正。因此该 supplier 无法在自己的适用域内提供负 lower face。下面保留原模型、原 `P` 和 `Z_N`，明确指出唯一改变的诊断参数是源定理允许的时间分离 `R`；这个诊断结论不替代目标 `N/3`。

这是一项窄的源定理推论和供给方案排除。`21/2`、行列式首项及其物理比较都是 owner 已有结果；不将它们重新署为本次新谱定理。本次增加统一的 raw numerator 表达、有限误差包络和负端点供应域的精确不相容性。没有重做已完成的 S/S2，也没有重复 crossing/cofactor 或上一轮 perpendicular-residual 推导。

## 1. 实际输入与独立程度

已读取 main 的 `AGENTS.md`、`NOVEMBER-CONSTRUCTION-PRIORITY.md`、`COORDINATION.md`、`CONTRIBUTING.md`；live #123/#154/#270 的正文与评论；PR #277/#268/#281 的正文与最新讨论。2026-12-02 本次检索时的 heads：

| 输入 | 固定 commit | 本次用途 |
|---|---|---|
| main | `2bc49aaff6fcbe8e9540c05a3938772989327073` | 当前规则与已合并科学边界 |
| #277 | `0fa46f63364b291abf68f50a4f096535064f5f64` | PhysicalWard、NativeWardMargin、原 physical input audit；不重验 shooting |
| #268 | `332f34f82e2713a88061efed9420bbcc72c25cb1` | 最新 full-spatial、two-probe、full-breaking 三份源证明；已超出任务提示的 `1f7f1578` |
| #281 | `2bc57b5463c73de062896a27f60ef98e4bfe50db` | same-witness scope，不将未合并 closure audit 当作物理结论 |
| 原 RC | `9942eea8a4cdf52620a997b54ae41ccb4e47ddd1` | normalized/unnormalized 字典、符号及原 `N/3` 处方 |
| November QCD | `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` | `Calibration.Transported` L167 起与 `Mixing.calibration` L206：同一 Run 的标记/未标记归一化 |

精确路径、blob SHA、行号和当前讨论链接见 [negative_supplier_source_pins.json](negative_supplier_source_pins.json)。本次独立阅读了所引用校准论证和其相邻完整电源比较；没有从头复验 owner 整个分析依赖树。因此下面物理推论明确以该 pin 的完整源定理为前提。源定理尚在未合并 PR，不能升级为整个 C16 已完成。

主推导与脚本：原生 Codex 主代理；独立数学/source review：另一个 Codex agent `/root/independent_source_review`。均为 AI 工作，不是外部人类审稿。任务按用户指定的 Astra Ultra 研究请求派发；本运行工具未返回可独立核验的主模型名称/推理档回执，故不凭请求值制造运行证明。保留 Issue #123 的 Renko6626 ownership；owner 原源的 Li Botao 等署名不变。没有外部模型 API、credits 购买、账户切换或配置修改。

## 2. 原目标与符号：两个历史分别积分

原模型为紧 SU(2) Wilson gauge law、一个 adjoint Wilson–Majorana gluino，空间周期、时间 AP，完整 electric+magnetic clover、原 gamma projections 和原 signed partition。bare cap 为 `|m|≤1/2592`，`3|N`。完整 probe 为

\[
u=\chi=\chi^E+\chi^B.
\]

原 RC 的 normalized rows 为 `s_i, τ_i, c_i, b_i`；其中 `s` 是 `∂₀ᶜS₀`，`τ` 是 `∂₀ᶜT₀`，`c` 是 `χ`，`b` 是含完整 cubic term 的 `B₀`。帽号表示同一 signed vacuum 下的未归一化积分：

\[
\hat x_i=Z_Nx_i,\qquad
\delta=c_1\tau_2-c_2\tau_1,
\qquad \hat\delta=Z_N^2\delta,
\]
\[
P=\hat s_2\hat\tau_1-\hat s_1\hat\tau_2
  =Z_N^2(s_2\tau_1-s_1\tau_2),
\qquad \mathfrak m=P/\hat\delta.
\tag{1}
\]

乘积中的每个帽号先在原 gauge/Grassmann history 上独立积分；没有把两个积分的乘积改成同一背景上的乘积平均，也没有除以逐背景 Pfaffian。[原 RC L41–63、L76–90][rc]

`PhysicalWard.lean` 的列 `d=s+2τ`，因此其 `det(τ,d)` 恰好等于 (1) 的 `P`。没有额外负号或因子二；该文件的列本来就是 unnormalized。[PhysicalWard L20–35][physical]

真正待证的目标固定 `m=m_-<0`、`t=N/3`，并使用物理 stiffness 条件选出的相同 bare history。以下只检验某个现有 supplier 能否供应这个目标，不重新定义目标。

## 3. 唯一采用的实际校准输入

令 `β=4 log N`、`g²=4/β`，固定 `0<b<77/100`。令整数分离 `R→∞` 满足

\[
R^7\log(2+R)\log\log(3+R)=o(\beta^{1/8}).
\tag{2}
\]

`two_probe_ward_calibration.md` 对原 `u` 给出，在 `[-b/β,M/R⁴]` 与 bare cap 的交集中，统一成立

\[
R^4(\mathfrak m_u-m)\longrightarrow 21/2,
\qquad
\frac{R^9\delta_u}{(4g^2C)^2}\longrightarrow 2,
\quad C=4b_0=\frac9{8\pi^2}.
\tag{3}
\]

第二式来自同源 L87 的实际 determinant leading term，第一式为其 (1)。源中的 `C` 由 L44 确定，两个式子共享相同源、质量、耦合、时间与 vacuum。更早的 `full_spatial_ward_mass.md` L71–79 在较窄 `R=o(β^{1/64})` 范围直接给出 numerator 系数 `(32mR⁴+336)b₀²` 和 determinant 系数 `32b₀²`；除以 `C²=16b₀²` 正好得到 `2mR⁴+21` 和 `2`，提供另一处规范对照。[two-probe L3–12、L44–52、L80–87][two]；[full-spatial L71–81][full]

这里只用 `u`，没有切换到 `z=χᴱ−χᴮ`，也没有使用 probe-induced root 或辅助 `2P/W`。

## 4. 原 numerator 在该 supplier 的整个负带内统一为正

定义

\[
J_N=[-b/\beta,0],\quad
D_N(m)=\frac{R^9\hat\delta_u}{Z_N^2(4g^2C)^2},\quad
M_N(m)=R^4(\mathfrak m_u-m),\quad q_N=\frac{bR^4}{\beta}.
\]

取充分大 `N` 后 `J_N` 位于 bare cap 内。由 (2)，`R=o(β^{1/56})`，所以

\[
\frac{R^4}{\beta}
=\left(\frac{R}{\beta^{1/56}}\right)^4\beta^{-13/14}\longrightarrow0.
\tag{4}
\]

由 (1) 得到对每个同质量点成立的**精确等式**

\[
\boxed{\frac{R^{13}P_u}{Z_N^2(4g^2C)^2}
=D_N(m)\,[M_N(m)+R^4m].}
\tag{5}
\]

这里未近似分母，未删除 electric 或 gamma 项；只是把原两个独立积分的行列式与原拟合质量相乘。因 (3) 与 (4) 均在 `J_N` 上统一，(5) 给出

\[
\boxed{\sup_{m\in J_N}
\left|\frac{R^{13}P_u}{Z_N^2(4g^2C)^2}-21\right|
\longrightarrow0.}
\tag{6}
\]

例如记 `e_D=sup|D_N−2|`、`e_M=sup|M_N−21/2|`，则一个直接误差界是

\[
|D_N(M_N+R^4m)-21|
\le\frac{21}{2}e_D+(2+e_D)(e_M+q_N).
\tag{7}
\]

**带显式常数的最终包络。** 一旦实际源误差达到

\[
e_D\le1/4,\qquad e_M\le1/4,\qquad q_N\le1/4,
\tag{8}
\]

便有

\[
\frac74\le D_N\le\frac94,
\qquad 10\le R^4\mathfrak m_u\le\frac{43}{4},
\]
\[
\boxed{\frac{35}{2}
\le\frac{R^{13}P_u}{Z_N^2(4g^2C)^2}
\le\frac{387}{16}.}
\tag{9}
\]

所有常数为有理数；下界来自 `(7/4)(41/4−1/4)=35/2`。因 `4g²C=18/(βπ²)`，还可写成

\[
\boxed{P_u(N,m;R)\ge
\frac{5670\,Z_N(m)^2}{\beta^2\pi^4R^{13}}>0,
\qquad
\hat\delta_u(N,m;R)\ge
\frac{567\,Z_N(m)^2}{\beta^2\pi^4R^9}>0.}
\tag{10}
\]

原 `Z_N>0` 及 source normalization 始终保留。这是 numerator 的正下界，不是仅对 residual Gram 的下界，也不是 toy spectrum 检验。

式 (3) 确保存在满足 (8) 的足够大 cutoff；源没有给出可在本次直接使用的全部显式误差常数，所以这里不声称已算出数值 `N₀`。式 (9)–(10) 是有明确前提和常数的最终估计，不能称作已完成某个指定有限 `N` 的 Haar 积分认证。

更一般地，若 `e_D<2`、`e_M+q_N<21/2`，则

\[
\frac{R^{13}P_u}{Z_N^2(4g^2C)^2}
\ge(2-e_D)(21/2-e_M-q_N)>0.
\tag{11}
\]

因此在这个 supplier 确实控制的负质量带里，最终不存在 `P_u=0`，也不存在能满足负 lower-face 符号的质量点。这是从实际 source theorem 推出的方案排除；没有把辅助谱的可实现性当成物理事实。

## 5. 为什么不能移植到固定负端点

### 质量域不相交

对固定 `m_-=-d<0`，源要求 `d≤b/β`。一旦 `β>b/d`，固定 lower face 已离开源域。特别对原 cap 端点 `d=1/2592`，任何允许的 `b<77/100` 都在

\[
\log N\ge\frac{12474}{25}=498.96
\tag{12}
\]

时失去该质量域条件，因为 `(77/100)·2592/4=12474/25`。这只是精确的域排除阈值，不是物理 numerator 符号变化的 cutoff。

若把 `m_u≈m+21/(2R⁴)` 外推为根 `m≈−21/(2R⁴)`，其负质量大小与允许带宽之比为

\[
\frac{21/(2R^4)}{b/\beta}=\frac{21\beta}{2bR^4}\longrightarrow\infty.
\tag{13}
\]

所以那个形式外推根位于校准证据域之外。这里没有证明外推位置存在实际根，也没有否定更深负质量处存在根。

### 时间域不相交

`R=N/3` 使 (2) 左右之比发散；`full_ward_breaking_spectrum.md` 所需的 `R⁸β^{-1/8}→0` 同样失败。即便其绝对 two-plane comparison 在所有分离 lags 有界，除以极小的真实 current/determinant 尺度并形成 quotient 时仍有上述放大成本。不能把绝对 `O(β^{-1/8})` 的 entry error 当作物理时钟上的相对 numerator error。

最新 full-breaking 文件 L58、L81 的确把正 Gram 下界传播到了 `t=N/3`；该结论保留 running mass strip，且只控制 residual 的平方读数。它自己明确写明固定负质量处不同的 two-history numerator 符号仍未解决。本报告没有把那项 Gram 推广解释成 (10) 在 `N/3` 成立。[full-breaking L58、L81][breaking]

### 物理 stiffness 与共同历史仍缺

上述源固定 `β=4log N`。若 shooting 的 gauge/stiffness graph 在给定质量上选择另一 `β_*(m)`，还需要证明比较在那条实际 graph 上成立，并给出统一误差。QCD `Calibration.Transported` 的共同 Run 条件要求这种对应；它不自动把本模型的固定耦合渐近推广到整个 gauge graph。两条 histories 在同一 bare data 上独立积分这一约束不能放松。

## 6. 仍然未解决的固定 lower-face 估计

原 Ward identity 在同一点给出

\[
P=-d\,\hat\delta+
\hat b_1\hat\tau_2-\hat b_2\hat\tau_1,
\qquad m=-d,
\tag{14}
\]

其中 `b_i` 含完整 `B₀` 的二、四 gluino minors，不能只保留 quadratic 或 magnetic 分量。一个可用的实际 supplier，例如，应在相同 stiffness-selected history、`t=N/3` 上证明

\[
\hat\delta>0,\qquad
\hat b_1\hat\tau_2-\hat b_2\hat\tau_1
\le(d-\kappa)\hat\delta,\quad \kappa>0,
\]

从而 `P≤−κ hatδ<0`。这只是指出缺失的有向估计，并没有在本次证明它。也可以直接提供原 raw `P` 的负上界而不预先假定整个 face 的 determinant 正性。候选共同零点上的 `hatδ≠0` 则仍是独立 regularity 问题。

**本次不能供应 (14) 的符号比较。** 可排除的只有“沿当前 mesoscopic 比较域选一个负点，再直接作为物理 lower face”的方案。它在已证明的域内给相反符号，而且目标质量、时钟和 stiffness graph 都未获覆盖。固定负端点仍 open；不请求 C16 分数、里程碑、Issue 状态或 PR 状态变化。

## 7. 实际验证与产物

实际执行 `python -I -B outputs/verify_negative_supplier.py`，Python 标准库 `Fraction`，exit 0，**4340 项精确有理检查通过**。检查涵盖原 `P` 的符号字典、`Z²` 缩放、`336/16=21` 与 `32/16=2`、多仿射区间包络、`5670` 等显式常数和质量/时钟幂次。有限 fixtures 只核代数，不代表实际 gauge backgrounds；物理结论的来源是列明的完整 source asymptotics。

独立 AI 审阅见 [negative_supplier_native_review.md](negative_supplier_native_review.md)，另行核对原 RC、owner 源及脚本。当前 PATH 未发现 `lean` 或 `lake`，默认 elan toolchain 目录也不可用；没有安装依赖、运行 Lean 或声称本次有 Lean 编译证明。既有 S/S2 的完成状态沿用任务提供的已复验结论，不重跑。

本次没有计算 interacting Haar integral，没有构造固定端点 actual counterexample，没有修改现有项目、Git 分支、GitHub 评论/文件、全局设置或其它任务。所有结论按上述限定交付。

[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/332f34f82e2713a88061efed9420bbcc72c25cb1/n1/research/openai_november_reproduction_20261201/majorana_elimination/two_probe_ward_calibration.md#L3-L12
[full]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/332f34f82e2713a88061efed9420bbcc72c25cb1/n1/research/openai_november_reproduction_20261201/majorana_elimination/full_spatial_ward_mass.md#L71-L81
[breaking]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/332f34f82e2713a88061efed9420bbcc72c25cb1/n1/research/openai_november_reproduction_20261201/majorana_elimination/full_ward_breaking_spectrum.md#L58
[rc]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md#L41-L90
[physical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0fa46f63364b291abf68f50a4f096535064f5f64/n1/research/october_route_20261125/l1_lean_interface/PhysicalWard.lean#L20-L35
