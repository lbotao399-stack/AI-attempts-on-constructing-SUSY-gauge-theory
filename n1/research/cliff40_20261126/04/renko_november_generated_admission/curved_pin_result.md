# 实际下一层 pin：有限曲率缺陷的体积统一下界

最后核对：2026-12-02。Issue #138 / `cliff40-04` / Wilson–Majorana / C15。
数学输入固定为 `c64603920bde112039193f27b9392c11a34f9faa`，研究目录为
`n1/research/cliff40_20261126/04/renko_november_generated_admission/`。
本次为本地研究交付，不修改既有项目、远程分支、Issue、PR、评分或所有权。
现有 Issue assignee 为 Renko6626；本次操作者为委托本聊天的用户，不据此重认领任务。
主整合/下面定理的推导：本聊天 OpenAI Codex。另调用原生
`gpt-6-astra`、`reasoning_effort=ultra` 作数学攻坚，和独立 Codex Sol 来源审计/审稿；
实际贡献与结论在审稿文件中分列。不把主聊天的未展示型号称为 Astra。

**已证明一个新但受限的结论：真实固定目标 tagged posterior 上，有限、非平坦曲率缺陷可保留下一 elementary `L'=3` physical pin 的正实部下界，且常数与环面体积无关。**
条件显式依赖缺陷半径、曲率、`βp` 和原质量窗口。
这没有覆盖固定强度 rough 缺陷或任意多坏块。一般非周期弱曲背景的局部 posterior 控制仍是缺口；没有得到实际反例。

## 1. 对象、来源及原有输入

从原 bare Wilson–Majorana、`W=0` 出发，只做一个实际 `L=3` gauge stage。
保持原 `J,p>0`、Branches receipt、全部 tags、Haar 积分、thermal AP seam、物理源和生成相互作用。
所有环面满足原 October 的整除、patch margins、非退化及 checkerboard 条件。
本文只估计完整输出在零源处的 retained quadratic，未将完整输出改成 Gaussian。

记 `γ=1/108`，`m=-x`，

\[
M_U(m)=D_W(m,U)+Q_U^TQ_U,\qquad
G_U(m)=3(I-Q_UM_U(m)^{-1}Q_U^T),\quad
D_V(m)=\mathbb E_{\nu_{V,m}}G_U(m).
\]

`ν_{V,m}` 是原始的、body-normalized joint `(U,k)` 律：

\[
d\nu_{V,m}=Z_V(m)^{-1} e^{-\beta S_W(U)}f_m(U)
\operatorname{likelihood}(U,k)\operatorname{noise}_\beta(P(U,k),V)\,dU,
\quad
f_m=3^{-6N_c}\operatorname{Pf}(C_fM_U(m))/\operatorname{Pf}(C_f).
\tag{1}
\]

在原 `|m|≤1/2592` 区间，实际 bare pin 已给出 `Re M_U(m)≥γI`。
原 charge/quaternionic reality 与从单位阵开始的 accretive homotopy 证明
`f_m(U)>0`，所以本文使用的是原定向 Pfaffian，其正性在这个区间内已被证明；未取绝对值。
任意更紧的真实 stage admission 都必须另取交集。

下一层物理核含 `3` 与 `1/√3` 的原 rescaling，加入当前 quadratic 的 pin 正是

\[
P'_V=Q'_V{}^TQ'_V,\qquad
(Q'_Vv)(Y)=\frac19\sum_{z\in3Y+\{-1,0,1\}^4}\Pi_V(Y\leftarrow z)v(z).
\tag{2}
\]

`Π` 为全部 shortest signed adjoint paths 的平均，最长路径为 4，spin 为 `I₄`。
因此 `||Q'_V||≤1`，不把曲背景的 `Q'` 当作 coisometry。

只借用下列已存在的 all-flat 输入，不重新宣称它是新成果：

\[
\operatorname{Re}D_{V^0}(-x)+P'_{V^0}\succeq\delta_0I,
\qquad \delta_0=1/648,
\tag{3}
\]

其中 `V⁰` 任意平坦目标，包括非平凡 holonomy；充分条件为

\[
S(\beta)\le 1/728953344,\qquad 0\le x\le x_0:=1/22674816.
\tag{4}
\]

`S(β)` 严格使用输入 [`next_pin_at_twisted_zero.md` §4.4, (12)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/next_pin_at_twisted_zero.md#L232)：
令 `L=3, R₀=(J+4)L, D₀=(8R₀+1)², C_F=max(2,alignCost(P))`，
`R_loc=(J+6)L+2, N_P=6(2R_loc+3)⁴`，
`A₀=(2L⁴−1+L)D₀+32R₀(C_F+1)D₀`，
`C_pin=L+128R₀D₀(C_F+1), K_pin=48+2pC_pin²/L⁴`，

\[
\bar E_\beta=\frac2\beta[6\log(10/\gamma)+K_{\rm pin}+4\log24+6\log\beta],
\quad
S(\beta)=\min\{2,2[A_0\sqrt{2N_PL^4\bar E_\beta}
+\sqrt{16L^4\bar E_\beta/p}]\}.
\]

固定原几何和 `p` 后，满足 (4) 的 `β₀` 与体积无关。本文的后续结论也可直接使用任意已经证明的 (3)，无需限定这组保守常数。

## 2. 新定理：真实 posterior 与 physical pin 一起比较

对同一 gauge/frame 中的两个目标 `V,V⁰`，以 fundamental SU(2) chord
`d(a,b)=||a−b||op` 定义

\[
a=\sum_{b\text{ positive coarse bond}}d(V_b,V_b^0),\qquad
\varepsilon=\max_b d(V_b,V_b^0),\qquad t=\beta p.
\tag{5}
\]

设 (1)–(3) 成立，`0≤x≤1/2592`。若 `0<s<1` 且
`2ta≤log(1/s)`，则

\[
\boxed{\operatorname{Re}(D_V(-x)+P'_V)\succeq
\left[s\delta_0-6x(1-s)-\frac{s}{1-s}(8\varepsilon)^2\right]I.}
\tag{6}
\]

这是原真实条件积分的结论。`V` 可不平坦、可不平移周期；`a` 是总缺陷预算，所以有界预算类上的下界与外部体积无关。

**证明第一步：逐历史保留负质量下界。** 取 `u=M_U(-x)⁻¹Q_Uᵀv`、`d=v−Q_Uu`，令
`E_f(u)=Σ_μ||(T_μ−1)u||²`、`y=||d||²+E_f(u)/2`。
原 elementary path Poincaré 给出 `||u||²≤||Q_Uu||²+27E_f(u)`。
Schur 能量恒等式与三角不等式给出

\[
\operatorname{Re}\langle v,G_U(-x)v\rangle=3(y-x\|u\|^2),\qquad
\|u\|^2\le2\|v\|^2+54y.
\]

于是对上述质量区间，`⟨v,H_Uv⟩≥3(1−54x)y≥0`、`H_U:=Re G_U(-x)+6xI` 逐历史成立。
此处 `U` 可以完全 rough；实际 tags 仍在同一个积分中。

**第二步：精确改变 target，保持同一 mass 与 tag 律。** 原 noise 的 target 相关部分为
`exp[t Σ_b tr(V_b P_b⁻¹)/2]`。因 `P_b∈SU(2)`，

\[
\left|\tfrac12\operatorname{tr}[(V_b-V_b^0)P_b^{-1}]\right|
\le d(V_b,V_b^0).
\]

故真实 Radon–Nikodym 导数是 `e^ℓ/Eν₀ e^ℓ`，其中 `|ℓ|≤ta`，从而
`dν_V/dν₀≥e^(−2ta)≥s`。tag 的 hard zeros 在两边相同，不需要对单个 tag 除法；
`f_m`、Wilson action、frame/predictor/likelihood 和 noise normalizer 都保持原式。
对正矩阵 `H_U` 积分得

\[
\operatorname{Re}D_V\succeq s\operatorname{Re}D_{V^0}-6x(1-s)I.
\tag{7}
\]

**第三步：实际 pin 的误差与 (7) 同时支付。** 对 real SU(2)，
`||Ad(V_b)−Ad(V_b⁰)||≤2d(V_b,V_b⁰)`；每条原 shortest path 长度不超过 4，
telescoping 后至多 `8ε`。每个 81-site block 的系数是 `1/9`，Cauchy–Schwarz 后
块内误差不超过 `8ε` 乘该块向量范数；不同 blocks 不交，所以

\[
q:=\|Q'_V-Q'_{V^0}\|\le8\varepsilon.
\]

AP signs 在每条相同路径上相同，因而不改变这个界。
对任意向量 `a,b`，
`||a+b||²≥s||a||²−s||b||²/(1−s)`，余项为
`||(√(1−s))a+b/√(1−s)||²≥0`。
所以 `P'_V≥sP'_{V⁰}−sq²I/(1−s)`。与 (3)、(7) 合并即 (6)。证毕。

一个无需解超越不等式的充分条件是

\[
ta\le\tfrac14,\quad\varepsilon\le\tfrac1{576},\quad0\le x\le x_0.
\tag{8}
\]

因为 `e^(1/2)<2`，取 `s=1/2`，并用 `64/576²=1/5184`、`3x₀<1/5184`，得到

\[
\boxed{\operatorname{Re}(D_V(-x)+P'_V)\succeq\tfrac1{2592}I,
\qquad\|(D_V(-x)+P'_V)^{-1}\|\le2592.}
\tag{9}
\]

这控制全体 site/color/spin 空间。未把原零模子空间当成全空间，也未改变物理 pin 系数。

## 3. 曲率与缺陷半径的显式条件

下面给出 (8) 的一个真正非平坦、无需先假定 link 小的几何充分条件。
设 target 与某平坦 `V⁰` 仅在一个非 wrapping coarse 立方体
`B={0,…,r}⁴` 内不同，`r≥1`；所有完全位于 `∂B` 的边以及不完全包含于 `B` 的边都与 `V⁰` 相同。
立方体与一层 collar 在同一个可提升坐标 patch 内。设 `B` 内全部 plaquette 的 fundamental chord 满足

\[
\max_{f\subset B}d(V_f,I)\le w.
\tag{10}
\]

这是 flat-boundary defect 条件；单有小曲率而没有上述外部和边界条件并不足以应用本段。
任意平坦背景在该 contractible collar 内可取局部规范为 identity，不要求全局 holonomy 平凡。
先共同变换两目标使 `V⁰=I` 于 collar，再只对 `V` 作以下有限支持规范变换。

从角点 0 到 `z`，按坐标顺序 1,2,3,4 列出 monotone 路径，记其按原 link convention 相乘的 transport 为 `τ_z`：
每个 `V_xy` 将 y 处向量运到 x，故这个乘积将 z 处向量运到 0。
在 `B` 内置 `g_z=τ_z`，外部置 `g_z=I`，采用 `V^g_{xy}=g_xV_{xy}g_y⁻¹`。

* 对内部 μ 方向边，将额外的一步与其后的坐标段逐次交换，最多使用 `Σ_{j>μ}z_j≤3r` 个基本 faces。
  每次交换是一个 conjugated plaquette，unitary telescoping 给出 `d(V^g_b,I)≤3rw`。
* 对边界顶点 z，存在同长度的全边界 monotone 路径：若某坐标为 0，保持它为 0；若某坐标为 r，先走完该坐标。
  该路径的每条边原来都是 identity。将标准坐标序置换为该路径序，至多交换 6 对坐标段，需不超过 `6r²` 个 faces。
  所以 `d(τ_z,I)≤6r²w`。跨外部 collar 的边只获得这个端点误差。
* 其他边仍与平坦背景一致。与 B 相接的 positive edges 不超过
  `4(r+1)⁴+4(r+1)³≤8(r+1)⁴`。

所有交换保持于 B 内，不使用 Abelian Stokes，不丢掉 noncommuting conjugations。
因此在这个比较规范中

\[
\varepsilon\le6r^2w,\qquad a\le48r^2(r+1)^4w.
\tag{11}
\]

将 `g` 周期延拓到 coarse torus，并在每个原 fine cell 取其 root 的同一值，即得到合法的 fine gauge transformation。
真实 channel 与 fermion Q 的 gauge covariance 保证 (9) 随该 target 规范变换作 unitary conjugation；
它仍是原 target 的结论。原 AP seam 仅作匹配的物理 rephasing，没有改变 thermal boundary condition。

所以，连同 (4) 和实际 admission，以下显式条件足以得到 (9)：

\[
\boxed{\quad
w\le\min\!\left\{\frac1{3456r^2},\,
\frac1{192\beta p\,r^2(r+1)^4}\right\},\qquad
0\le -m\le\frac1{22674816}.
\quad}\tag{12}
\]

这里 `r,J,p,β` 的常数已展示；环面体积不进入右端。
在两个相邻内部 links 上放任意充分小、互不交换的 SU(2) rotation，其他 links 取 identity，即给出满足 (12) 的非零曲率实例（取 `r≥3`）。
多个有不交 collar 的缺陷同样可用，预算换成
`ε≤max_i 6r_i²w_i`、`a≤Σ_i48r_i²(r_i+1)⁴w_i`；所以不声称任意缺陷数量也免费。

## 4. 严格未完成的部分

1. (12) 的允许曲率随 `β` 缩小。这是新的实际非平坦条件定理，但不证明固定非零曲率或固定强度 rough target 的低温统一 gap。
2. 最大坏块半径有限，单独不控制总 target tilt `a`。任意多坏块或一般非周期弱曲场还需要局部 posterior estimate。
   本次另给出 `conditional_bad_radius.md` 中的显式条件定理：若同一真实 posterior 的 good-block root-link moment 满足 (P)，且坏区到好区的简单路径半径与拥挤度受控，则 gap 至少 `1/(2κ_R)`。对整个 signed mass window `[−1/(2(54+6κ_R)),0]` 与原 admission 的交集作统一结论，还须 (P) 对区间内每个质量在其真实 posterior 下统一成立。这一条件窗口不随 β 缩小，但 (P) 尚未从一般 target 曲率证明。
3. 既有 `actual_curved_periodic_entropy.md` 已证明有界平移轨道指数的曲背景结论；本文不将其重复记为新结果。
4. 单个 stage 的 retained quadratic gap 不等于全 C15：后续 generated interactions、原物理源的 supported bounds、common complex tube、changing calendar 与 critical trajectory 仍须证明。
5. 已知 flat unpinned crossing 不是下一 pin 的反例；本次也没有构造任何实际 curved pinned counterexample。

## 5. 精确来源、执行与形式化边界

所有 recipient 直接输入均固定在 [PR #274 的 c6460392](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c64603920bde112039193f27b9392c11a34f9faa)：
`next_pin_at_twisted_zero.md` §§1–4（真实 law、pin、all-flat floor），
`signed_mass_composed_window.md`（逐历史正移位及原定向质量窗），
`actual_curved_periodic_entropy.md` §§1–4（既有曲背景结果的边界）。
辅助 recipient 来源为 `e4839f6c9cc57e21d0992fafc54f5c765ddc9d18` 的
`n1/research/cliff40_20261126/09/{coarse_lift_reference,actual_local_rms_bridge}.md`。

原 gauge kernel 来源：`yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`，
`YM/RG/Block.lean` 36–79 的 `frames/connector/prediction/likelihood/noise/density`，
123ff 的 `chosen`，`YM/Branch/Covariant.lean` 55–67 的 `covary`。
这些原式保证 target 只通过 noise 进入 (1)，并支持完整 tag 和规范变换。

November donor `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`，
`proof/YM/QCD/Flume/Bow.lean` 19–33 的 `Plan.ballad/passport` 仍要求原 Train/排名下的 real-part floor。
本文仅给 recipient 一个新的实际 supplier，不宣称已实例化全部 donor 条件。

精确脚本、独立审稿和实际执行结果见同目录交付文件。有限检查验证代数、常数、noncommuting 规范几何和负控制；
真实 Haar 积分及体积统一性来自上述手写证明，而不是 finite ensemble。
原生任务环境未发现 Lean/lake；本次没有 Lean 编译或形式验证，未创建占位 Lean 证明。
