# Curved/rough next physical pin: direct energy reduction and the remaining posterior supplier

最后核对：2026-12-02。Issue #138 / PR #274，Wilson–Majorana C15。父任务输入 pin `c64603920bde112039193f27b9392c11a34f9faa`。现有 Issue assignee 为 Renko6626；本次操作者为委托本聊天的用户，不据此重认领任务。本子任务原生 collaboration 调用指定 `gpt-6-astra`, `reasoning_effort=ultra`。这是内部 AI 研究；没有 GitHub 写入、项目修改、评分修改或 API credit 操作。

本稿给出一个**带明确未闭合物理假设的坏区半径定理**，以及对父任务有限曲率缺陷证明的独立常数核对。它不把 conditional local moment 当作已证明，也不把缺口称为反例。已知 bounded-translation-index curved entropy theorem 是来源已有结果，不算本次新贡献。

## 1. 精确实际对象

沿用 `next_pin_at_twisted_zero.md` §§1–2 的 first bare elementary `L=3`，零 incoming interaction，原来的全部 sources、Haar variables、site/bond tags、hard branches、AP seam 和原定向 Pfaffian。取 `m=-x`，与原共同 bare admission `|m|≤1/2592` 及任何更严的真实 stage admission 相交。令

\[
M_U=D_W(-x,U)+Q_U^*Q_U,\qquad G_U=3(I-Q_UM_U^{-1}Q_U^*),\qquad D_{\rm out}=\mathbb E_{\nu_{V,-x}}G_U.
\]

`ν` 是原始 signed-mass tagged posterior；该 bare interval 内 Pfaffian positivity 是来源已证明的定向结论，不是取绝对值。下一 elementary `L'=3` pin 恰为 `P'=Q'(V)^*Q'(V)`；`Q'` 系数 `1/9`、最长路径 `4`，不能换成 composed-step raw Gram。所有后续期望都在这一同质量 posterior 下，不改变 `m`。

对 deterministic retained vector `v`，定义（`u,d,y` 依 `U`）

\[
u=M_U^{-1}Q_U^*v,\quad d=v-Q_Uu,\quad E_f(u)=\sum_e\|u_{e^-}-W_eu_{e^+}\|^2,\quad y=\|d\|^2+E_f(u)/2.
\]

原 Wilson 实部恒等式给出

\[
\operatorname{Re}\langle v,G_Uv\rangle=3[y-x\|u\|^2]. \tag{1}
\]

实际 centered shortest-path Poincaré 是 `||u||²≤||Q_Uu||²+27E_f(u)`，故

\[
\|u\|^2\le2\|v\|^2+2\|d\|^2+27E_f\le2\|v\|^2+54y,
\]

于是逐 history

\[
\operatorname{Re}\langle v,G_Uv\rangle+6x\|v\|^2
\ge3(1-54x)y. \tag{2}
\]

在共同 bare interval 内 `1-54x>0`。这给出原生成 quadratic 的非负移位，适用于任意粗 target 和全部 rough histories；无须 posterior 集中性。

## 2. 任意 history 的 coarse 幅度梯度

在当前 coarse 邻边 `b=X→Y` 上，令 `W_b(U)` 为两 embedded roots 间长 `3` 直路径的实际 signed adjoint transport。令

\[
E_W(v)=\sum_b\|v_X-W_b(U)v_Y\|^2,\qquad
E_{\rm amp}(v)=\sum_b(\|v_X\|-\|v_Y\|)^2.
\]

每个 cell 有 `81` 点，`Q_U` 权 `1/9`。从 root 到 cell 点每条实际最短路径长至多 `4`。如果 `E_X` 是该 cell 内部 fine edges 的能量，那么

\[
\|(Q_Uu)_X-9u_{r_X}\|\le 18\sqrt{E_X}.
\]

相邻 root 直路径 `π_b` 给出
`||9u_rX−W_b9u_rY||²≤243 E_{π_b}`。把 `v_X−W_bv_Y` 分成 `d_X`、cell-X averaging error、root path error、cell-Y averaging error、`d_Y` 五项，用 `||Σ_1^5 a_i||²≤5Σ||a_i||²`。每个 cell 与八条正向计数的粗边相接；这些正向 root-to-root 直路径使用的 fine edges 互不重复。因此

\[
E_W(v)\le40\|d\|^2+(8\cdot5\cdot324+5\cdot243)E_f
=40\|d\|^2+14175E_f\le28350y. \tag{3}
\]

上述路径唯一性在周期边界也成立；AP sign 是 unitary scalar。进一步由 norm 的 reverse triangle inequality，逐 history

\[
E_{\rm amp}(v)\le E_W(v)\le28350y. \tag{4}
\]

这个量只看 coarse vector 的幅度，因此任意大的、非交换的 rough link 不会破坏它。它是坏区域可以用有限半径路径控制的原因。

## 3. 带显式缺失假设的坏区半径定理

把当前 coarse lattice 按真正下一步 centered `3^4` blocks 分成 `G`（good blocks 的并）与 `B`（其余 blocks 的并）。这里的 `G/B` 是固定于 target 的 deterministic 集合，不能在每个 history 按 `v` 或随机 `u` 重新选择。

**尚需单独证明的物理假设 (P)：** 对每条在某个 good next block 内部的正向粗边，真实 posterior 满足

\[
\tau_b^2:=\mathbb E_{\nu_{V,-x}}\|W_b(U)-s'_b\operatorname{Ad}(V_b)\|_{\rm op}^2\le1/432. \tag{P}
\]

这里没有 conditioning away any bad histories。`W_b` 与 `s'_b Ad(V_b)` 用相同 coarse AP seam，根的 gauge 坐标一致。`P` 比要求每个 fine cell 全部 incident links RMS 小弱，但仍然是一个缺失的真实 posterior supplier。

在每个 good block 应用实际 `Q'` 的局部 Poincaré。用
`||v_X−V_bv_Y||²≤2||v_X−W_bv_Y||²+2||W_b−V_b||²||v_Y||²`，先作同一真实期望。每个 site 作为正向边 head 最多四次，得到

\[
\|v_G\|^2\le\|Q'v\|^2+54\,\mathbb E E_W(v)+216(\sup_b\tau_b^2)\|v_G\|^2.
\]

结合 `(P)` 与 `(3)`，

\[
\|v_G\|^2\le2\|Q'v\|^2+3{,}061{,}800\,\mathbb E y. \tag{5}
\]

**坏区几何条件 (R)：** 对每个 `z∈B` 选择一条 simple coarse nearest-neighbor path 到某 `g(z)∈G`，长度至多 `R`。每个 good endpoint 接收最多 `M` 条这样的路径，每条 unoriented edge 被最多 `K` 条路径使用。路径可穿过 bad 或 good sites；只需在原有限 torus 上明确给定。原有非简单路径先 loop-erase，不增加长度、endpoint multiplicity 或 edge congestion。

逐 `z` telescope 幅度并平方后求和，利用 `(4)`：

\[
\|v_B\|^2\le2M\|v_G\|^2+2RK E_{\rm amp}(v)
\le2M\|v_G\|^2+56700RK\,\mathbb E y.
\]

设

\[
\kappa_R=1{,}020{,}600(1+2M)+18{,}900RK.
\]

则 `(5)` 给出

\[
\|v\|^2\le 2(1+2M)\|Q'v\|^2+3\kappa_R\,\mathbb E y. \tag{6}
\]

因为 `κ_R≥1,020,600(1+2M)`、`0≤x≤1/2592`，合并 `(2),(6)` 得

\[
\operatorname{Re}[D_{\rm out}(V,-x)+P'(V)]
\succeq\left[\frac{1-54x}{\kappa_R}-6x\right]I. \tag{7}
\]

若还满足

\[
0\le x\le\min\left(1/2592,\,[2(54+6\kappa_R)]^{-1}\right),
\]

则在满足 `(P)` 的该质量点，full-space gap 至少 `1/(2κ_R)`，逆范数至多 `2κ_R`。若要对整个上述 signed interval 作统一结论，必须另要求 `(P)` 对该区间每个 `x` 在其同质量真实 posterior 下成立，并且 `(P)`、`(R)` 的常数以及上述几何条件统一于 volume、β 和该质量区间。只有如此才得到不随 β 收缩的 signed interval；固定一个 `x` 的 `(P)` 只给该点结论。

若只规定每个 bad site 到 good set 距离≤R，可任意择最短路径，并保守取 `M≤(2R+1)^4`、`K≤2(2R+1)^4`（后者把 edge 两端各一个 radius-R box 都计入）。这给完全显式的 radius-only geometric constant。它**不证明** `(P)`。

## 4. 真实局部 resampling 的可用部分与不能偷渡的步骤

`Block.lean` 的 literal likelihood 是 site frameMass 的乘积乘以 bond predictorMass 的乘积。若 resample 一组 fine links，必须同时把所有读到这些 links 的 site tags、以及读到这些 site tags 或 changed links 的 bond tags 放入 affected set。保持其余 site tags 固定后，affected site/bond probabilities 仍按 conditional product 顺序归一化为 1；不能逐固定 tag 除以旧 likelihood，因为 hard branch 可使它为零。

局部 bare Pfaffian ratio 亦可用 finite-rank perturbation 控制，与全体 volume 无关：若只改 `n` fine links，`M_new−M_old` 的秩由这些 links 及其真实 cell-Q read support 决定。用两个 actual inverse bounds 和 finite-dimensional determinant identity，可给 `f_new/f_old` 的有限常数。它不是主要障碍。

真正障碍在 **boundary action expense**：局部 Haar-ball replacement 需付所有跨边界 Wilson faces 和所有 read support 穿越边界的 noise factors，最坏成本为 `β C |∂Ω|`。所以当前直接 conditional entropy argument 只给 interior *总*能量控制，带 `C|∂Ω|`；它不能推出一个固定 microscopic face 的期望趋零。把 `E S_Ω/|Ω|` 直接当作中心 face moment，是缺失的局部化步骤。

已有 `actual_curved_periodic_entropy.md` `(2)` 对一般 V 的总能量有效，但 `(3)–(4)` 的 local moment 用到了 bounded translation orbit index。一般非周期目标缺少这个对称性。其 §4 的 positive density of roots 结论仍容许 bad roots 聚成大岛，不能自动建立本稿 `(R)`。粗 plaquette curvature 很小与 bad posterior set 半径有界之间，也没有现成蕴含。

因此，本稿只把 `(7)` 作为精确 conditional extension。要把它变成一般 curved/rough 实际 theorem，至少还需在同一 tagged posterior 下证明 `(P)`，并从明确 target curvature/bad-region 几何推出所需 deterministic `G/B`。当前没有这个闭合，也没有构造 gap failure 的实际反例。

## 5. 对父任务 finite-defect actual transfer 的独立核对

父任务另行证明有限 target defect 的实际 posterior dominance。其核心可由 `(2)` 支持：`H_U=ReG_U+6xI≽0`。若原 target law 相对一个已 admission 的 flat target `V0` 满足 pointwise `ν_V≥a ν_V0`，则

\[
\mathbb E_{\nu_V}\operatorname{Re}G_U
\succeq a\mathbb E_{\nu_{V0}}\operatorname{Re}G_U-6x(1-a)I.
\]

这是同一 `m` 的真 law 比较，无需比较 conditional RMS。取 `a=1/2`。对 `q=||Q'(V)−Q'(V0)||`，平方范数不等式给出 `P'(V)≥P'(V0)/2−q²I`。若 flat gap 是 `δ0`，新 gap ≥`δ0/2−3x−q²`。

**必须保留的 fundamental/adjoint 因子：** 若 `d_max=max_b||V_b−V0_b||` 是 fundamental chord，则 adjoint link operator 差≤`2d_max`。最长实际 shortest path 是 `4`，所以 `q≤8d_max`，不是 `4d_max`。如果定义的参数已经是 adjoint link 差，才是 `q≤4d_max`。父任务已收到此修正。

若 `A=Σ_b||V_b−V0_b||`，原 trace noise 的 log density ratio 振幅≤`2βp A`；归一化后 RN density≥`exp(−2βpA)`。这是逐 `U,k` 比较，all tags 与 hard masks 原封不动。`βpA≤1/4` 给 `a=e^{-1/2}>1/2`。这个定理可完全闭合，但其 allowable curvature/defect budget 随 β 收缩；不能扩大为 fixed-density rough domain 或把多个缺陷的总预算改成单缺陷预算。

## 6. 验证范围

`verify_bad_radius.py` 只检查上述显式整数/有理数常数、正定二次型 slack 与 finite path congestion upper。它不模拟 Haar posterior、不证明 uniform limits、不做 Lean 完整形式化。独立执行记录与审稿见 `curved_pin_verification.txt`、`curved_pin_independent_review.md`。

原来源均按父任务下载的 pin 读取；新增论证在本稿逐步展开。源的 November `Bow.lean Plan.ballad/passport` 要求全 Train、momentum、axis ranked floor；这里仍仅处理 original first elementary retained quadratic 的一项 supplier。完整 sources 在原 push 中保留，但未证明它们的全 norm，也未证明全部 generated interactions、changing calendar 或完整 C15 closure。
