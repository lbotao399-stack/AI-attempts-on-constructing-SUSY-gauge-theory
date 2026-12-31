# 独立来源与局部 posterior barrier 审查

最后核对：2026-12-02。Issue #138 / cliff40-04 / Wilson–Majorana / C15；研究数学输入固定为 PR #274 `c64603920bde112039193f27b9392c11a34f9faa`。本审查由实际原生 `gpt-6.1-sol`、`reasoning_effort=high` 独立子 agent 完成，属内部 AI 来源与数学审查，不是外部人类审稿或完整形式验证。没有 GitHub 写入、push、项目配置修改或所有权变更。现有 Issue assignee 为 Renko6626；操作者为委托本聊天的用户。

本审查先完整阅读上一任务 `curved_pin_result.md`、`conditional_bad_radius.md`，随后阅读实际 recipient 能量/RMS 证明、October kernel 与 November donor，并只读核对 live Issue、PR 评论及当前 main 的四份协作文件。**最终 Astra 稿的逐边真实热噪声下限与单边曲率 moment barrier 均通过独立审查；显式有限参数下后者达到 49/256。它击破把缺陷内部直接当作 good 的 (P)，未击破缺陷外部的 (P) 或实际 pinned gap。**

## 1. 已核对来源与不可重复宣称的已有结论

当前 main `AGENTS.md`、`NOVEMBER-CONSTRUCTION-PRIORITY.md`、`COORDINATION.md`、`CONTRIBUTING.md` 已经通过只读 GitHub 工具读取。live [Issue #138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/138) 的 acceptance 仍要求 volume-independent weighted row/Gram、真实 gauge determining support、common complex tube、ordered jets，并且保留 contacts、changing calendar 和原物理 sources。单个 quadratic gap 不能关闭此 Issue。

本次只读观察的 main 四份 blob SHA 依次为 `c213b7184d68cad5eeba65358e50b3eeffebd4c9`、`2291965f892ce36cbf42b84f2bae7d3afae8bd76`、`7ce8c528b4c01424743b9e6ea04677cc25589c03`、`102277df991646e9e8250bd7e91bef2d744495a8`。PR metadata 独立查询确认其 live head 恰为 `c64603920bde112039193f27b9392c11a34f9faa`，state=open、draft=true、base=main，尚未 merged。

关键不可变来源与本次读取到的 Git blob 标识如下。commit 是数学版本，blob 是文件身份；未另行制造或重复计算文件哈希。

| 来源 | 固定 commit / blob SHA | 实际声明或行号 |
|---|---|---|
| recipient `04/renko_november_generated_admission/actual_curved_periodic_entropy.md` | commit `c64603920bde112039193f27b9392c11a34f9faa`；blob `034de8738071073bb8d485b4bca0e22a7c2e3f3d` | §§1–2；第52行开始恢复局部矩；第68行强调 h 损失；第157行明确 arbitrary V 平均结论不供应指定 root/operator norm |
| recipient `09/actual_local_rms_bridge.md` | commit `e4839f6c9cc57e21d0992fafc54f5c765ddc9d18`；blob `ee096174a084ae9541068b2ee6c0f861eed803fb` | §§1–3；§6 第169行起 rough good-event obstruction；§7 第177行起 all-flat supplier |
| recipient `09/all_v_orbit_quadratic_gap.md` | commit `e4839f6c9cc57e21d0992fafc54f5c765ddc9d18`；blob `0a2e09dc75ce91a60e350b74582028a7d1359c65` | §2 第26行起实际同-tag orbit mixture；§3 第36行起旧 vMF variance，第42行给较保守 radial estimate |
| October `YM/RG/Block.lean` | commit `3456e5e75cf8d4cd558955a5c7638fba2d68f464`；blob `b5b53828c5fb3fe94e1a69a4b0a24625371290ad` | frames/connector/prediction 36–45；likelihood 49–51；noise 68–69；chosen 123ff |
| October `YM/RG/Patch.lean` | 同 October commit；blob `1ba0ee683120d9355e9501b8139a31e8b8b752b8` | KernelChoices 37–45；Branches 182–185 |
| November `proof/YM/QCD/Flume/Bow.lean` | commit `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`；blob `a69e2a13cd3e5d39e6d3800a51a600c6bb907cda` | Plan/ballad/passport 19–30；spark_k 34–36 |
| November `proof/YM/QCD/Flume/Laurel.lean` | 同 November commit；blob `e6cd63776ad17e7c002a6761c206b32a1ddc8151` | ranked 第16行；rated 第33行；ranking 第56行起 |
| November `proof/YM/QCD/Flume/Divvy.lean` | 同 November commit；blob `bbe1f23b0bf443731b23bd23a77b9763f4a08a38` | hall 第45行；new_law 第73行起 |

固定 pin 下的 `actual_curved_periodic_entropy.md`：

- §1 的能量估计 (2) 对任意实 target V 有效：保留原 Haar、tags、branches、同质量 Pfaffian 与完整 noise，利用全局 lift Haar ball 下界 partition，再比较 β 与 β/2。
- §2 的逐 face/pin moment (3)、逐 root RMS (4) 使用 target 的 translation stabilizer，orbit index h 明确进入常数。没有对一般 V 证明相同逐位置结论。
- §4 的 arbitrary weak-curvature 结果是正密度 roots 的 mixed-contact lower。它允许所有失效 roots 聚成一个大岛，不推出任意指定 root moment，也不推出坏区半径有界。
- `actual_local_rms_bridge.md` §6 已给出 coarse curved face 与完全小 fine-face/pin 事件不兼容的确定性障碍；它否定“所有 V 上局部完美 good-event probability 趋零”，未否定实际 next pin。

[PR 评论 7324648575](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/274#issuecomment-7324648575) 明确限制 curved entropy gap 为 bounded translation index；[评论 7325925504](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/274#issuecomment-7325925504) 明确把 flat unpinned crossing 与 subsequent pin 区分；[c6460392 审查评论](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/274#issuecomment-7327749770) 没有提供一般局部 curved posterior moment。评论中的 ACCEPT 不是本次独立证明的替代品。

上一任务的有限弱缺陷 RN transfer 使用总 target tilt βp Σ_b d(V_b,V_b⁰)；它允许的曲率随 β 收缩。它与本次固定强度单边 rough moment barrier 的命题、量词及机制不同。已有 all-flat gap、bounded-period curved gap、总 defect budget transfer 不作为本次新贡献。

## 2. 最终数学稿交叉审查：通过

审查对象为本次 `astra_local_posterior.md` 的实际最终论证。以下两类下界性质不同：热噪声下限是真正逐边、任意 target、体积一致的有限温度结论；固定曲率障碍在每个固定合法 torus 上取低温极限，有限温度阈值依赖该 torus 的 N_f。

### 2.1 一个 root 的真实 posterior 热噪声下限

取粗边 b 的一个端点 X，对整个 fine cell X 作同一个 g∈SU(2) 的合法 gauge transformation。原 Wilson action、同质量定向 Pfaffian、同一 tag 的 likelihood 不变，原 prediction 与实际 root transport 按端点变换。AP sign 是相同 scalar。

严格可审查的 Haar augmentation 是

\[
d\rho(U,k,g)=Z^{-1}f_m(U)\operatorname{likelihood}(U,k)
e^{-\beta S_V(U^g,k)}\,dU\,dg.
\]

其 transformed variable `U'=U^g` 的 marginal 正好为原 fixed-V posterior ν；固定 held `(U,k)` 后的 g conditional law 才是下述 vMF law。此处不能误用 `ν(U)⊗dg` 的 gauge average 来替代 ν。

以四元数 q∈S³ 参数化 g，每个 incident fundamental trace 是单位系数的实线性式。只有八个相邻原 noise factors 变化，故条件密度正比 `exp(h·q)`，其中 `H=|h|≤8βp`。存在由 held variables 决定的单位四元数 a，使 `e_b(q)²=4[1−(q·a)²]`。

选择轴向 h，令 x=q₀、A(H)=E_Hx。even Haar marginal 的 density 正比 `sqrt(1−x²)`，按 `cosh(Hx)` 重权后 `E_Hx²≥1/4`；因此轴向 second moment 最大。积分分部给 `H(1−E_Hx²)=3A(H)`，从而每个方向的 `Ee_b²≥12A(H)/H`。H=0 时连续值为 3，已在稿中明确覆盖。

独立微分核对：`A'=1−A²−3A/H`。令 `l=H/(H+4)`、F=A−l，则

\[
F'+(A+l+3/H)F=5H/(H+4)^2.
\]

积分因子 `H³ exp(∫₀ᴴ(A+l))` 的 0 端边界为零，故 F≥0，给出真正的同-law逐边下界

\[
\boxed{\tau_b^2\ge\frac{12}{H+4}
\ge\frac3{1+2\beta p}.}
\tag{R1}
\]

所有 zero-likelihood fibers 原样保留，不除单个 tag 权重、不改 signed normalization、不使用 gauge quotient。由此，任何一条 good edge 满足旧 `(P):τ_b²≤1/432` 的必要条件是 `βp≥1295/2`。这个必要条件在固定 p 的低温极限中消失，不是低温 pin barrier。源的 root-orbit/vMF 机制已有；本稿的新增角色是对准确的 root-link moment 给出定量必要条件，未重新申报旧 gap theorem。

### 2.2 固定非平坦单边缺陷的实际曲率下界

选择固定、足够大的 eligible torus，取一个完全位于真实下一 `3⁴` block 内的 coarse plaquette；其中一条正向边为 A，其余所有 coarse links 为 I。a=d(A,I)、c=||Ad(A)−I||，d 是 fundamental chord。原 elementary L=3、W=0、同一 bare admitted mass m、p、J、Branches、AP seam 和全部 tags 保持不变。

对每个实际 history，逐边 unitary telescoping、非交换 L×L fine 填面与 `||Ad(g)−I||≤2d(g,I)` 给出

\[
c\le\sum_{b\in\partial q}e_b(U)+
2\sum_{f\in\mathrm{fill}(q)}d(U_f,I).
\]

填面有 L² 个 fine faces，`S_W=Σ_f d(U_f,I)²/2`。同一真实 posterior 下的 Minkowski 与 finite Cauchy 于是给

\[
c\le4\max_{b\in\partial q}\tau_b+
2L\sqrt{2E_\nu S_V}.
\tag{R2}
\]

noncommuting conjugations 必须全部保留；contractible plaquette 的 AP signs product 为 +1。该式没有把 total energy density 当作 center face 上界。

在 identity fine reference 的原 product Haar ball 上取 d=β⁻¹ᐟ²。原 all-tag estimate 保证 `d(P_b,I)≤Cd`，其中

\[
C=C_{pin}=L+128RD_0(C_F+1),\quad
K=48+2pC^2/L^4.
\]

特殊 target pin 的 price≤(a+Cd)²/2，其二次项已包含在全部 4N_c 边预算，故 `S_V≤N_fKd²+pa²/2+paCd`。球的 probability Haar measure 至少 `(d³/24)^{4N_f}`。

用辅助 `Z*(s)=∫Σ_k likelihood(U,k)f_m(U)e^{−sS_V(U,k)}dU`，保持同 m、Pfaffian、p、J 和 tag/kernel choices。精确恒等式 `E_ν exp(βS_V)=Z*(0)/Z*(β)`、`Z*(0)≤f_max` 与同球下界给

\[
\boxed{E_\nu S_V\le E_\beta(a):=
pa^2/2+paC/\sqrt\beta+
(N_f/\beta)[A_0+6\log\beta],}
\quad
A_0=6\log(10/\gamma)+K+4\log24.
\tag{R3}
\]

这是辅助 compact 积分，无需声称物理 stage 在 β=0 有 admission。原 oriented Pfaffian 在共同 bare window 内严格为正；未取绝对值。结合 (R2) 得

\[
\boxed{\max_{\partial q}\tau_b^2
\ge\tfrac1{16}[c-2L\sqrt{2E_\beta(a)}]_+^2.}
\tag{R4}
\]

每个固定 eligible torus 上，

\[
\liminf_{\beta\to\infty}\max_{\partial q}\tau_b^2
\ge\tfrac1{16}[c-2La\sqrt p]_+^2.
\]

当 `A=exp(iθσ₃)`、0<θ<π，a=2sin(θ/2)、c=2sinθ，右端恰为
`sin²(θ/2)[cos(θ/2)−3√p]_+²`。这证明原允许的小固定 p 下，任意小但固定非零曲率也可阻止完全不含 curvature 项的 moment 趋零结论；它不自动违反固定阈值 `1/432`，还必须比较大小，并检查实际 Healthy cutoff。

### 2.3 最终有限参数与 49/256 常数

取 `A=iσ₃`、`p=1/2304`、`m=0`，故 a=√2、c=2。令

\[
\mathcal A=N_fA_0,\qquad
\mathcal B=\sqrt2pC+6N_f.
\]

若

\[
\boxed{\beta\ge\max\{1,4608\mathcal A,
(4608\mathcal B)^2\},}
\]

则 `logβ≤√β`，(R3) 至多
`p+𝒜/β+𝒝/√β≤p+1/4608+1/4608=1/1152`。
所以 `6√(2ES_V)≤1/4`，由 (R2)

\[
\boxed{\max_{b\in\partial q}\tau_b^2
\ge[(2-1/4)/4]^2=49/256>1/432.}
\tag{R5}
\]

此有限 β 选择、四元数角公式、ODE algebra 与非交换 3×3 filling 均已独立审查。独立重跑
`python -I -B outputs/verify_local_posterior.py` 得 `PASS: 285 exact rational checks`。脚本仅检查有限代数与常数，不采样真实 Haar posterior、不证明 uniform limit，也没有 Lean 编译。

p 的权限来自 October `Patch.lean:37–45`：KernelChoices 只要求 penalty_pos；`Branches:182–185` 的三个字段不涉及 penalty。因此这是原允许 kernel family 中的固定正 p 实例，不能宣称对任何已经指定的任意 p 都已得到同一 barrier。取 m=0 是合法 bare input；若另附 chart receipt，仍须独立满足其条件。

四条 plaquette 边均落于同一 next block 内，才直接否定把该 block 当作 good 的 (P)。若将整个缺陷 plaquette 邻域及必要 collar 划为 deterministic bad set，本证明不再约束外部 good edges。它没有提供 bad region 蔓延或 `D_out+Q'^*Q'` gap failure 的反例。有限阈值 β₀ 含 N_f；没有交换 thermodynamic 与 low-temperature limits。
## 3. 局部 resampling：可证接口与方法 barrier

October [`Block.lean:36–79,123ff`](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L79) 的 literal likelihood 是 site `frameMass` 的乘积乘 bond `predictorMass` 的乘积。`chosen` 先对 bond tags 求和，再对 site tags 求和。

局部改 fine links 时，应把所有读取这些 links 的 site tags、所有读取 changed links 或 changed site tags 的 bond tags纳入 affected closure；保持其余 tags 固定。此时 unaffected likelihood 才能真正提出积分，affected tags 才能按同一 product 顺序归一为 1。固定某个旧 tag 后除以旧 likelihood 不合法：原 branch 规则可以给它零质量。严格的条件概率只能在 a.e. 正 conditional denominator 上讨论。

bare Pfaffian 的长距离相关本身不阻止一个有限 local ratio。若只改 n 条 fine links、触及 a 个真实 fermion-Q cells，则

\[
\operatorname{rank}(M_{new}-M_{old})\le24(n+a).
\]

理由是每条 Wilson link 改两端 12-dimensional rows；每个 cell 的 ΔQ 秩至多 12，而 Gram 差分成两个 rank≤12 的项。由 `||M||≤10`、`||M^{-1}||≤1/γ`，对 rank r perturbation，矩阵 `M_new M_old^{-1}` 至少有 n_total−r 个特征值 1，其余特征值模≤10/γ。两方向相同论证加上正的原定向 Pfaffian 给

\[
(10/\gamma)^{-r/2}\le f_m(U_{new})/f_m(U_{old})
\le(10/\gamma)^{r/2}.
\]

这是一项体积无关 local supplier；它不声称整个 posterior 有 Markov 性。

真正尚未支付的是所有跨 resampling 边界的 Wilson faces，以及所有 predictor/frame read support 穿过边界的 noise factors。最粗界保留一个 `β C(J,p)|∂Ω|` 代价。conditional entropy 除以 β 后，该项仍为 `C|∂Ω|`；固定 Ω 后不会随 β 消失。扩大 Ω 可以改善体积平均，却不能由非负性把平均能量原样赋给中心 face。要得到中心 moment，仍需 decay/mixing、boundary screening、weighted replacement 或另一个直接 coercivity supplier。

此处的边界论证是对该证明路线的严格缺项审计，不是固定真实全 posterior 的反例。§2 的 (R1)、(R4)–(R5) 才是本审查通过的真实 posterior moment lower bounds。

## 4. November Bow passport 的精确要求

donor 固定为 `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7`。已独立读取 [`Bow.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Flume/Bow.lean)、[`Laurel.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Flume/Laurel.lean)、[`Divvy.lean`](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Flume/Divvy.lean)。

`Bow.Plan j` 字段为 `δ>0`、`0<μ<1/2`、`2≤j`，以及

\[
\forall v:\mathrm{Train}\ j,\;\forall p\in\mathrm{realCube}\ \mathrm{zone},
\;\forall a,\quad2\mu\le\Re(\mathrm{ranked}\ v\ \delta\ p\ a).
\]

`passport(h:2≤j)` 从 `Divvy.new_law h` 的 δ,b>0 及全 Train/baseCube/axis 的 hall lower出发，取 `μ=min(b/2,1/3)`，再用 `Laurel.ranking` 转移到 ranked。

`ranked` 是对全部 Signed 坐标变换的 hall 平均；hall 是 `(hemi+δ steps)/(divisor 1+δ)`。`new_law` 还依赖 `size_q` 的二次 lower、`positive_home`/`rise_zone`、`sensitivity` 的共同 analytic bounds 与 divisor control。随后 `Bow.Plan.spark_k` 调用 `rated` 的 Moderate bounds，并用 `ballad` 建立共同 analytic square-root branch。这不是“任意一个 finite real matrix 有 gap”即可实例化的黑箱。

本任务的 recipient 结果最多供应 first bare stage 的实际 retained quadratic/pin 接口；没有给出 recipient→Train、ranked identification、所有 analytic/support hypotheses、changing scale、full sources 或 generated W 的实例化。本审查未编译 Lean，未把 donor 的原编译或其他 PR 的 finite verifier success 计成本次形式验证。

## 5. 审查结论与剩余首缺口

最终稿同时证明了逐边体积一致的 `τ_b²≥3/(1+2βp)`，以及固定非零曲率单缺陷在小固定 penalty 下的实际 moment barrier；具体有限参数给 `49/256`。原 measure、tags、Haar、同质量与物理 AP 约定均保留，285 项有理数核对独立重跑通过。它超出了旧确定性 good-event obstruction，因为直接量化真实 posterior 下的 root-link RMS；但不能包装为 actual pin counterexample。此前源中的 root-orbit 方法仍正确归于已有结果。

有限 rough defects 的外部 (P)，以及任意局部弱曲目标上的 volume-uniform 指定 root moment，当前来源未闭合。本审查没有找到可严谨推进到“坏区及 collar 外部仍必然违反 (P)”的反例。下一有效工作需真正控制边界影响，或直接在实际 integrated energy 中补足坏区几何；不得用全能量密度、正密度 good roots、任意 frozen exterior 条件概率或全局 RN defect预算替代这一缺项。

最终状态：Astra 成稿已逐节核对；`verify_local_posterior.py` 已实际独立 replay，285 项通过。当前环境未找到 Lean/lake，本次没有 Lean 编译或完整 Haar 理论形式验证。只修改本独立审查文件。
