# C15：原 E6 常数构造不能准入 elementary L=3

最后核对：2026-12-02。任务 cliff40-04 / Issue #138 / PR #274；Wilson–Majorana，现有负责人 Renko6626，归属不变。研究输入固定为 c64603920bde112039193f27b9392c11a34f9faa。作者：原生 OpenAI Codex 主会话；独立审查：单独 Codex 子上下文 cutoff_review，属于内部 AI 审查。本任务只写自己的 outputs；GitHub 全程只读，没有购买 credits、改动模型、修改远端或调整评分。

**本次将“尚未证明原 cutoff 允许 L3”加强为一个可精确核查的构造障碍。** 沿原 E6 实际调用的 E04 → max_prices → scopes → Target.issue 展开，作者展示的共同常数必有 Amax>2√d，而 L3 的 Goals.fine 对任何正 τ 都要求 Amax<9√d/8。因此，这一现成构造无法提供原 elementary L3 的首次 admission；单纯优化取整、改 cutoff 合并方式或推迟耦合均不能修复。

这里否定的是**来源所展示的这套常数构造**。没有证明所有可能的 Maximum 常数都有此下界，也没有证明物理 L3 chart 不存在。完整 C15、GrantBodies/Cash 和原半径的 full determining-support catalogue 仍未完成。本次不重做有限源提升。

## 1. 对象、接受条件与 November 溯源

本次直接读取当前 main 的 AGENTS.md、NOVEMBER-CONSTRUCTION-PRIORITY.md、COORDINATION.md、CONTRIBUTING.md；核对 live Issue #138 及六条评论、PR #274、November PR #268 的当前说明。PR #274 实际 head 与本任务 pin 一致。C15 原判据仍要求同一完整 blocking step 的全部输出满足下一输入域，保留完整源、协变性和 normalization；没有降低它。

指定 November donor：
yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7。
它实际携带下面的 E6 证明。对照 October
yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464，
独立审查确认下列五个关键文件的 Git blob 相同；November 路径多一层 proof/。这不是只凭 October 摘要推断 November 行为。

| November 原文件与位置 | 本次读取的声明/用途 | Git blob |
|---|---|---|
| [Work/E04.lean 205–215, 282–307](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Work/E04.lean#L205) | capacity、answer 的实际常数 | 709863fc47e757070c84c05275910e1a2879a853 |
| [E6/Room.lean 95–108](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Room.lean#L95) | max_prices 原样取得 E04 witness | 0abc712b26df9b65fc48c350a3ba73a301a5b5c8 |
| [E6/Peak.lean 63–86](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Peak.lean#L63) | Goals、scopes 的几何门槛 | 616813ff455ba34cf04fbe169bf3895356d487fa |
| [E6/Issue.lean 94–108](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Issue.lean#L94) | 三个 cutoff 与 GrantBodies/Invoices | 57db92d25ccd61b2dffc19ffe46482048f269e44 |
| [E6/Quotation.lean 47–57](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Quotation.lean#L47) | recommends 消费 inherit_bills cutoff | c869256627bd67b0279b22b431c4cb43f621490d |

November [Beam/Insertion.lean 57–63, 116–118, 150–152](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Beam/Insertion.lean#L57) 的 shoresideK、siteK、ticketM 均消费同一实际 Cash。其证明使用 Cash 的 covers、funds、licenses、localP 和 intake。该源插入传输并不替调用者创建 L3 Cash。故这里是 November-to-SYM 的真实前置供应缺口。

November [Runnel/Token.lean 31–35, 72–78](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31) 还要求共同复域、真实 LocalOn、逐 label gauge law、精确重建和行列预算。本报告没有把有限窗口解析性当成这些条件。

## 2. 将隐藏的 Amax 展开

令
\[
d=P.top.clip.direct>0,\qquad s=\sqrt d>0,
\]
\[
\operatorname{cap}(a)
=(\#\mathrm{PlaqAxes}+1)a.paths+\sqrt{a.clip.direct}.
\tag{1}
\]

Stage.paths_pos 为正；原 capacity_ge 明确给出
\[
\operatorname{cap}(P.top)\ge s,\qquad
\operatorname{cap}(P.below)>0.
\tag{2}
\]
E04.answer 从 E03 取得 C>0，随后选择
\[
A_0=\operatorname{cap}(P.top)+\operatorname{cap}(P.below),\qquad
A_{\max}=2A_0(1+C).
\tag{3}
\]
Room.max_prices 随后调用 Work.E04.answer Work.E03.answer P 并沿用返回的 A；Target.issue 再将这个 A 传给 Coat.scopes。

所以沿这条**展示的构造**，
\[
A_0>s,\quad 1+C>1,\quad \boxed{A_{\max}>2s.}
\tag{4}
\]

这不依赖 SU(2) 的具体 plaquette 数，也不需要猜测 J、p 或实际耦合值。只要使用此 Teller/E04 构造，(4) 就成立。这里的 Amax 是 scalar geometry supplier 的共同常数，与上一有限源报告的 frame amplification A 或 R=A² 无关。

该共同常数同时支付两侧 LaneCounts、clamp scale 与 Maximum。其下界来自这种统一上界的选法；它不是物理 field 的下界或某个实际曲率的实测值。

## 3. L3 与现有 Goals.fine 严格冲突

原条件为
\[
\frac{2}{s}\left(\frac{A_{\max}}{L^2}+\tau\right)<\frac14,
\qquad \tau>0.
\tag{5}
\]

取 L=3。由 (4)，对于**任意正 τ**，
\[
\frac{2}{s}\left(\frac{A_{\max}}9+\tau\right)
>\frac49>\frac14,
\qquad \frac49-\frac14=\frac7{36}.
\tag{6}
\]
因此对原构造 witness，Goals.fine 本身失败。不是只缺少 cutoff 的某个数值上界。

原 scopes 更具体地固定 τ=s/32。此时
\[
\frac{2}{s}\left(\frac{A_{\max}}9+\frac{s}{32}\right)
>\frac49+\frac1{16}=\frac{73}{144},
\tag{7}
\]
超出 1/4 的余量至少严格大于 37/144。

原 proof 选择自然数 n>Amax/τ=32Amax/s。由 (4)，
\[
n>64,\qquad n\ge65.
\tag{8}
\]
Target.issue 将三个自然数 cutoff 取 N+n+M，所以同一展示构造给出的总 cutoff 也至少65。**65 是这一证明方法给出的必要下界，不是已证明可用的最小块比，也不是充分的实际 admission 条件。** 另两个 cutoff 或实际 Amax 可以更大。

∃A 和 ∃n 的定理类型本身不约束所有其他可能 witnesses。式(8)只追踪正文给出的 E04/scopes witness；不能据此宣称所有证明或物理模型必须 L≥65。

## 4. 可以严格改进的数值部分，以及它的限度

原线性 cutoff 很保守。保留 τ=s/32，直接化简 (5)，精确得到
\[
L^2>\frac{32A_{\max}}{3s}.
\tag{9}
\]
因此 fine 这一项的最小自然数 cutoff 可取
\[
n_{\rm fine}=\left\lfloor
\sqrt{\frac{32A_{\max}}{3s}}\right\rfloor+1.
\tag{10}
\]
这是 strict inequality 的取整；若平方根恰为整数仍须加1。所有 L≥n_fine 都满足 (9)。它将线性依赖改为平方根依赖，但 (4) 仍使 n_fine≥5，故无法得到 L3。n_fine=5 并无保证；它只是统一下界。

如果允许重新选择正 τ，则 (5) 可满足的充要条件是
\[
A_{\max}<\frac{L^2s}{8}.
\tag{11}
\]
必要性由丢掉正 τ 得出；充分性可取
\[
\tau=\frac12\left(\frac{s}{8}-\frac{A_{\max}}{L^2}\right)>0.
\tag{12}
\]
noise 条件只是 W>2(Amax+τ)/√(P.bind.penalty)，与后置 W→∞ 相容。L3 的锐条件正是 Amax<9s/8；(4) 排除它。

另外，Issue.lean 只从总 cutoff 推出 L≥N、L≥n、L≥M，因此可将 N+n+M 改为 max(N,max(n,M))；同一后续证明不需要额外条件。这是 cutoff 合并的逻辑改进，不改变物理对象。保留原 scopes 时它仍至少65。

这些是解析推导的局部改进，未修改上游 Lean，也未声称完成 Lean 编译。它们揭示：下一步需要改善实际 geometric supplier，继续雕琢整数 cutoff 没有用。

## 5. 与原 SYM 参数的兼容范围

受影响的 recipient 是原 first elementary L=3、incoming W=0、temporal AP seam、完整 tags、原 Haar/noise normalization、全部12分量 canonical/retained sources，bare signed mass window
\[
|m|\le \gamma=\frac{2}{L^3(L^2-1)}=\frac1{108}.
\]
这些来自原 W2/W5 与 #274；本报告不改变任何一项。

#274 pinned [actual_curved_center_full_noise.md §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_curved_center_full_noise.md#L7) 已明确要求实际 admitted L3 chart receipt。其条件结论可以保留；本报告说明原 Target.issue 的展示构造不能供应这个 receipt。

Amax/s>2 发生在选 L 以前。延迟 x/β、缩小证明用 source parameter、重付 cold fee、令 R=A² 或把 target center 曲率取更小，都不改变原构造的这个比值。即使中心恰平坦，若不重新证明只针对该域的 Maximum/ready 供应，沿用相同统一常数仍会遇到 (6)。

把 L 直接换成更大奇数会改变待匹配的 fermion blocking schedule；(8) 不授权这类替换，也没有证明 direct L 与 composed ratio-three 核相同。原 signed Pfaffian、contacts、saturation、原源半径没有被拿来支付几何缺口。

## 6. 下一份真正需要的证明

Peak.ready 的 fine 分支使用 Maximum.phi，将实际 guide 控制为 Amax/L² 乘原 t；noise 分支另由 paysGuide 支付。这暴露了一个具体可研究的入口：

在同一原 L3 measure、原 primitives、原 masks/flags 和所需非平坦域上，证明实际 fine guide 的更细上界
\[
\|\mathrm{guide}(p)\|\le a_\phi\,t,\qquad a_\phi<s/8,
\tag{13}
\]
并保留 ready 的其余完整供应。随后选 0<τ<s/8−aφ，才可能重新证明 fine safety。若坚持写作 Aφ/L²，则需 Aφ<9s/8。noise 常数可分开支付，避免把两个 stage 的统一 LaneCounts/clamp 上界全塞进 fine 门槛。

(13) 是明确的**未完成目标**，本报告没有证明它。不能通过重新命名 A 或凭平坦 replica 直觉得到它。完成后还必须补齐：

- Grant.order 在同一个原 L3 的实际 earned/PointCharge 供应。November [ABSOLUTE_SUMS/Grants.lean 47–60](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Push/ABSOLUTE_SUMS/Grants.lean#L47) 仍调用 (grants P).precedes。
- recommends 的原 L3 support-budget 供应。November [Receiving.lean 24–39, 138–147](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/AnalyticNext/CONNECTED_ACTIVITY_JETS_E6/Receiving.lean#L24) 把它追到 core_bills → coreL → Fees.exponent 的 pre-L reserve。
- 原 Works、Stamp、Intake、safety、相同 normalization 与完整 source/support 目录，不能只交一个改善后的数字。

因此当前最有用的工作是专项 L3 fine-guide/safety 估计或另一套同一原 posterior 的 full connected support 证明；有限窗口源预算已经有独立成果，无需再次证明来绕过此 gate。

## 7. 验证与审查

实际运行：
python -I -B outputs/verify_e6_l3_cutoff.py

结果：主会话与独立 reviewer 分别运行，均 exit 0，2370 项整数/有理数检查通过。脚本用 Fraction 和整数平方根核对锐 cutoff、严格边界、构造常数族、自由 τ 条件和反例控制；其中 A/s=1 的抽象参数可以满足 L3，是防止把“原构造失败”扩大成“所有参数失败”的负控。解析证明 (1)–(12) 承担一般结论，有限枚举不被当作其替代。

[精确算术脚本](verify_e6_l3_cutoff.py) 与 [独立审查](cutoff_independent_review.md) 均在本 outputs。独立 reviewer 自行读取原始文件并核对构造链与不等式，随后通读最终主稿和脚本，确认 §6 的两个 fine-guide 常数约定及未完成范围；本次来源链、算术和范围审查通过。未发现 PATH 中的 Lean/lake；没有安装软件、运行全项目构建或声称本地 Lean 验证。也没有模拟实际 Haar posterior。

本次取得的是原 E6 构造对 L3 的严格不兼容结论及可改进的数值 cutoff。尚未完成 L3 的替代 admission，也不关闭 Issue #138/C15。

