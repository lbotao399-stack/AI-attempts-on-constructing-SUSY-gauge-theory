# Canonical source 与 determining support 独立源审计

最后核对：2026-12-02（Asia/Shanghai）

审计范围：Issue #138 / C15 / Wilson–Majorana，PR #274 固定输入 c64603920bde112039193f27b9392c11a34f9faa，目录 n1/research/cliff40_20261126/04/renko_november_generated_admission/。已读取当前 main 的 AGENTS.md、n1/AGENTS.md、NOVEMBER-CONSTRUCTION-PRIORITY.md、COORDINATION.md、CONTRIBUTING.md，以及 live Issue #138。Issue assignee 为 Renko6626。

本审查是独立 AI 源范围审计，由 OpenAI Codex 子 agent 执行；继承本线程实际模型，不把上游文档的 Astra 标签当作本次模型证明。没有 GitHub 写入、账户或代理改动、购买费用。本次核查包括源文与下述不等式的人工数学审计；没有运行 Lean 或重放上游脚本。上游 Lean/精确检查只作为上游证据。

## 1. 原始物理对象

原始 history scalar 含 bare gauge density、全部实际 tag likelihood、各级 noise、Haar normalizer 与
\[
f(h)=\det(c)^{1/2}\operatorname{Pf}(C_fM)/\operatorname{Pf}(C_f),
\qquad M=D_W(m;U_0)+q^Tc^{-1}q.
\]
完整 normalized source functional 使用同一个 source-zero 原始 scalar denominator。Canonical quadratic 同时包含
\[
-\chi^TC_c\langle G\rangle\chi/2
+\eta^T\langle H\rangle\chi
+\eta^T\langle T\rangle\eta/2,\quad
H=M^{-1}q^Tc^{-1},\quad T=-M^{-1}C_f^{-1}.
\]
有限源读取应由该完整 functional 系数提取；不能漏掉 retained/mixed/source-only contact，不能对每个 charged word 分别 Haar 投影。

## 2. 核心文件的实际范围

### actual_longitudinal_mixed_support.md

给出任意有限实际 history 的 site-gauge covariance 和 ordered site-gauge jets，另可加一个真正 independent bond derivative。主界 (5) 中该 bond 仅对 incident to either endpoint 的至多 16 条正向 bonds 求和。任一 remote site mark 因 exact representation action 消失。

这是 mark-location/hull price。未旋转背景系数仍可能依赖全部 terminal links；(4) 中 physical score cumulants 保留 predictor/frame/tag/branch 的完整读取。因此 (5) 的小 hull 不是系数本身的 LocalOn determining support。对 arbitrary physical dictionary 的大小没有给出统一 bound。m>0 用于定量 block envelope；m=0 仅保留 Berezin-minor 表达的对称性结论。

### actual_orbit_tube_and_history_jets.md

证明原始 normalized history law 在 site polar radii 的 ℓ² budget 和 residual independent bond radii 的 ℓ¹ budget 下 TV≤2e²。Mixed ordered jets 付
\[
2e^2(4k\sqrt T)^k(8lT)^l
\prod_i\|A_i\|_2\prod_j\|B_j\|_1.
\]
真实 normalized derivatives 与 repeated/overlapping marks 的 contacts 均包含，但没有 distant bond 到 physical source 的指数距离价格，更没有 LocalOn coefficient decomposition。加入 bounded insertion 仍需其真实 insertion envelope。

Checkerboard orbit 的 raw TV logarithm 为 Θ(nt(cosh r−1))。这是该 unregrouped measure 方法的宽度障碍，不禁止先 connected regrouping 后的物理系数估计。

### frozen_chart_mixed_degree_20261201.md

在 first elementary L=3 bare、固定 admitted all-good chart、原始 scalar/retained cold receipts 和两个 fresh tree margins 下，有完整 canonical linear-source polynomial：
\[
L(u,v,Z)=E_\chi^\#+
\log\mathbb E_{Z,H}\exp(u\Delta+vC_1^H+v^2C_2^H).
\]
同一 root-fixed H 在所有 source occurrences 中共享，并在 connected log 前联合积分整个 component。Degree n 记录 Δ 次数，m 记录额外 η 次数。已证正 majorant 为
\[
\sup_o\sum_{X\ni o}e^{w c_B(X)}
\sum_{n,m}R^ns^m\|L_{X;n,m}\|_{h,\rho;\sup Z}\le C_{\log}.
\]
Original h 不缩；s≤1 为 proof subradius，原半径 η degree m 付 s^{-m}。此式不自动给出任意 volume 的 full original-ρ all-degree sum。Stronger grade-sum-before-root 需要原文另列 reserve；不能交换求和与上确界。

Canonical F=I 包含每 fine site 的全部 12 spin/color components。其他 local F、clover 等需真实完整 stencil/radii/representation envelope；normalized clover 的单/双 source leg 分别有 O(g^{-1})/O(g^{-2}) 价格。没有 arbitrary nonlinear/current commuting dictionary 的原半径统一范数。

## 3. 有限 canonical 读取族的新定理边界

以下已按本地最终稿 finite_source_curved_ordered_jets.md §§1–7 完成独立源范围与证明审查；ordered gauge jet 采用明确指数乘积的系数定义，retained marker 采用下文列明的实际 min 公式。

固定有限 original fine-site 集 T，保留其全部 12|T| 个 canonical η generators，记 M=12|T|。其余 η 设零是完整 functional 的兼容有限读取：不改 scalar denominator、retained χ 或其任意次数。遍历所有有限 T 覆盖完整 canonical local hierarchy，但价格允许依赖 T。

设每 active transported slot 付 frame coefficient K 和一个 native-cover 单位，A=K e^w≥1。若某项含 k1 个 C1 与 k2 个 C2，则
\[
m=k_1+2k_2,\quad d_\chi=2n+k_1,\quad
d_\chi+d_\eta=2n+m+k_1\le2n+2m.
\]
Fresh retained marker 满足 R≥A² 时，
\[
A^{d_\chi+d_\eta}/(R^ns^m)
\le(A^2/s)^m\le\max(1,A^2/s)^M.
\]
Curved frame 将支持扩大到 halo₁，diameter 增加至多 2；new hit 可付至多 3⁴=81 个 old roots。因此 remainder 在原 h,ρ 的 root-sup-after-total-degree-sum Hit 可付
\[
81e^{2\lambda}\max(1,A^2/s)^M C_{\log}.
\]
必须另加 deterministic transported quadratic reference 的真实原价格。此推导允许全 retained χ 次数：R≥A² 吸收 retained degree 的 frame/cover 增长。R、s、C_log 必须来自同一实际 chart 的 fresh quote。固定 canonical K,w 时 R 在晚阶段可增长，只说明存在可购条件，不是所有现成 quote 自动满足。

固定 ordered Grassmann derivative list I 的 coefficient norm 增加实际 slot radii 的倒数乘积：η 用 ρ_i，χ 用 h_i。没有额外 factorial；同一 generator 重复微分为零。求导后保留原 complete support，包括被微分掉的 source slots，方可保住 determining/anchor 价格。若还要对所有 derivative labels 求和，需要另付 slot/degree census。

对 j 个原序 gauge directions，在 outer radius ε 的 half tube 的 ordered Cauchy 费为
\[
(4jt/\varepsilon)^j(1+\operatorname{diam}Y')^{qj}.
\]
用独立未消费的 raw diameter reserve λ1 支付，显式因子
\[
(4jt/\varepsilon)^j
\sup_{d\ge0}(1+d)^{qj}e^{-\lambda_1d};
\]
j=0 因子取 1。所有微分作用于同一个原始 coefficient/germ；canonical order 不可擅自重排。这不意味着所有 j 的无权和收敛。

完整 canonical finite reads 编码相应所有 gluino correlations。含被积分 gauge field 的 nonlinear physical insertion 不能一般通过事后 η 微分再乘外部 coefficient 取得；仍需其真实 insertion/word support。该区别必须保留。

## 4. Curved center：采用已经全次数付费的旧半径

主 agent 已确认主定理使用 mixed-degree 已付的 δ_old，在选定且实际 admitted 的固定 W* 上构造同一 catalogue；不声称较大 δ_new 已对全源付费。Curved frame 的相对中心几何只需把付费 δ 代入
\[
\varepsilon=2^{-16}a\min(1,\delta,t_H).
\]
现有固定阶段价格 δ_old^{-1}=O(βB^8)。若实际 t_H=β^{-1/2+o(1)}、a 与 t_H 同阶、B 为 polylog，则 ε=β^{-3/2+o(1)}；不声称新 full-noise 的额外 √P 增益已经支付。

实际 fixed W* scalar chart receipt 是前提，不能从 identity chart 或所有 arbitrary curved V 自动推出。每个 label 的完整支持仍含旧 primitive/base reads，以及局部 frame stencils；整个归一化函数分母保持原始 source-zero denominator。

actual_curved_center_full_noise 的 larger radius
\[
\delta_{\rm new}=\min(1,\theta/(8A_*\beta pWt_f),H/(64\beta p))
\]
现成量化只用了 single squarezero quadratic probe。若未来提升到该半径，须将 joint H-before-log、retained Δ marker、η factors、Γ_S、old scalar 和 mandatory cold fees 放入同一真实 component graph 后 fresh re-quote，保留两个独立 tree margins。不能直接拼接两篇结论。该扩展在本次主定理之外。

## 5. Rough / center-active 严格障碍

c6ac8c8e 对应 native_loop_cost_20261201.md。其 lower 来自 actual_center_sensitive_generated_operator 的实际 normalized integral：L=3、m=0、允许的小正 pin、充分大 β 与兼容 period。Flat V0 与 fully frustrated rough Vπ 的 adjoint links 相同，而 generated operator 不同。

对整个 compact domain 上 complete additive normalized-log representation，
\[
K_{\rm active}\ge h^2c_*/96,\qquad
c_*=\frac{2\delta_*^2d_*}{L^3A_L},\quad
A_L=6+384L^4\,2(L-1)>0.
\]
Block row/column 的 active sum 分别至少 c*/48。因此全 compact-domain 输出不能采用 global adjoint-only atoms，center-active sector 不能付为 o(h²)。这不否定单个 curved/Healthy chart，不证明指定 large-hole atom 必非零。

Holey read label 可以保留原 edges 内的 fundamental loop parity。若改用 universal hole filling，对于尺度 R 的方环，
\[
c_B(Y)\le4\lceil R/B\rceil,\qquad
c_B(Y')\ge R^2/(2B+1)^2.
\]
固定 native exponential reserve 加固定 raw diameter reserve 均无法统一支付二次增长。保留 actual fundamental loop reads 可避免该失败。

Native loop-coordinate 的 ordered price 已有显式公式；设 v_B=(2B+1)^4、p_k=(q+1)k+2，
\[
4^{k+3}v_B^{p_k}p_k!(2/\epsilon)^{p_k}a^k e^{\epsilon c_B(Y)}
\]
支付 matrix entry 的 sup-before-sum。它只付读取坐标，不付 unknown generated coefficient 的任意复合。Anchor movement 与 origin-to-hit 必须另留独立 reserves。

Rough covered base 的 exact identity 不自动许可 ordinary Mayer log。完整 denominator 的 zero-free germ、coverage quotient 与 connected-log receipts 仍需 actual analytic supplier；real positivity、next-pin gap、mass trace 或 endpoint decay 均不替代它。

## 6. 最终独立验收：接受本文明确有条件的定理

**独立 AI 审查结论：接受 finite_source_curved_ordered_jets.md 的有条件 actual curved canonical finite-read theorem，限于它明确写出的实际 admitted fixed W* 与共同完整预算。** 没有发现妨碍该有条件结论的实质源范围或代数缺口。这不是无条件证明一个具体 chart 已取得全部 receipt，也不授予 C15 acceptance 或科学评分。

本次逐项核对如下：

1. 物理对象保持 source-zero 原分母及完整 χχ、ηχ、ηη contacts。有限 T 投影保留每站全部 color/spin slots，与同站 frame transport 相容；全 retained 次数没有截断。
2. 新价格 H_T=81e^{2λ}[A²H_#+(A²/s)^{12|T|}C_log] 由同一正 majorant 推出。关键 d≤2n+2m 与 R≥A² 的吸收正确。按 (n,m) 合并后的 coefficient norm 使用最大 degree 的 transport bound 即可，无需假定更强 subgrade-sum。Root-sup/grade-sum 的次序没有被交换。
3. 全读支持保留全部 source slots、H owners、word/primitive/score/guard/seed/base reads；frame 扩大 X⁺⊂halo₁(X)、cover≤cover(X)+d、diameter≤diameter(X)+2、new-hit multiplicity≤81，与固定曲基文的实际 stencils 相符。微分掉 source 字母后保留其读支持与 anchor 是必要且已明确执行的规则。
4. Half-tube 的 ordered jet 使用 exp(z_jX_j)…exp(z_1X_1) 的每参数一次系数，避开不同 vector-field 复合记号。Profiles 预先固定、重复 directions/links 合法；Cauchy 与独立 diameter reserve 的 P_{qj}(μ) 价格正确。Grassmann ordered list 的实际 radii 倒数乘积正确；无额外 factorial，重复 generator 给零。
5. R=min(t_f^{-1},ε_Δ/(eD_*)) 的实际选择已展开为 t_f≤A^{-2} 与 eD_*≤ε_ΔA^{-2}（D_*>0）；D_*=0 时只需前一条。全文要求选定 R 的 retained cold fee 与完整旧 scalar/source/shift costs 共同重新报价。因此没有把晚阶段可行性偷换为任意现成 receipt 已付清。
6. 采用已经覆盖全 mixed-degree family 的 δ_old；未把 single-quadratic δ_new 用作全源结论。固定 W* 的实际 scalar receipt、原 Target.issue side cutoff、signed bare mass window、nonwrapping slack、两套 tree reserve 和额外 raw diameter reserve 均保持为显式条件。
7. 有限 coarse retained source 集 S 的 raw norm ≤exp(NH_T) 由 nilpotent log、source-root hit census 与 exterior submultiplicativity 得出；全文正确区分 connected L coefficients 与 raw Z moments，并没有将 disconnected products 免费连接成一个 hull。

保留的限制：没有 T-uniform all-source Banach norm；一般 gauge-dependent/nonlinear/commuting physical dictionary 仍须原 integrand marked insertion 的完整真实账目；arbitrary rough covered chart、下一步 incoming W、all-depth calendar uniformity、critical trajectory 与完整 C15 均未证明。有限 T 常数可随源 footprint 指数增长，原半径恢复不等于统一物理分辨率极限。

审查方式是独立阅读 pinned sources、最终稿和逐式数学核对。本审查没有运行 Lean，也未独立重放随稿精确脚本；不把作者执行或上游 Lean 记录写成自己的执行。该结论属于独立 AI 审稿，不是外部人类同行评审或形式化验证。

## 固定源

以下链接全部固定在 c64603920bde112039193f27b9392c11a34f9faa：

- [actual_longitudinal_mixed_support.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_longitudinal_mixed_support.md)
- [actual_orbit_tube_and_history_jets.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_orbit_tube_and_history_jets.md)
- [frozen_chart_mixed_degree_20261201.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/frozen_chart_mixed_degree_20261201.md)
- [actual_frozen_chart_quadratic_tube.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_frozen_chart_quadratic_tube.md)
- [actual_curved_center_full_noise.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_curved_center_full_noise.md)
- [curved_plaquette_frame.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/curved_plaquette_frame.md)
- [actual_center_sensitive_generated_operator.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_center_sensitive_generated_operator.md)
- [native_loop_cost_20261201.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/native_loop_cost_20261201.md)
- [holey_native_center_selector_20261201.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/holey_native_center_selector_20261201.md)

