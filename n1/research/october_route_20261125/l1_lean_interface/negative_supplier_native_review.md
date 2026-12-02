# 独立数学与 source review：mesoscopic supplier 的准确边界

最后核对：2026-12-02，Asia/Shanghai。

审阅角色：独立 AI 数学/source review 子代理。直接读取不可变 GitHub 文件及上次本机报告；未修改项目、GitHub 或其他任务文件。本文审阅的是本次主代理提出的实际源推论和其适用范围，不声称重证 owner 全部 interacting comparison。

## 1. 审阅结论

主候选结论正确：在 owner 原 full-probe、mesoscopic clock 的有效域内，整个 running negative strip 上的**原两个 independently integrated histories 的 numerator 最终为正**。它排除了把该 supplier 的输出当作负端点证据的可能；目标的固定负质量、物理时钟 `N/3` 均在这一输入定理的有效域外。本结论不是目标物理负端点的反例，没有给出该端点符号，也没有产生 Ward root。

本次增加的是原源结论的精确符号推论和定量误差账本。owner 已经证明 full-probe fitted mass 的渐近式；因此这是一条窄推论，不应包装为新的 interacting endpoint theorem。

## 2. 原 numerator 的归一化、朝向与 histories

[original_condition.md][rc] 第 41–55 行定义 `s_i,tau_i,c_i` 为原 normalized Ward readings，

\[
\delta=c_1\tau_2-c_2\tau_1,\qquad
\mathfrak m=(s_2\tau_1-s_1\tau_2)/\delta.
\]

同文件第 76–81 行定义 `hat x_i=Z_N x_i` 和原 unnormalized numerator：

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad\widehat\delta=Z_N^2\delta,
\qquad P=Z_N^2\delta\mathfrak m.
\]

[PhysicalWard.lean][physical] 第 20–35 行的三列是 unnormalized 完整源，且 `d=s+2 tau`。因此其 `P=det(tau,d)` 精确等于

\[
\tau_1(s_2+2\tau_2)-\tau_2(s_1+2\tau_1)
=s_2\tau_1-s_1\tau_2.
\]

没有额外的因子 2 或符号翻转。以上写法中的各列取决于使用哪套归一化；转到 PhysicalWard 时全部加帽。owner [two_probe_ward_calibration.md][two] 第 3 行明确两条 determinant histories 独立积分，第 106 行确认其 common divisor 为 `(4g² C)²`，每项仍是已经积分的 traces 的乘积。不能把它改写成单 history 上逐点 determinant 的期望。

## 3. 可成立的 actual-source 推论

假设使用 [two][two] 第 3–25、87–93 行给出的原 physical comparison：

\[
\beta=4\log N,\quad 0<b<77/100,\quad
R\to\infty,\quad
R^7\log(2+R)\log\log(3+R)=o(\beta^{1/8}),
\]

并固定原 `u=chi^E+chi^B`、空间完整求和、thermal AP、原 partition、原 gamma projections，所有读数在相同 `(N,beta,m,R)` 上。在 `-b/beta <= m <= 0` 上 uniformly：

\[
D_N(m):=\frac{R^9\widehat\delta_N(m)}{Z_N(m)^2(4g^2C)^2}\longrightarrow2,
\qquad
Q_N(m):=R^4(\mathfrak m_u(m)-m)\longrightarrow21/2.
\]

其中 `C=4b_0=9/(8 pi²)>0`，由 [two][two] 第 44 行给出。此处 `C` 是源的 leading amplitude，不能和其它校准常数混用。

时钟条件推出 `R^56/beta -> 0`，进而 `R^4/beta -> 0`。因此 `-b R^4/beta <= R^4 m <= 0`，得到

\[
\boxed{\sup_{m\in[-b/\beta,0]}
\left|\frac{R^{13}P_N(m)}{Z_N(m)^2(4g^2C)^2}-21\right|\to0.}
\]

证明只使用精确因式分解

\[
\frac{R^{13}P_N}{Z_N^2(4g^2C)^2}=D_N\,[Q_N+R^4m].
\]

这是实际原 numerator 的结论；没有抽象谱、toy ensemble 或 Gaussian substitution。

若一个 cutoff 已满足三个**可审查的充分条件**

\[
|D_N-2|\le1/4,\qquad |Q_N-21/2|\le1/4,
\qquad bR^4/\beta\le1/4
\]

（前两项在整条 strip 上一致成立），则

\[
D_N\ge7/4,\qquad Q_N+R^4m\ge41/4-1/4=10,
\]

从而

\[
\boxed{P_N(m)\ge\frac{35}{2}\,
Z_N(m)^2(4g^2C)^2R^{-13}>0.}
\]

同时 `hat delta_N >= (7/4) Z_N²(4g²C)² R^-9`。原 source 的 uniform asymptotic 保证这些条件 eventually 成立，但当前引用没有可计算的 remainder 常数和显式起始 `N_0`；本次不能把上述 `35/2` 称为已经在某个指定有限 cutoff 认证的数值裕量。

采用原物理 convention `g²=4/beta`，有 `4g²C=18/(beta pi²)`，故上式等价于 `P_N >= 5670 Z_N²/(beta² pi⁴ R¹³)`。这是同一条件裕量的展开；没有增加新的物理输入。区间另一端为 `R¹³P_N/[Z_N²(4g²C)²] <= 387/16`。

## 4. 为什么它严格排除这一候选 supplier

1. 在自己的有效域内，原 `u` numerator 正且 determinant 正，所以此 supplier 无法供应 lower-face 所需的非正 numerator。该排除只针对 mesoscopic reading。
2. 对任意固定负质量 `m_-=-epsilon_*<0`，当 `beta>b/epsilon_*` 时，`m_-` 已不满足 `m>=-b/beta`。这阻止把本定理用于固定负 face。
3. 物理时钟 `R=N/3` 使 `R^7 log(2+R) loglog(3+R)/beta^(1/8)` 发散；它不满足比较定理条件。原 RC 固定该时钟，见 [rc][rc] 第 63 行。
4. 把短时钟式子形式外推为 `m≈-21/(2R^4)` 时，该负值相对允许负窗宽度的比为 `21 beta/(2b R^4) -> infinity`。这说明形式预测的零点逃离证据域；没有证明该外推零点存在。
5. `z` 或 `u+lR²z` 的零点、异号和共零来自 [two][two] 第 99–114 行改变 probe 后的读数。它们不是指定 `u` 的反例，且仍在 mesoscopic 条件下。

## 5. 对 full Ward spectrum 的独立 scope 检查

[full_ward_breaking_spectrum.md][spectrum] 第 3–7 行要求 running strip 和 `R^8 beta^(-1/8)->0`。第 37–50 行的谱对象是完整 breaking 对其 reflected adjoint 的二点读数，包括 cubic term 与两条热弧；第 58 行把正 band Gram 下界传播到 `t=N/3`，但明确写出固定 lower mass 上不同 two-history numerator 的符号仍 open。第 81 行再次区分 all-parameter squared residual lower 与原 signed projections。

这些正 Gram 结果是真实 physical rows 的结果，却没有提供 `P` 的朝向。本文不重复上次 perpendicular alignment 推导、不重做 vacuum Pfaffian crossing/cofactor 构造，也不从它们宣称 `P=0`。

## 6. 独立验证范围

已逐项检查：normalized/unnormalized 转换、PhysicalWard determinant 朝向、`R^9 × R^4=R^13`、uniform convergence 乘积、`R^4/beta` 消失、`35/2` 常数，以及两个域外条件。审阅没有重跑已完成 Lean interface；也没有声称新 Lean 编译、计算 Haar integral 或验证指定 finite-cutoff endpoint。

已独立阅读并实际执行主代理脚本 `python -I -B outputs/verify_negative_supplier.py`：exit 0，4340 项 exact rational checks 通过。检查覆盖原 determinant 朝向、`Z²` 缩放、误差盒的全部顶点、`35/2` 与 `387/16`、展开常数 `5670`、以及固定 face `m=-1/2592` 的域外阈值 `log N >= 12474/25`。脚本用 Python 标准库 `Fraction`，未使用浮点或外部依赖。此有限代数验证不能证明 source asymptotics 或 interacting ensemble 的 realizability；连续区间结论来自正文的单调性/多仿射证明。

所有 source pins 均为本次直接读取的不可变 commit。PR #268 head 的 live 检查由主代理负责；本审阅实际使用给定 pin `332f34f82e2713a88061efed9420bbcc72c25cb1`。

[rc]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md#L41-L81
[physical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0fa46f63364b291abf68f50a4f096535064f5f64/n1/research/october_route_20261125/l1_lean_interface/PhysicalWard.lean#L20-L35
[two]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/332f34f82e2713a88061efed9420bbcc72c25cb1/n1/research/openai_november_reproduction_20261201/majorana_elimination/two_probe_ward_calibration.md
[spectrum]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/332f34f82e2713a88061efed9420bbcc72c25cb1/n1/research/openai_november_reproduction_20261201/majorana_elimination/full_ward_breaking_spectrum.md
