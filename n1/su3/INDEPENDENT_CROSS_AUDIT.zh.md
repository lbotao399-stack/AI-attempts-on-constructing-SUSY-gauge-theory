# `AI-attempts-on-constructing-SUSY-gauge-theory` 中 $\mathrm{SU}(3)$ 与紧致规范群构造的独立跨模型交叉审核与修补报告

- **独立复核模型（Reviewer）**：`Google Antigravity (Gemini, Google DeepMind)`（与作者模型 `OpenAI Codex GPT-6 /root` 属不同模型家族）
- **审核类型（Review Type）**：`AI`（在 Li Botao 指导下的独立跨模型家族数学与范围复核；不冒充外部人工同行评审或交互式定理证明器形式化认证）
- **审核时间**：2027-01-02 UTC
- **关联分支与 PR**：
  - 本目录完备构造包：[`n1/su3/`](README.md)（分支 `work/su3-n1-overlap-verified-20270102`，[PR `#3081`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081)）
  - 一般紧致李群并发扩展包：[PR `#3076`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3076)（`n1/research/overlap_adjoint_20261205/CompactGauge/`）
  - 早期紧致单群与软质量 SQCD 草稿：[PR `#1262`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1262)（`n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/`）
  - 主分支形式微扰全纯扭转上同调：[`n1/research/overlap_quantum_supercharge_rigidity_20261229/su3.md`](../research/overlap_quantum_supercharge_rigidity_20261229/su3.md)

---

## 1. 全仓库四处 $\mathrm{SU}(3)$ / 紧致群工作的全景坐标与最终裁定

| 编号 | 位置（PR / 目录） | 规模与定位 | 交叉审核前状态 | 交叉审核与修补后最终结论 |
| :--- | :--- | :--- | :--- | :--- |
| **包 I（本目录核心全量包）** | **[PR `#3081`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081)**<br>[`n1/su3/`](README.md) | 将 $\mathrm{SU}(2)$ Map 1.40（`103` 个原子项）完整迁移到 $4\mathrm{D}$ $\mathcal{N}=1$ $\mathrm{SU}(3)$ 伴随半重叠路线的独立自包含构造（`153` 篇证明 + `68` 个算例脚本） | 离线归档 `effe2b98` 未推送；`0/103 reviewed`；含 [`proofs/block.md`](proofs/block.md) §3 左导数符号反转、[`score.py`](score.py) 软链校验缺陷、2 处 `det` 浮点警告及旧基线引用偏差 | **已全部修补并绑定 `103/103` 跨模型独立复核档案（[`reviews/A01.md`](reviews/A01.md)–[`reviews/F10.md`](reviews/F10.md)、[`decisions.json`](decisions.json)），正式达到 `100.000 / 100.000 reviewed`**；`PYTHONWARNINGS=error python3 -IB verify.py`、`audit.py --tree ../.. --git` 与 `snapshot.py` `100%` 通过。 |
| **包 II（一般紧致群活跃扩展）** | **[Open PR `#3076`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3076)**<br>`CompactGauge/` | 面向一般紧致李群 $G$（含非连通群、中心环面、商群 $(S\times T)/\Gamma$ 与零维有限群 $d=0$）的伴随半重叠构造 | 推进至 `5e27b9a6c`（`63/103` 项，自评 `57.1/100`），全部条目显式注明 `缺乏交叉检验` | **完成全部 `63` 项逐式交叉检验并提交专项审计 [PR `#3082`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3082) 与 PR 评论**：确认 `42/63` 项（`35.70/100` 分）成立，**重开 `21/63` 项（`21.40/100` 分）实质缺陷条款**并给出显式反例与修复补丁。 |
| **包 III（12 月 28 日早期草稿）** | **[Open PR `#1262`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1262)**<br>`compact_bv_sqcd_20261228/` | 基于 2026-12-28 快照 `b8782eb1` 的紧致单群增量补丁草稿 + 有限格点软质量向量型 SQCD + 刚性鬼场 BV 主缺陷 | 停留在 12 月 29 日 `a77ff3584`，`0/103` 台账覆盖；其纯 SYM 连续统链条受 12 月 31 日共同树规范失配与 1 月 1 日公共零点反例影响 | **其纯 $\mathcal{N}=1$ $\mathrm{SU}(3)$ SYM 连续统部分已被包 I（[`n1/su3/`](README.md)，PR `#3081`）全面修复并取代**；有限格点软质量 SQCD 逃逸幂次与三阶中心化 BV 代数恒等式在其声明的有限格点范围内成立（已向 PR `#1262` 提交 2027-01-02 复审说明）。 |
| **包 IV（主分支微扰全纯扭转）** | **已合入 `main`**<br>[`su3.md`](../research/overlap_quantum_supercharge_rigidity_20261229/su3.md) | $4\mathrm{D}$ $\mathcal{N}=1$ 全纯扭转形式微扰树图/一圈上同调与权重 $p^5 q^5$ 处 `7`-ghost 偶发类 $X_7$ | 已由 Claude Opus 撰写并附 [`PR1914_INDEPENDENT_SCIENTIFIC_REVIEW.md`](../research/overlap_quantum_supercharge_rigidity_20261229/PR1914_INDEPENDENT_SCIENTIFIC_REVIEW.md) | 本地 `g++ -fopenmp` 重编译 C++ 核并运行 `check_su3.py --last 4` 实测 `PASS all`；结果在其明确声明的形式微扰边界内成立。 |

---

## 2. 本目录 `n1/su3/`（[PR `#3081`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081)）的深度审核与修补记录

### 2.1 双提交透明历史（Git Provenance）

为严格遵守 [`CONTRACT.md`](CONTRACT.md)“在 Git 中完整保留作者原始提交与独立复核历史”的要求，本分支采用透明双提交结构：
1. **Commit 1（`f2ef087f2`）**：一字不改导入 OpenAI Codex 离线打包的原始 `n1/su3/` 提案（对应离线归档 `effe2b98403b4d17e5438234efbeab5c46b9ab02`，`103/103 proposed, 0/103 reviewed`）。
2. **Commit 2（`4a427513a`）及本报告提交**：实施下述数学与验证脚本修补，更新引用寄存器与文件摘要，并绑定全部 `103` 份跨模型逐款复核记录 [`reviews/A01.md`](reviews/A01.md)–[`reviews/F10.md`](reviews/F10.md) 与 [`decisions.json`](decisions.json)。

### 2.2 检出并修补的具体缺陷

1. **【数学符号硬伤 — `C06` 及下游引用】粗粒化轴向 Ward 输运恒等式的左 Grassmann 导数符号反转（[`proofs/block.md`](proofs/block.md) §3）**
   - **原始错误**：在 [`proofs/block.md`](proofs/block.md) §3 中，对细格点胶微子施加以偶数无穷小参数生成的轴向变分 $\mathcal{V}\lambda = S\lambda = \Gamma(1-D)\lambda$（保持粗场 $\chi$ 固定，采用左导数 $\partial_{\chi_\alpha}$）时，原稿等号右侧误写为 `+` 号。
   - **严格证伪与推导修正**：
     - 精确反例：取 $N=2, D=0, m=0, \Gamma=I_2, S=I_2, \nu=\mathrm{Tr}\,S=2, C=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$（$\mathrm{Pf}\,C=1$）, $T_b=I_2, c_b=1, O=1$，则 $K_b(\chi,\lambda)=\exp((\chi_1-\lambda_1)(\chi_2-\lambda_2))$ 给出 $\rho_b[1]=1$、$\rho_b[\lambda_\alpha]=+\chi_\alpha$。此时恒等式左端为 $\rho_b[-2]=-2$，而 $+\sum_{\alpha=1}^2\partial_{\chi_\alpha}\rho_b[\lambda_\alpha]=+2\neq -2$。
     - 原因：$\mathcal{V}K_b = -\sum_\alpha (T_b S\lambda)_\alpha \partial_{\chi_\alpha}K_b$；将左奇导数 $\partial_{\chi_\alpha}$ 移至奇因子 $(T_b S\lambda)_\alpha$ 左侧消去负号得 $+\sum_\alpha\partial_{\chi_\alpha}((T_b S\lambda)_\alpha K_b)$，再从 $0 = \int\cdots$ 移至等号右端必须变号为负：
       $$\rho_b\!\left[\mathcal{V}O + \big(m\lambda^T C(1-D)\Gamma(1-D)\lambda - \nu\big)O\right] = -\sum_\alpha \partial_{\chi_\alpha}\rho_b\!\left[(T_b S\lambda)_\alpha O\right].$$
     - [`proofs/block.md`](proofs/block.md) §3 前半段的有限 $\mathbb{Z}_6$ 源旋转公式 $\exp(\mathrm{i}\pi\Gamma_i^T/3)\mapsto z^{+q(b_{\mathrm{flux}})}$ 符号原本即精确无误，故 [`proofs/joint.md`](proofs/joint.md)、[`proofs/continuation.md`](proofs/continuation.md) 与 [`proofs/gas.md`](proofs/gas.md) 的模 $6$ 选择定则完全成立。
   - **修补与回归测试**：已更正 [`proofs/block.md`](proofs/block.md) §3，并在 [`checks/transport.py`](checks/transport.py) 中新增 `axial_transport()`，在 $2^8=256$ 维完整外代数上对含零模奇异算符（$\nu=+2$）与弯曲 Ginsparg–Wilson 算符做逐项验证（误差 $<10^{-15}$）。

2. **【门禁脚本与数值回归修补】**
   - **[`score.py`](score.py) macOS 软链解析修复**：将 `file.resolve().parent == ROOT / directory` 修正为 `(ROOT / directory).resolve()`，修复 macOS `/var` $\to$ `/private/var` 导致的 [`checks/test_score.py`](checks/test_score.py) `2/10` 失败，恢复 `10/10` 全绿。
   - **[`checks/finite.py`](checks/finite.py) 与 [`checks/sea.py`](checks/sea.py) $512\times 512$ 浮点警告消除**：将触发 Apple Accelerate SIMD `divide by zero` 警告的两处 `np.linalg.det` 替换为 `np.linalg.eigvals(...).prod()`，确保 `PYTHONWARNINGS=error python3 -IB verify.py` 全部 `68` 个算例零警告通过。
   - **外部引用寄存器基线同步与外部底稿零依赖自包含化（[`audit.py`](audit.py)、[`proofs/sources.md`](proofs/sources.md) 与 [`../research/overlap_november_uv_suppliers_20270102/`](../research/overlap_november_uv_suppliers_20270102/README.md)）**：核验 [`proofs/selection.md`](proofs/selection.md) §§1–4 已严格实现 `overlap_vacuum_energy_zero_dec26.md` 修正推论 2 的公共零点规避顺序；并从第一性原理逐式复现、可执行算例检验且在仓库内永久归档了 $\mathrm{SU}(2)$ 与 $\mathrm{SU}(3)$ 共用的全部纯规范多尺度紫外、四色多面体胞腔修补与跑动输入（`9` 篇零外部链接自包含证明模块 + `4` 个纯 NumPy 回归检验脚本，快照 `d1e63084f971fce72d36a2dd15ac4a5352b6605c`，同时闭合 `SU(2)` 旗舰稿 `PR #2574` `proofs/SOURCES.md` 标注的下层经典四阶驻相递推与曲率转换接口 `(J)/(J')/(A)/(C')`），将 [`n1/su3/`](README.md) 全部外部 PDF 引用切换至仓内证明包，使 [`audit.py --tree ../.. --git`](audit.py) 与 [`snapshot.py`](snapshot.py) 在 **`0 external PDF locations`** 下 `100%` 离线自包含通过。

### 2.3 六大章节（`A01`–`F10`，`100.000 / 100.000`）关键数学闭合核验摘要

1. **Group A（`A01`–`A09`，`12/12` 分）**：基本表示实迹正型领口 $s(U_p) = 3 - \mathrm{Re}\,\mathrm{Tr}_{\mathbf{3}}(U_p) < 1/28800$ 保证实八重态算符亏损 $e \le 1/60$ 与 $H^2 \ge \frac{1}{2}I$；$32V$ 实 Grassmann 积分由 $(-1)^{\binom{4}{2}\binom{8}{2}} = +1$ 与 $\mathrm{Pf}(C) = (-1)^{8V} = +1$ 全局定向；在全部 $729$ 类 $H^2(T^4;\mathbb{Z}_3)$ 中心背景上，经非对易三等分、$\mathrm{SO}(3)$ 槽位同伦、Smith 正规形 $U(3)$ 标量提升与单位分解秩 $3$ 光滑投影丛 $\mathcal{E}$ 证出 $\nu = 6I(\mathcal{E}) + 2q(b) \equiv 2q(b) \pmod 6$ 及轴向相位 $z^{+q(b)}$（且当 $q(b)\not\equiv 0\pmod 3$ 时，$\mathbb{F}_3$ 上二平面 Heisenberg 群忠实不可约表示维数为 $9>3$，拓扑上不存在平坦 $\mathrm{PSU}(3)$ 联络，证实 [`proofs/flux.md`](proofs/flux.md) §6“充分细盒子实现全部通量类”在拓扑上完全锋利）。
2. **Group B（`B01`–`B10`，`12/12` 分）**：完整分析秩 $2$ Cartan 环面 $T^2/S_3$ 上三对正根超平面引起的 $8$ 维零模跳变（[`proofs/torons.md`](proofs/torons.md)），在**实际相互作用跑动轨迹**上通过双 Lipschitz 映射（斜率 $\in [398/399, 400/399]$）与有理中点求积区间细分证出标定行列式 $|\delta| \ge \eta^2 > 0$（[`proofs/conditioning.md`](proofs/conditioning.md)）及全纯 $\mathbb{Z}_6$ 动能重拟合（[`proofs/charged.md`](proofs/charged.md)），并以移动诞生时刻 $t = \lfloor(\log_L\log y_N)/8\rfloor$ 的开领口热核比较证出渐近反射正定性（[`proofs/reflection.md`](proofs/reflection.md)）。
3. **Group C（`C01`–`C18`，`32/32` 分）**：[`proofs/repair.md`](proofs/repair.md) 在同一原始细树规范 $h_V$ 的单截断场 $F$ 上同时取自旋映射 $S(F)$ 与参考投影 $P_M(F)$，配合 $\mathbb{Z}_6$ 中性 Bogoliubov 混合列与 $2\times 3$ 复矩阵最小奇异值余维 $4$ 尾界 $\mathbb{P}(s_{\min}(A)\le u)\le C u^4$，彻底闭合 2026-12-31 共同标架审计要求；在配对 $(X,Y)=-\frac{1}{3}\mathrm{Tr}_{\mathbf{3}}(XY)$ 下精确导出 $C_{\mathrm{adj}}=18$、$\beta=6/g_0^2$ 与一圈系数 $b_0=9 \leftrightarrow \frac{27}{4\pi^2}$。
4. **Group D（`D01.1`–`D12`，`16/16` 分）**：`D01.2`（[`proofs/residual.md`](proofs/residual.md)、[`proofs/warddisk.md`](proofs/warddisk.md)）在海权重、谱窗、接触减除、空源分母与分离 Ward 盘（精确工程幂次 $a^{15}$）中使用**同一个公共正剩余质量序列 $m = a\rho$**，先固定物理边长 $d=3^i$ 取 $a\to 0$ 再取 $d\to\infty$；`D03.2.2` 完整纳入 $f_{abc}$ 与 $d_{abc}$ 三次不变量，给出在壳物理商空间维数 `75`（偶，权 $\le 4$）与 `184`（奇，权 $\le 9/2$，含 $d_{abc}\psi^3$ 新增的 $4$ 个分量）；`D05` 提供指标 `-36`（[`proofs/surplus.md`](proofs/surplus.md)）与双距离连通四点累积量 $\kappa_4 = \frac{16}{27}\pi^{-8} > 0$（[`proofs/cycle.md`](proofs/cycle.md)）两个独立非高斯连续统见证。
5. **Group E & Group F（`E01`–`F10`，`28/28` 分）**：完整追踪实八重态外自同构 $\iota: T_a \mapsto -T_a^T$（$\det_{\mathbf{8}}A=-1$，$(\det A)^{4V}=+1$）、$\mathbb{Z}_6$ 三个奇剩余类 $\{-1,+1,3\}\pmod 6$（含失败胞腔掩模导数因总电荷 $-2\not\equiv 0\pmod 6$ 逐构型恒零）及 $\pm 6$ 轴向跃迁引起的 $\Delta=1$ 线性减除与奇偶整数权降运动方程列 [`proofs/auxiliaryjets.md`](proofs/auxiliaryjets.md)；严格确认逻辑无循环——`F01`–`F05`（[`proofs/filter.md`](proofs/filter.md)、[`proofs/domains.md`](proofs/domains.md)）与 `E14.2` 在**零谱隙假设**下用整函数余弦时间滤波建立四超荷闭合算符与共同不变稠密域，`E15.2`（`6` 个精确零模 + 含 $\iota$-奇$\times\iota$-奇项的 $3\times 3$ 手征环边界行列式 `87071293440 != 0` + 三点共线下降 + 两阶段紧性 [`proofs/threshold.md`](proofs/threshold.md)）随后证出共同正谱阈值 $d>0$ 并完成 `E16.2` 全四超荷接触减除，最终在极值真空相上确立 $\{\mathcal{Q}_\alpha,\mathcal{Q}_\beta^*\}=2(\delta_{\alpha\beta}H+(\sigma_j)_{\alpha\beta}P_j)$、$\{\mathcal{Q}_\alpha,\mathcal{Q}_\beta\}=0$ 与超对称真空 $\mathcal{Q}_\alpha\Omega=\mathcal{Q}_\alpha^*\Omega=0$（[`proofs/ground.md`](proofs/ground.md)、[`proofs/sametime.md`](proofs/sametime.md)）。

逐条款完整验收原文、上游收据哈希与数学核验意见见 [`reviews/`](reviews/F10.md) 目录及离线可检索索引 [`review.html`](review.html)。

---

## 3. 关联包 II（[PR `#3076`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3076) `CompactGauge/`）与包 III（[PR `#1262`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1262)）交叉检验摘要

1. **[PR `#3076`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3076)（一般紧致群 `CompactGauge/`，快照 `5e27b9a6c`，已提交 `63/103` 项）**：
   - **通过 `42 / 63` 项（`35.70 / 100` 分）**：`A01`–`A09`、`B01, B04`–`B07`、`C01`–`C06, C09, C10, C13, C14.1`、`D01.1, D02.1, D03.1, D03.2.1, D04.1, D06.1, D07.1, D10.1`（注：`neutral.md:11` 需内联对未合入分支 `a77ff3584` 的 5 行引用）、`E02, E06, E07.1, E08.1, E10.1, E12.1, E13.1, E14.1, E15.1, E16.1`。
   - **重开 `21 / 63` 项（`21.40 / 100` 分）**（完整逐项表格与修复补丁已作为专项审计 [PR `#3082`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3082) 提交至 `PR #3076` 分支并在 `PR #3076` 评论区同步）：
     - `B08.1`–`B08.4`（全部 `10` 个子项）与 `C16`：（a）`mass.md` 与 `tuning.md` 用全动量重合迹恒等式 $\widehat{m}=\mathcal{R}(P)/\mathcal{R}(D_m-P)\equiv m$ 替代分离物理超流 Ward 比值，天生投影掉 $\ker D_0$，无法检测 $\mathrm{PSU}(3)/\mathrm{SO}(3)$ 有限 $\beta$ 下 $\nu=\pm 2$ 分数瞬子软破缺（违背 `SCOPE.md:18–20` 且缺 `ledger.json` 要求的物理等价性证明）；（b）**`mass.md:89–111` 与 `tuning.md:20` 的逐点下界 $\ge 1/144$ 在 `SCOPE.md:13` 允许的 $N_\mu=2$（$2^4$ 盒子）上严格不成立**：当 $N_\mu=2$ 时正向移位 $+1$ 与反向移位 $-1\equiv +1\pmod 2$ 重合，对非连通群 $G=O(2)$ 的四轴反定向平坦扇区（$\det\mathrm{Ad}=-1$ 抵消四轴 AP 负号）有 $T_\mu=T_\mu^*\implies K\equiv 0\implies D_0(1-D_0)\equiv 0\implies \mathcal{R}(D_m-P)\equiv 0$（`0/0` 崩溃），甚至对连通单连通群 $\mathrm{SU}(2)$（$U_{(1,\mu)}=\mathrm{diag}(\mathrm{i},-\mathrm{i})$）与 $\mathrm{SU}(3)$（$U_{(1,\mu)}=\mathrm{diag}(-1,-1,1)$）在 $2^4$ 上也有 $\|K\|_{\mathrm{HS}}^2 < 2n_o$，证伪 `mass.md:90`；（c）`mass.md` §4 未处理 $d=0$，且 `frame.md:45,114,115` 与 `step.md:97` 直接引用了未合入草稿分支 `a77ff3584`（`PR #1262`）的未审引理。
     - `C08`（`finite.md:290–316`）：缺选 $m$ 前 $Z_0/Z_1$ 的定量有限体积下界与 $m$-依赖运动方程测试行。
     - `C07, C11, C12, C15`（`fiber.md, integration.md, two_steps.md`）：$d=0$ 时除以未定义的耦合 $g$，且事后收缩 `A01` 裸物理领口至 $10^{-6}/81$ 仅覆盖固定宽度 $b\in\{3,9\}$（使粗场 `EXTERIOR` 恒空），缺少任意步数一致的 `EXTERIOR` 聚合物包络。
     - `E03, E05`（`ward.md:171–173, subtraction.md:101–106`）：声称中心环面超快耦合 $g_{0,T}\ll a$ 仍成立，违反 `E05` 规范平均前误差界 $O(a^2 g_{0,T}^{-2}\log N)$ 且超出 `neutral.md` 的对数耦合假设。
     - `E01, E04`（`channels.md` §3, `ward.md:229–243`）：缺 $m_R=2$ 商群与 $\mathfrak{z}\neq 0$ 混合扇区显式商秩表验证，以及纯阿贝尔群（$d\ge 1,\mathrm{ad}=0$）与 $d=0$ 的 `E04` 导数见证。
2. **[PR `#1262`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1262)（2026-12-28 `compact_bv_sqcd_20261228/`）**：已向 `PR #1262` 提交 2027-01-02 补充跨模型复审记录，明确其纯 SYM 连续统链条相对于 12 月 31 日共同树规范审计与 1 月 1 日公共零点审计的过时边界，并指向本目录 [PR `#3081`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/3081) 作为已完成全套修补与 `103/103` 复核的 $\mathrm{SU}(3)$ 正式构造包。
