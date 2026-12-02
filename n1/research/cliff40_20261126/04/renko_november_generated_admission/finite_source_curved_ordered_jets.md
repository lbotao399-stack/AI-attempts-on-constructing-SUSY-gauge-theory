# C15：曲基上完整有限 canonical 源读取的原半径 ordered jets

最后核对：2026-12-02。任务 `cliff40-04` / Issue #138 / PR #274；路线 Wilson–Majorana，既有负责人 Renko6626。研究由本地原生 OpenAI Codex 会话完成；独立 AI 审稿和实际计算记录见本目录。输入固定为 `c64603920bde112039193f27b9392c11a34f9faa`。本研究包只写本地文件，未改 GitHub、评分、所有权、物理作用量或源半径。

**有条件的结果。** 给定一个已满足原始 admission、完整标量/retained/source 共同预算的 elementary $L=3$ all-good 曲基，可以同时保留全部 retained χ 次数，以及任意有限 fine-site 集 $T$ 上全部 canonical η 分量，在原来的 $h,\rho$ 半径建立完整 determining-support catalogue。本研究证明这一提升，没有独立实例化一份具体曲基的全部 admission receipts。若每个 fine site 有原来的 $4\times3=12$ 个分量，总费用可取

\[
  H_T=81e^{2\lambda}\left[A^2H_\#+
       \left({A^2\over s}\right)^{12|T|}C_{\log}\right],
  \qquad A=\max(1,Ke^w),\quad R\ge A^2.                 \tag{1}
\]

这里 $R,s,C_{\log},H_\#$ 必须是同一实际固定曲基、同一原始分母、共同 source/retained/标量展开已经支付的量；其完整定义在下文。式 (1) 给出所有有限 $T$ 相容的完整 canonical 局部层级，不把单个源方向或二次项冒充完整源。它的量级随 |T| 增长，因此没有得到源区域无限增长时统一的原半径 Banach 界。一般 rough target 的完整支持定理仍缺少实际 rough 标量覆盖及 connected-log 预算。

## 1. 原始对象、源钉与新增内容

以下 recipient 链接均固定在上述输入 SHA；目录前缀记为
`n1/research/cliff40_20261126/04/renko_november_generated_admission/`。

* [frozen_chart_mixed_degree_20261201.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/frozen_chart_mixed_degree_20261201.md)，§§1–4：同一 joint Haar 投影在 log 之前、原始 retained 半径、额外源次数的 $s^{-m}$ 费用和两次 tree 余量。
* [actual_curved_center_full_noise.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_curved_center_full_noise.md)，§4：选定曲模板 $W_*$ 的局部 frame 和相对中心复邻域。本文只使用其几何部分；不把该文 single quadratic probe 的较大 noise 半径转用为已付清的完整源半径。
* [curved_plaquette_frame.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/curved_plaquette_frame.md)，§§3–5：单值 gauge-covariant local frame、完整 primitive/source 支持、每 slot 和新 hit 的费用、ordered Cauchy 规则。
* [actual_frozen_chart_quadratic_tube.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_frozen_chart_quadratic_tube.md)，§§1–4：实际 scalar chart、同 tagged noise ratio、完整 score reads、原始分母与强支持预算。

November donor 精确为 `yang-mills-group/OpenAI-QCD-20261104@53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` 的 [proof/YM/QCD/Runnel/Token.lean](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31)：`Crop` 第31–35行分别要求 common complex bound、真正 `LocalOn` 和逐 label gauge law；`Crop.joined` 第47行起的证明用两集合的 agreement 保证乘积真实依赖于 union，并用中间点 unitary cancellation 证明 gauge law；`Pack`/`Heritage` 第69–78行还分别要求 rows/columns。本文给 recipient 曲域的 tensor 版本，不声称实例化 donor 全 `Kingdom`、`Plan` 或 `Offer`。

物理对象是
\[
 \mathcal Z(V;\eta,\chi)={N(V;\eta,\chi)\over D(V)},\qquad
 \mathcal L=\log\mathcal Z,\qquad D(V)=N(V;0,0).             \tag{2}
\]
分子含原始 Wilson gauge 权、全部原始 site/bond tags、Haar-normalized noise、原始朝向的 Majorana Pfaffian/Berezin 积分和完整物理源。沿用 temporal AP seam、spin charge、ηχ mixed contact 与 ηη contact 的原符号。没有取绝对 Pfaffian、删分母、替换为另一个 posterior 或丢弃 saturation sectors。有效作用量若用负 log，整体符号取负，不改变估计。

在本次 bare 第一步，给定原始 fine fields 后的 canonical 偶二次指数精确为
\[
 E=E_\chi+C_1+C_2,
 \quad E_\chi=-\tfrac12\chi^TC_cD_{\rm held}\chi,
 \quad C_1=\eta^T\sqrt3 M^{-1}Q^T\chi,
 \quad C_2=-\tfrac12\eta^TM^{-1}C_f^{-1}\eta,
\]
其中 M=D_W+Q^TQ,D_{\rm held}=3$I-QM^{-1}Q^T$。canonical family 取 $F=I$，包含每个原 fine site 的全部 12 个 η slots。一般含 gauge-dependent row 的 physical 插入在 §7 单独说明，不能从 $F=I$ 的数值界自动推出。

新增部分是：把已有固定次数的曲基 transport 提升到**全部 retained 次数 + 完整有限 canonical 源区域**，支付原半径恢复、slot frames、完整读支持、anchor 和任意固定 ordered gauge/Grassmann jets。只用过去的 endpoint/标记 hull 界不能得到此结果。

## 2. 完整实际假设：在选定中心购买一次共同预算

选取 actual_curved_center_full_noise §4 的一个非交换齐次曲模板：

\[
 C_1=c+s_0i,\ C_2=c+s_0j,\ C_3=c+s_0k,\ C_4=I,
 \quad c={1-r_0^2\over1+r_0^2},\quad s_0={2r_0\over1+r_0^2},
\]
模板的向量系数 $s_0$ 与下文源 proof radius $s$ 不同。取 $0<r_0\le\min(1/16,\sqrt{t_H/32})$，$W_*=S_*^{-1}CS_*$ 为其固定 frame 中的模板；$a>0$ 是该文两 curvature vectors 的尺度，满足 $a\asymp r_0^2$。不是给每个移动 target 重选独立 scalar chart。

在这个 **同一个 $W_*$** 假定原始 elementary scalar chart 合法、empty output flags、原始 period/nonwrapping/primitive 条件成立；所有标量、retained cold 和 source 花费共同重新报价，保留两个独立 strict component/Mayer tree 余量。原 October `Target.issue` 的 side cutoff 仍是实际前提，本文没有证明 $L=3$ 自动被它批准。实际 mass 也保留原 bare admitted signed window；不把它认作已调谐的 critical trajectory。

使用 mixed-degree 文中的完整 joint-H-before-log 构造。令 Δ=Eχ−Eχ#，$E_\chi^\#$ 是完整 frozen reference，u标记 Δ 次数、v标记额外 η 次数。原始物理公式为
\[
 E_\chi^\#+\log\mathbb E_{W,H}
           \exp(u\Delta+vC_1^H+v^2C_2^H).                 \tag{3}
\]
共同 Haar 变量先在同一个 component 内联合积分，再取 log。只在最后取 $u=v=1$。H 是真实 root-fixed fine gauge disintegration，不是独立投影每一因子。

具体需要的已付预算为以下正绝对 majorant（coefficient sup 在 summation 之前）：
\[
 \sup_o\sum_{X:o\in X} e^{w c_B(X)+\lambda\operatorname{diam}X}
    \sum_{n,m\ge0}R^ns^m
       \|L_{X;n,m}\|_{h,\rho;\sup W}\le C_{\log},          \tag{4}
\]
其中正次数部分不含 $n=m=0$，$R\ge1,0<s\le1,w,λ>0$。X 必须包括全部原始 fine word、source slot、H site、tag、guard、seed、primitive 和 changing-target score reads，不是端点或微分标记集合。支持指数的 spare reserve 购买 λ，不能重用两次 tree 余量。原文 §4 的强度是 **root-sup 在 grade-sum 之后**；本文始终使用这一强度。

式 (4) 来自原 mixed-degree 的同一图和两次树预算：额外源满足 e$sR_1+s²R_2$≤ε_C，retained optional markers 和完整 cold exponent 在所选 $R$ 已报价，shift 预算 8βpδH_S≤ε_shift。可取已有 full-source 小邻域
\[
 \delta\le\min(1,(4\beta p)^{-1},\epsilon_{\rm shift}/(8\beta pH_S)).       \tag{5}
\]
完整 score Y_b 的半径 R_S=J+6+40B，所有原几何条件保持。原分母在该 simultaneous neighborhood 上由同一 scalar gas 的 exp LogGas 恒等式无零。参考项 Eχ# 的完整 open-word catalogue 另有已付同权预算 H#；不能把 deterministic 误解为无空间费用。

进一步预留
\[
 K=6\max\{1,\rho_{\max}/\rho_{\min},h_{\max}/h_{\min}\},
 \quad A=\max(1,Ke^w),\qquad R\ge A^2,                  \tag{6}
\]
radius ratio 只取每个 frame 实际混合的三个 color slots。canonical equal-color radii 可取 $K=6$。这是一次新的明确 retained 预算条件。旧供应式 $R=\min(t_f^{-1},\epsilon_\Delta/(eD_*))$ 在 $D_*>0$ 时要求同时有 $t_f\le A^{-2}$ 和 $eD_*\le\epsilon_\Delta A^{-2}$；$D_*=0$ 时仅需前一个条件。固定 $K,w$ 的 late-stage 可以满足这些不等式，但已有任意一份花完的预算不因此自动可用。要在所选 $R$ 重付 retained cold fee 并检查 (4)。

## 3. 真正局部的移动曲基 catalogue

采用同一 actual two-plaquette frame (F_x(V)) 与 positive fundamental lift，取
\[
 \varepsilon=2^{-16}a\min(1,\delta,t_H).                 \tag{7}
\]
域为模板 compact gauge orbit 的 ordered complex left-link ε 邻域；每条 link 的 generator norm 总和小于 ε。c64 文 §4 的相对中心估计保证所有 W(V) 同时处于 (5) 的 **同一个 $W_*$** 邻域。这一步只使用已经覆盖 full-source 的 δ，不取 c64 的更大 δ_new。

把 (3) 中每个 label 评价于 W(V)，并对每个 rotating external slot 施加实际 F_x(V) 或 algebraic dual；nonembedded canonical η 在所选 gauge extension 下不旋转。各细格 source 的联合物理投影已经完成。源张量和标量的 compact gauge identity 由同 tagged Haar/Berezin change of variables 给出；有限体积整函数的 uniqueness 将其延拓到复域。因此 D(V)=D(W(V))≠0，(2)–(3) 的原始 normalized coefficients 精确相等。

逐 label 真实支持如下。changing-target score link 的两个 endpoint frames 所读 (1,2)、(2,3) 两个正 plaquettes，距 score tail 至多2，已经包含在原完整 Y_b 内。只有 external slots 的 frame stencil 要增加；每个 rotating slot 至多增加一个 radius-B native ball。若该项共有 d 个 external slots，保持全部旧 reads 后的新支持 X⁺ 满足
\[
 c_B(X^+)\le c_B(X)+d,\qquad X^+\subset\operatorname{halo}_1(X),\qquad
 \operatorname{diam}X^+\le\operatorname{diam}X+2.           \tag{8}
\]
每个新的 hit o 至多对应距它1内的 3⁴=81 个旧 roots。对 fixed original endpoint row/column，root 没有换，省去81。没有填洞、全局 gauge selector 或由 endpoint decay 推定的 support。

逐 label 因此真正只读 X⁺；外部改变其他 links 不改变它。frame 与 lift 在本域单值，labels 在重叠坐标片一致。旧 full read catalogue 与逐 slot tensor transformation 给出逐 label gauge covariance；只改变 V，不需要把 fixed background 当另一个可变参数。strict Nonwrapping 仍要求原 anchor 的一格额外 slack。

## 4. 有限源区域解除 proof subradius，完整 retained 次数保留

先完成原物理 ratio 和 joint projection，然后令 π_T 只保留 T 上全部 canonical η。其他 η 置零只定义这一次局部读数，并非改变模型；分母始终是 (2)。χ 完全不截断。每 site 12 个分量给
\[
 M_T=12|T|,\qquad m\le M_T.                              \tag{9}
\]
若 $T\subset T'$，$\pi_T\pi_{T'}=\pi_T$，且 $\pi_T$ 是偶代数同态，与 normalized log 相容。这给出每个固定有限体积中同一个完整物理源 functional 的相容有限区域层级。常数在原 period 条件下不随总体积变化；这里没有宣称不同体积之间的测度相容性或无限体积极限。

在 (3) 的一个项，若 C₁ 和 C₂ 出现次数为 k₁,k₂，则
\[
 m=k_1+2k_2,\quad d_\chi=2n+k_1,\quad
 d=d_\chi+d_\eta=2n+2k_1+2k_2\le2n+2m.                 \tag{10}
\]
transport 的系数 sup 费用为 K^d；(8) 的 cover 费用至多 e^{wd}。由于 A≥1,R≥A²，同一个正 majorant 逐项满足
\[
 A^d\le A^{2n+2m}\le R^ns^m
             \left({A^2\over s}\right)^{M_T}.           \tag{11}
\]
对 (n,m) 已合并的 coefficient norm，也可直接用最大 degree 的 transport operator norm；不需要把有 cancellation 的范数拆成更强 subgrade-sum。

先用 (11)，再用 (8) 和81个旧 roots 的非负 sum，得到 (1)。reference 是二次项，单独乘 A²。整个证明无需 χ 总次数上界，因此保留完整 generated retained interaction；所有 ηη、ηχ 和高阶 mixed contacts 及 saturation monomials 也全部保留。

此处恢复的是原始 ρ 的全部有限区域 polynomial norm，不只是某个固定 m 系数。代价精确显示了限制：没有有限 M_T 或额外 full-source 小量条件时，(4) 无法推导一个 T 无关的原半径界。取单项 s^{-m}η₁…η_m 即饱和这个抽象损失；它是预算推论的反例，不是实际物理 source divergence 的证明。同样，若允许全部 retained 次数但 R<A²，(A²/R)^n 无统一上界，不能免费消除 frame 费用。

## 5. 完整 ordered gauge / Grassmann jets 与 anchor

在 (7) 的 half tube 上，固定 ordered link profiles X₁,…,X_j；这些是事先给定的 Lie generators，不允许含未收费的 field-dependent read。取 $q\ge0$、$t_i>0$；若某个 $t_i=0$，该方向为零，相应 jet 直接为零。相对于实际 hit o∈X⁺，设
\[
 \|X_i(e)\|\le t_i(1+d_\infty(e.1,o))^q.
\]
定义 ordered jet 为
\[
 \mathscr J_{\mathbf X}f(V)=
 \left.\partial_{z_1}\cdots\partial_{z_j}
 f\!\left(e^{z_jX_j}\cdots e^{z_1X_1}V\right)\right|_{\mathbf z=0}.
\]
这一定义固定指数的顺序；不靠不同文献的 vector-field 复合记法判定次序。重复方向、重复 link 也允许。只扰动 label 的全部真实读 links，其他 link 固定，从 LocalOn 可知导数不变。每个参数的 Cauchy 半径可取
\[
 r_i={\varepsilon\over4j\,t_i(1+\operatorname{diam}X^+)^q}.
\]
相加的 generator 长度仍在 outer tube。mixed 每参数一次的 Cauchy 估计给 (4j/ε)^j ∏t_i (1+diamX⁺)^{qj}；这是 ordered Lie jet，不把非交换方向对称化。

任取此前未花费的 0<μ<λ，定义
\[
 P_b(\mu)=\sup_{d\ge0}(1+d)^b e^{-\mu d}
 =\begin{cases}1,&b\le\mu,\\
 (b/\mu)^b e^{-b+\mu},&b>\mu.
 \end{cases}                                            \tag{12}
\]
于是只将 raw-diameter 指数从 λ 降为 λ−μ。对任意 ordered left Grassmann 微分

\[
 \partial_I=\partial_{i_r}\cdots\partial_{i_1},\qquad
 B_I=\prod_{\ell=1}^r \rho_{i_\ell}^{-1},                \tag{13}
\]

此处 ρ_i 对 retained slot 指它原来的 h_i。对 weighted coefficient ℓ¹ 范数，∥∂_I P∥≤B_I∥P∥：每个剩余 monomial 至多来自唯一原 monomial，符号由原 canonical order 决定。若 index 重复，结果为零；不额外加 r!。含非 T 的 η 微分先扩大 T 即可。

**关键支持规则：微分掉一个 source slot 后，仍保留该 slot 原有 frame、word 和 primitive reads，也保留其 source anchor。** 否则即使系数已没有那一 source 字母，仍会遗漏 gauge dependence。gauge 导数作用于被微分后系数的全部 frames；不把 ∂η 当作已经付清 frame 导数。gauge 是偶操作，与这些固定坐标 Grassmann derivatives 逐 label 相容。

为消除 anchor 约定的歧义，以下 $\operatorname{Hit}$ 对 jet 的含义是逐 root 的方向范数：
\[
 \sup_o\sum_{\ell:o\in X_\ell^+}
 e^{w c_B(X_\ell^+)+(\lambda-\mu)\operatorname{diam}X_\ell^+}
 \sup_{\substack{\|X_i(e)\|\le t_i(1+d_\infty(e.1,o))^q\\ V\ {\rm in\ half\ tube}}}
 \|\mathscr J_{\mathbf X}\partial_I\widehat L_\ell(V)\|_{h,\rho}.
\]
其中 $\ell$ 遍历完整 catalogue，包括 reference。方向的允许上界在每个实际 root $o$ 重新定义，且其 supremum 在正 label 求和内。若方向相对于一个全局固定的外部 anchor 定义，则必须另付下面列出的移动费用。

综上，本次新的完整混合估计是
\[
 \boxed{
 \operatorname{Hit}_{w,\lambda-\mu}
   (\mathscr J_{\mathbf X}\partial_I\mathcal L_T)
 \le B_I\left({4j\over\varepsilon}\right)^j
        \left(\prod_i t_i\right)P_{qj}(\mu)\,H_T .}
                                                               \tag{14}
\]

j=0 的 count-dependent 因子定义为1。采用原 divided gauge norm 时再乘 1/j!。式 (14) 为正 absolute label sum，保留真正 determining support；不只是 endpoint/mass-trace 或 gauge-orbit 方向的 cancellation 界。

anchor 费用明确如下：

1. 旧 hit 到新 hit 的移动在 (1) 已付81和 e^{2λ}，source endpoints/roots 保留。
2. 若指定 polynomial-direction anchor a₀ 距 hit 为 D₀，则 1+d(e,a₀)≤(1+D₀)(1+diamX⁺)；(14) 额外乘 (1+D₀)^{qj}。如果 anchor 本来属于完整支持，可直接以该 anchor 的旧 rooted budget 使用 (14)。
3. 把本不在支持内的远处 anchor 接进来，需要明确一条 connector P：每 label 至少按 e^{w c_B(P)+λ diam(P)} 的安全上界收费（P 与 X⁺ 相交）。该操作的 rooted summation 还需要实际 reverse-incidence census，本文不免费提供。nonwrapping margin 也不能通过重命名 anchor 获得。

## 6. 显式量级与 rough 边界

保留确切式 (1)、(5)、(7)、(12)、(14) 比渐近简写更重要。举旧文已给的固定 elementary、bounded canonical radii、fixed K,w,p,J 的 late calendar：source envelopes R₁+R₂=O(B⁴)、fresh source/shift optional reserves ≈B^{-4} 时，可选
\[
 s^{-1}=O((1+B)^8),\quad \delta^{-1}=O(\beta_F(1+B)^8),\quad
 \lambda_0={\sigma\over2(2B+1)^4}.
\]
这里 σ>0 是独立 spare native exponent，须另留 μ<λ₀。若 B polylogarithmic、t_H=β_F^{-1/2+o(1)}、r₀²≈t_H、β≈β_F^{1+o(1)}，则
\[
 \varepsilon=\beta_F^{-3/2+o(1)},\qquad
 \left(A^2/s\right)^{12|T|}
     =\exp[O(|T|\log(1+B))].                             \tag{15}
\]
原 coarse-direction scale t_i≈β_F^{-1/2+o(1)} 下，固定 j,q,|T| 的 gauge derivative 部分付 β_F^{j+o(1)}；P_{qj}(μ) 在 μ≈B^{-4} 时只给 fixed-order polylog 费用。所有 Grassmann h_i^{-1},ρ_i^{-1} 仍在 (13)，不得吸收到未说明的常数。若 T 随物理分辨率增长，(15) 明确可能很大。

一般 rough targets 可用 [actual_orbit_tube_and_history_jets.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_orbit_tube_and_history_jets.md) 的真实归一化 history law 界：site gauge 的 ℓ² 预算与 independent bond 的 ℓ¹ 预算控制 TV 及 mixed jets。但该界没有 distant-mark 距离衰减，不构成 `LocalOn` catalogue。在 rough covered base 不能仅沿用 all-good 的 ordinary compatible gas/log identity。

已有 [native_loop_cost_20261201.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/native_loop_cost_20261201.md) 还给出 actual center-active rough sector 的非零价格，及填洞从周长级 cover 膨胀到面积级 cover 的障碍。本文不把 rough gauge-orbit 稀疏解析性或 loop read 估计转称为完整 rough determining-support 定理。

该既有障碍的显式量级是 $K_{\rm active}\ge h^2c_*/96$，其中 $c_*=2\delta_*^2d_*/(L^3A_L)>0$、$A_L=6+384L^4\,2(L-1)$。其范围严格保留为原文的 $L=3,m=0$、允许的小正 pin、充分大耦合与兼容 periods，比较真实 flat 与 fully frustrated rough targets；不声称是本次新下界。对于边长 $R_{\rm hole}$ 的方环，原生 cover 可以是 $O(R_{\rm hole}/B)$，通用填洞却至少需要 $R_{\rm hole}^2/(2B+1)^2$。这说明不能用固定线性 cover/diameter 余量免费填洞，也不能把整个 rough center-active sector 消成 $o(h^2)$；它不否定本文的有条件曲基类。

## 7. 完整物理源的解释与未解决的供应项

canonical finite-source hierarchy 是同一 (2) 的全部 Grassmann coefficients；任何有限组 fundamental gluino slots、mixed retained/fine slots、重复/碰撞导数的代数关系均保留。connected responses 对 L 求导，raw moments 对 Z=expL 求导；后者不能用前者的单个 connected coefficient 替代。

若还把 retained external 读取限定在有限 coarse sites $S$，则每个非零 monomial 至少命中一个 $S\cup\operatorname{parent}(T)$ 的 root。令 $N=|S\cup\operatorname{parent}(T)|$，由 (1) 的同一个正 majorant 得 $\|L_{S,T}\|\le NH_T$，因而
\[
 \|\mathcal Z_{S,T}\|_{h,\rho;\sup V}\le e^{NH_T}.        \tag{16}
\]
这也是原 radius 的有限 polynomial bound，保留 raw 中所有 disconnected products；通常很保守。其 product catalogue 保留各 connected component 的完整支持 union，不能凭 (16) 另称为一个免费 connected-hull 定理。先把全部待微分的 retained/fine slots 分别纳入 $S/T$，再提取局部 polynomial；固定 slot 的 raw ordered Grassmann derivatives 再付 (13)。对全局有界 profiles $\|X_i(e)\|\le t_i$，同一 outer tube 的 Cauchy 直接给
\[
 \|\mathscr J_{\mathbf X}\partial_I\mathcal Z_{S,T}\|
 \le B_I(4j/\varepsilon)^j\Bigl(\prod_i t_i\Bigr)e^{NH_T}.
                                                               \tag{17}
\]
对于随离 anchor 的距离多项式增长的 directions，不能只凭 (16) 得到总体积统一的 Cauchy 半径；需要各 component 的真实支持、union diameter 或 source-hull 连接费用。式 (14) 已在 connected catalogue 中支付这一项。

一般局部 physical current 可以含 fine gauge 系数 f(U)λ…λ。其 canonical Grassmann 微分恒等式仍精确成立，但 f(U) 不能被移到 fine gauge 积分之外。要给该 dictionary 数值预算，必须把它作为**原分子 integrand 的 marked local insertion**，附带完整 clover/path/smear reads 和实际 1/g 等 envelope，再共同报价。commuting source 的任意固定 jet 也需这些实际 insertion receipts。本文从不删除这些原始 physical sources；(1)–(16) 的数值定理明确针对完整 canonical family，不能冒充未经定价的任意 gauge-dependent dictionary。

尚未解决：任意 rough covered chart 的 complete normalized forward catalogue；incoming nonzero effective W 的下一步 actual scalar/source representation；随 level、source footprint 与 cutoff 共同统一的预算；完整物理 current dictionary 的新共同报价；critical tuning、all-depth closure、continuum/volume 与 SUSY reconstruction。C15 的完整原验收保持 open。

## 8. 实际验证与归属

实际执行 `python -I -B outputs/verify_finite_source_jets.py`，作者运行、主会话及独立数学 reviewer 重跑均 exit 0，共 142,066 项精确有限断言通过。记录见 [finite_source_jets_verification.txt](finite_source_jets_verification.txt)，脚本见 [verify_finite_source_jets.py](verify_finite_source_jets.py)。检查涵盖次数吸收及失败负控、原分母的外代数 exp/log、三种 quartic matching、ordered Grassmann 符号和原半径 contraction、非交换 gauge 顺序，以及完整四维 frame/score stencil、halo、diameter 与81个 reverse roots。

有限 rational mixtures 明确只是代数样例；它们不替代物理 Haar 积分。脚本未检查真实 E6 quote、无限级数分析或体积极限。PATH、标准用户 elan 目录和已知工具目录未发现可用 Lean/lake，本研究没有新的 Lean 编译声明；上游旧 Lean 记录不记作本次 replay。

[source_scope_review.md](source_scope_review.md) 与 [jet_math_review.md](jet_math_review.md) 是两名独立内部 AI reviewer 的审稿，分别核查固定源/完整分母与证明/anchor/微分范围。它们的实际验收对象是本文明确有条件的曲基 finite-read 定理，不是外部人类 refereeing 或完整 C15 验收。论文作者、精确脚本作者、两名 reviewer 为分开的 Codex 执行上下文；主会话检查并纳入其结果。

