# 实际强 scalar reference：选择定理与全六面否证

最后核对：2026-12-02（Asia/Shanghai）。

Issue #138 / cliff40-04，Wilson–Majorana C15，PR #274。输入 head 为
27703e60f87b0c81f45105b621154eae2a89afbb；只读核对时 PR head 与之相同，
当前 main 为 2bc49aaff6fcbe8e9540c05a3938772989327073。
人类操作方按 live Issue 记录为 Renko6626；研究、整合及三个分别承担投影推导、
实际否证和独立范围审查的子任务均由 OpenAI Codex 完成。审查是内部 AI 审查。

## 本次新增结论

得到一个实际否证结果：原来的强 scalar reference 若只含 elementary plaquette prices，
即使每个面都有独立实耦合，也未必能留下有界 score residual。

固定原裸 odd-\(L\) stage、\(J\)、\(m=W=0\)，取合法偶数粗周期至少八。
保留原 positive fluctuation Pfaffian body、全部 tags、AP temporal seam 和全部原始
bond coupling \(t=\beta p\)。定义附录 A 中的显式 stage-only 常数 \(K_P\)，若

\[
0<p\le \frac1{56K_P},
\]

则在已有 sharp-energy 论证选出的晚期合法强度上，对固定键 \(b\)、任意单位颜色方向、
以及任意六个实系数 \(\kappa_j\)，

\[
\boxed{\quad
\mathbb E_q\left(S_b+\sum_{j=1}^6\kappa_jy_{F_j}\right)^2
\ge \frac{\beta p}{144(10+24pK_P)}.
\quad}
\]

这里 \(S_b=X_b\log q\)，\(y_{F_j}=X_b\operatorname{price}(F_j)\)，六个 \(F_j\)
是 \(b\) 的全部入射 elementary plaquettes。期望始终使用原实际 \(q\)。
耦合可任意依赖强度和体积、可取负、可发散，但不得依赖变化中的目标 \(V\)。
因此单一 Wilson 参考和任意 elementary-plaquette 多耦合参考

\[
q_{\rm ref}\propto
\exp\!\left[-\sum_F\kappa_F\operatorname{price}(F)\right]
\]

在这个明确参数区间内都有 \(\Omega(\beta)\) 的残差平方。
关键是一个 \(3\times2\)、十边矩形提供了六个 elementary forces 都吸收不了的
Ward 分量；证明实际计算了全部六面的 Gram 矩阵及其与矩形的 mixed moments。

该结论的常数和足够晚的阈值对所声明的合法体积一致，但 good strengths 需要在
每个对数区间内、固定该区间的 period 后选择。它没有覆盖任意预先指定的离散
calendar。源 KernelChoices 只要求 \(p>0\)；更晚 November admission 是否允许此小
\(p\) 范围另需核对。没有排除含 rectangle、更大 loops、其他局域相互作用的参考。

另一方面，任意实际正有限体积 \(q\) 都有精确选择公式。记
\(Y=(y_{F_1},\ldots,y_{F_6})\)，
\(C=\mathbb E_q YY^T>0\)，\(c_j=\mathbb E_q\Re Q_{F_j}\)，
\(F_b=\mathbb E_qS_b^2\)。则

\[
\|S_b+k^TY\|^2
=N_b+(k-C^{-1}c)^TC(k-C^{-1}c),\qquad
N_b=F_b-c^TC^{-1}c\ge0.
\]

附录 B 给出单耦合、多 marked、全局多耦合的必要且充分分解与可检查的充分证书。
附录 A 的实际否证正好证明，在上述小 \(p\) 区间，\(N_b\) 本身按 \(\beta\) 增长；
重新标定六面耦合无法修复它。

## 补充的局部信息分解

令 \(\Lambda\) 为包含 \(b\) 和六面全部边的 coarse target link 集，
\(q_\Lambda\) 为对其余目标积分得到、相对 \(\Lambda\) 的 product Haar 的边缘密度。
有限光滑正积分允许交换 \(X_b\) 与外部积分，故

\[
S_{b,\Lambda}=X_b\log q_\Lambda
=\mathbb E_q[S_b\mid V_\Lambda].
\]

由于六面张成空间包含在 \(L^2(V_\Lambda)\) 内，条件投影的 Pythagoras 恒等式给出

\[
N_b
=\mathbb E_q\operatorname{Var}(S_b\mid V_\Lambda)
+\left(\mathbb E_q S_{b,\Lambda}^2-c^TC^{-1}c\right).
\]

两项非负。第一项对任何只读取 \(V_\Lambda\) 的 reference score 都不可消；
第二项是局部 score 超出六面线性形式的部分。
本次小 \(p\) 定理证明二者之和的下界，没有单独判定哪一项发散。
coarse target read 与原 fine/tag/source footprint 不应混同。

## 测度与全源保留

严格使用

\[
q(V)=\int \prod_e c_t(V_eP_e(U,k)^{-1})\,d\pi_{0,\beta},\qquad
d\nu_V=\frac{\prod_e c_t(V_eP_e^{-1})\,d\pi_{0,\beta}}{q(V)}.
\]

原 \(d\pi_{0,\beta}\) 保留 fine Wilson factor、正中间 Pfaffian body 和完整 likelihood。
后验与所有期望都使用原 denominator。最终 signed Berezin normalization 没有改成
正测度或绝对 Pfaffian。

对完整物理源多项式 \(R\)，引入参考只作恒等改写

\[
Z_0q(V)\,\mathbb E_{\nu_V}R
=Z_0q_{\rm ref}(V)\,[q(V)/q_{\rm ref}(V)]\,\mathbb E_{\nu_V}R.
\]

所有源、contacts、饱和项和原物理半径保留。参考不重新定义 numerator 或 denominator。

## 不可变源码与实际读取范围

| 来源 | pin 与使用内容 |
|---|---|
| 当前输入 | [incident-score proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/27703e60f87b0c81f45105b621154eae2a89afbb/n1/research/cliff40_20261126/04/renko_november_generated_admission/all_active_incident_score_20261201.md)，Original sources / Concentration / Sharp order；另读同 head 的 all_active_haar_star note。其已有 raw-score lower 与 quadratic path reference 不算本次新结果。 |
| 原 noise 和 tags | October commit 3456e5e75cf8d4cd558955a5c7638fba2d68f464：[Block.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L44)，prediction/likelihood/noise 44–72，chosen 123–136，noise_mass 146–155；[Covariant.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Covariant.lean#L56)，covary 56–67；[Patch.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L37)，KernelChoices 37–45。 |
| 完整 Majorana 归一化 | W5 commit a901387556ac578738baa8c5e0c5360bcc865656：[odd_ratio_and_complex_tube.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md)，(2)–(7)、(10)–(13)；同目录 body_gauge/normalized_conditional_gauge_derivatives.md，(1)–(10)。 |
| predictor 比较 | #208 commit 3cae3ae77c5606b1be91e309bfd443b83778d612：[coarse_lift_reference.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/coarse_lift_reference.md#L21)，§2、21–35；[actual_local_rms_bridge.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L88)，§4.1、§4.3，裸 Pf body、coarse translation 与 all-tag 比较。 |
| November 输入边界 | QCD commit 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7：[Grove.lean](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Rudder/Grove.lean)，Bloom 13–23，price/span/paid 44–46，Fractal 54–59；[Shrine.lean](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Garden/Shrine.lean)，Offer 13–17，Engine 46–57，kind 74–85。已实际读取，未将 scalar RMS 冒充 paid family 或套用 donor theorem。 |
| 冻结验收 | commit b1ad828db63243a62941cc7416fe970710ffc654：[catalog C15](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/catalog.md#c15)，2748 行起；同 pin obstruction register G33/G35。 |

已读取当前 main 的 AGENTS、November priority、COORDINATION、CONTRIBUTING、研究索引、
相关 briefing，以及 live Issue #138 和评论；保留现有 ownership 与 #273/#274 分工。
附录引用的 old scientific input 0a5c150... 是继承 note 自己的 provenance，不冒充本次 head。

附录 A 的模板常数可进一步用一个保守整数上界实例化。令 \(R_*=(J+4)L\)，
\[
C_{\rm wire}=32R_*(8R_*+1)^2(\max(2,\operatorname{alignCost}(\mathrm{Patch}))+1).
\]
把 elementary loop 的全部 predictor 比较矩形和 fine filling 放入固定 lifted box，
可取
\[
M_P=6(2R_*+3L+3)^4,\qquad
K_P=(4C_{\rm wire}+L^2)^2M_PL^4
\left[24+\frac{2(48+6\log(10/\gamma)+4\log24)}{\log2}\right],
\quad \gamma=\frac2{L^3(L^2-1)}.
\]
每条原 comparator 矩形位于相应正向 bond origin 的半径 \(R_*\) 邻域；
一个 elementary square 的 origins 跨度至多 \(L\)，六个入射面的 union 至多增加到 \(2L\)。
所以所用盒边长至多 \(2R_*+2L+1\)，上式还留有余量。相交 comparator 矩形先取 union；
模板重数专指 lifted box 坐标投影到 torus 的重数，periodic projection 有重合时仍是上界。
这是充分但极保守的常数，未作数值优化。

## 实际验证与尚未完成的范围

同目录运行 Python 的 -I -B 模式执行 verify_scalar_reference.py。本次实际通过：

- 全六面几何和精确 quaternion 导数：504 项。
- 有理数投影与分解：128 项。
- 精确 Haar/Ward fixtures：128 项。
- flat-noise 代数：8 项。
- 六面否证矩阵与常数：561 项。

全部使用 Python 标准库与有理数；几何覆盖 periods 8、10 的全六面、19 边 union 和十边矩形。
程序另核对 leading matrix \(3I+\mathbf1\mathbf1^T\)、projection coefficient
\(\mathbf1/9\)、理想七测试 variance \(28/(3t)\) 及理想下界 \(t/84\)。
该理想值仅是 noise-only finite control，实际定理使用上面的保守下界。
初次检查发现两测试 fixture 的预期常数误写，已修正为 \(t/94\) 后重跑通过。

没有对实际 fine/tag/Pf law 作 Monte Carlo 或全体积数值积分；finite fixtures 没有充当
物理测量。未发现可用的 lean/lake 工具链，未执行 Lean 或完整项目 build，不声明 Lean PASS。
独立 AI review 已检查完整数学论证与范围，并独立运行所列程序。

下一项实质工作是把 rectangle 及其对称族等加入同一个全局参考 action，再用附录 B 的
Gram/score 投影测定剩余分量，同时支付原 determining-support/complex/mixed-source costs。
本次没有证明某个扩大的有限局域参考族足够，也没有完成任意 \(p\)、一般 interacting input、
changing stage/calendar 或 November paid family 的 admission。
Issue #138 与原 C15 验收保持开放；没有评分、regulator、源归一化或 ownership 变更。

后附完整推导沿用源材料的英文术语。附录 A 是实际 quantitative no-go，
附录 B 是任意正有限体积 law 的选择/一致性分解和明确标注的反例。

---

## 附录 A：实际小 penalty 下的完整否证证明

This is a written analytic result for the original positive bare one-step law. It is not a C15 closure. It uses the same original Pfaffian body, complete tag likelihood, normalized bond noise, and target marginal as `all_active_incident_score_20261201.md`. No reference law is substituted for the physical expectation. The result applies to small but fixed positive physical penalty `p`; it makes no claim that a later November admission calendar permits that choice.

### 1. Statement

Fix the bare odd blocking stage `L,J`, `m=W=0`, and use the physical normalized law

\[
\mu_\beta(dU,dk)=\pi_{0,\beta}(dU,dk),\quad
V_e=W_eP_e(U,k),\quad W_e\stackrel{\rm iid}{\sim}c_t,
\quad t=\beta p.
\]

Write `q_beta` for the resulting target density, and let `S_b=X_b log q_beta` for a unit quaternion generator at the initial endpoint of the positive edge `b`. The torus is even and legal, has the inherited predictor margin, and has all coarse periods at least eight. Let

\[
q_{\mathrm W,\kappa}(V)=Z_\kappa^{-1}
 \exp\{-\kappa\sum_F\operatorname{price}(Q_F(V))\},\qquad \kappa\in\mathbb R,
\]

where the sum is over every original positive elementary coarse plaquette. The theorem below allows `kappa` to depend arbitrarily on beta and on volume.

There are explicit positive constants `K_P,K_C`, depending only on the fixed stage, with the following property. Assume

\[
0<p\le p_*:=\frac1{8(K_P+\sqrt{K_PK_C})}.                 \tag{1}
\]

On the actual sharp-energy subsequences constructed in the incident-score note, at all sufficiently late selected strengths,

\[
\inf_{\kappa\in\mathbb R}
 \|X_b\log(q_\beta/q_{\mathrm W,\kappa})\|_{L^2(q_\beta)}^2
\ge c_p\,t=c_p p\beta,                                \tag{2}
\]

where one explicit choice is

\[
c_p=\left[4\left(10\sqrt{10+\tfrac23pK_C}
                   +7\sqrt{4+\tfrac23pK_P}\right)^2\right]^{-1}>0.
                                                               \tag{3}
\]

The estimate holds for every unit colour generator. Constants and the eventual threshold are independent of the legal volume. Selection of the good strengths still takes place with one period held fixed on each logarithmic interval, exactly as in the source; this does not prove the assertion on an arbitrary preassigned discrete calendar.

Thus one scalar nearest-plaquette Wilson coupling cannot absorb the complete leading physical scalar score throughout this allowed small-penalty regime. The mechanism is incompatibility between two actual Ward tests, not a large raw-score estimate alone.

### 2. The geometric incompatibility

Let `F_1,...,F_6` be all six plaquettes incident on `b` in four dimensions. Orient and base each boundary word so its first edge is `+b`, and write

\[
u_A=\Re Q_A,\qquad y_A=\operatorname{Im}_A Q_A,
\qquad T_b=\sum_{j=1}^6 y_{F_j}.
\]

Here `A` as a subscript on `Im` denotes the fixed unit colour generator; a loop label such as `C` or `P` denotes the geometric path. With `P=F_1`, choose a coarse `3 by 2` rectangle `C` in the plane of `P`, with `b` the middle edge of its length-three side. Coordinates in that plane can be fixed as

\[
x=(1,0),\quad b:(1,0)\to(2,0),
\]

and the based path is

\[
(+e_1,+e_1,+e_2,+e_2,-e_1,-e_1,-e_1,-e_2,-e_2,+e_1).
\]

It has ten edges, no repeated edge, and shares exactly the positively traversed edge `b` with each `F_j`. The plaquette `P` shares its four edges with itself and only `b` with each of the other five faces. Consequently, for the signed edge-incidence inner product,

\[
\sum_j\langle c_P,c_{F_j}\rangle=4+5=9,
\qquad
\sum_j\langle c_C,c_{F_j}\rangle=6.                    \tag{4}
\]

A corner-based `1 by 2` rectangle would give eight in the second equation and must not be confused with this geometry. All six incident faces remain in the action and in `T_b`.

Since `X_b price(Q_F)=y_F` for every incident face in this convention,

\[
X_b\log q_{\mathrm W,\kappa}=-\kappa T_b,
\quad R_\kappa:=X_b\log(q_\beta/q_{\mathrm W,\kappa})=S_b+\kappa T_b.
                                                               \tag{5}
\]

Both loops start with `b`, so Haar integration by parts under the same actual density gives

\[
\mathbb E_q[y_P S_b]=-\mathbb E_q u_P,
\qquad \mathbb E_q[y_C S_b]=-\mathbb E_q u_C.             \tag{6}
\]

### 3. Stage-only predictor constants on the actual good strengths

Use the exact constants of the incident-score note,

\[
\gamma=\frac2{L^3(L^2-1)},\quad
a_L=48+6\log(10/\gamma)+4\log24,
\quad K_0=24+2a_L/\log2.
\]

At least half the logarithmic measure of every interval `[R,R^2]`, with the period held fixed there, consists of strengths satisfying

\[
\mathbb E_{\mu_\beta}S_W/N_f\le K_0/\beta.              \tag{7}
\]

This is the actual positive bare Pfaffian/tag law. The tag sum remains exactly one and the matched thermal translation symmetry is unchanged.

Let `C_wire` be the all-tag bond comparator from the incident-score source. For a fixed contractible coarse loop of length `m` and a chosen filling of `a` coarse faces, telescoping the genuine predictor words against the straight fine paths and filling gives

\[
d(P_{\rm loop},I)\le C_{\rm loop}\max_{r\in D_{\rm loop}}d(U_r,I),
\quad C_{\rm loop}=mC_{\rm wire}+aL^2.                  \tag{8}
\]

`D_loop` contains the complete native predictor comparison patches for all edges and the whole fine filling. Let `M_loop` be its fixed oriented-face template cardinality, enlarged for all required orientations. The source's coarse-translation estimate and (7) imply

\[
\mathbb E_{\mu_\beta}\operatorname{price}(P_{\rm loop})
\le K_{\rm loop}/\beta,
\quad K_{\rm loop}=C_{\rm loop}^2M_{\rm loop}L^4K_0.    \tag{9}
\]

For the six elementary faces use one common

\[
K_P=(4C_{\rm wire}+L^2)^2M_PL^4K_0,
\]

and for the specified rectangle use

\[
K_C=(10C_{\rm wire}+6L^2)^2M_CL^4K_0.                  \tag{10}
\]

The face templates are finite, completely specified by the native predictor comparator and these displayed loops. Their cardinalities do not grow with the torus. The same estimate applies to each elementary face in a fixed box containing the two loops and all six incident faces; it will justify the local flat limit used below.

There is a simpler and sharper sufficient choice. The genuine predictor holonomy of `C` is a product of six conjugated elementary predictor plaquette holonomies, from its `3 by 2` filling. Nonabelian telescoping and Cauchy give pointwise `price(P_C)<=6 sum_{six filling faces} price(P_F)`. Taking `K_P` to cover these translated faces as well, one may set `K_C=36 K_P`, or take the minimum of this constant and (10). In particular the explicit condition `0<p<=1/(56 K_P)` suffices for (1). This is a statement about the actual latent predictor links, before adding any kernel noise.

### 4. A uniform finite-link noise expansion

For any fixed smooth function `f` on finitely many SU(2) links, with the original left noise convention,

\[
\mathbb E_W f(WP)=f(P)+\frac1{2t}\sum_e\Delta_ef(P)+O_f(t^{-2}),
                                                               \tag{11}
\]

uniformly in every predictor configuration `P`. The constant depends only on finitely many derivatives of `f` and its fixed link support. In particular it is independent of beta, the torus, tags and held fine fields.

Here is a direct proof, without replacing the dice by heat kernels. Write `W=exp(xi)` with `xi=theta n`, `0<=theta<=pi`, and `n` uniform on the unit two-sphere. Centrality and inversion symmetry kill odd moments. If `r=1-cos theta`, the original radial density is proportional to `r^(1/2) exp(-tr) sqrt(2-r)` on `[0,2]`. The elementary Gamma comparison bounds `E r^2=O(t^-2)`. Also `theta^2<=pi^2 r/2`, so `E theta^4=O(t^-2)`. One-die Haar integration by parts gives exactly

\[
\mathbb E\sin^2\theta=3\mathbb E\cos\theta/t,
\quad \mathbb E\cos\theta=1+O(t^{-1}).
\]

Since `theta^2-sin^2 theta=O(theta^4)`,

\[
\mathbb E\xi_i\xi_j=(t^{-1}+O(t^{-2}))\delta_{ij}.
\]

Taylor expansion of `f(exp(xi)P)` to third order with the fourth-order integral remainder gives the one-link form of (11). Finite iteration gives the product form. All derivatives are bounded on the compact link group. The expansion is applied only to fixed polynomial loop functions.

For the cross moment replace the colour component product, using actual site-gauge invariance, by its isotropic average

\[
f_{A,F}(V)=\tfrac13\operatorname{Im}Q_A(V)\cdot\operatorname{Im}Q_F(V).
\]

At a locally pure-gauge configuration,

\[
f_{A,F}=0,
\quad \tfrac12\sum_e\Delta_ef_{A,F}=\langle c_A,c_F\rangle.
                                                               \tag{12}
\]

One can gauge the local pure-gauge configuration to identity to compute this. Each common oriented edge supplies the scalar covariance `1/t`; reversing one traversal changes its sign.

The expectation of the Laplacian in (11) converges uniformly to (12) on the good strengths. To justify this without assuming the predictors themselves are independent, enclose the finite support in a fixed contractible box. By (9), every elementary predictor plaquette in that box tends to identity in probability. Every flat assignment on the box is a pure gauge. A finite spanning-tree gauge and compactness therefore show that the predictor law approaches the pure-gauge subset in probability, modulo gauge. The function in (12) is continuous and gauge invariant. Its expectation consequently converges to its constant value there. This proof is uniform in the global period because the box and its compact configuration space are fixed. Quantitatively, a coordinate-tree gauge plus the same finite fillings gives an `O(beta^-1/2)` error, but only convergence is needed. Crucially this error multiplies `1/t` in (11); it is not asserted to be `O(1/beta)` by itself.

### 5. Two incompatible same-law mixed moments

Put

\[
D_P=\mathbb E_q[y_PT_b],\qquad D_C=\mathbb E_q[y_CT_b].
\]

The latent term in (11) is controlled directly under the original predictor law. Isotropy and `|Im Q|^2<=2 price(Q)` give, for `A=P,C`,

\[
\left|\mathbb E_\mu[y_AT_b]\right|
\le\sum_{j=1}^6\frac23
 \sqrt{\mathbb E_\mu\operatorname{price}(P_A)
       \mathbb E_\mu\operatorname{price}(P_{F_j})}
\le\frac{4\sqrt{K_AK_P}}\beta.                         \tag{13}
\]

Combining (4), (11), (12), (13) yields the rigorous interval asymptotics

\[
\left|tD_P-9\right|\le4pK_P+o(1),
\qquad
\left|tD_C-6\right|\le4p\sqrt{K_CK_P}+o(1).             \tag{14}
\]

The latent error is retained; no convergence to the noise-only law is claimed. Under (1), the sum of the two displayed fixed error bounds is at most one half. In particular all sufficiently late good strengths obey

\[
8\le tD_P\le10,\qquad 5\le tD_C\le7.                 \tag{15}
\]

This is the useful actual finite-volume certificate: all original couplings remain active, and two physical moments inhabit disjoint intervals.

### 6. Exact elimination of the reference and the residual lower bound

For any simple loop of length `m`, integration of each independent central die gives the exact first-moment formula

\[
\mathbb E_q u_A=\alpha_t^m\mathbb E_\mu u_A,
\quad \alpha_t=\mathbb E_{c_t}\Re W\in(0,1).
\]

The original one-die estimate `1-alpha_t<=3/(2t)` and (9) imply

\[
\varepsilon_A:=1-\mathbb E_q u_A
\le\frac{3m/2+pK_A}{t},
\quad
\mathbb E_q y_A^2\le\frac{m+\tfrac23pK_A}{t}.          \tag{16}
\]

Thus both actual loop means tend to one, uniformly over the indicated volumes. Define the scalar test, whose two coefficients are real physical expectations at the current beta and volume,

\[
\psi=tD_Py_C-tD_Cy_P.
\]

Its variable-target read is the finite union of `C` and `P`. The calibration moments also use all six incident faces and integrate the original complete fine/tag and target law; no locality assertion about that global integration is made. Its key property is exact:

\[
\mathbb E_q[\psi T_b]=0.
\]

By the actual Ward equations (6), for every kappa,

\[
\mathbb E_q[\psi R_\kappa]
=-tD_P(1-\varepsilon_C)+tD_C(1-\varepsilon_P).
\]

From (15), `t(D_P-D_C)>=1`. Once both epsilons are at most `1/34`, the last absolute value is at least `1/2`. Equations (15),(16) give

\[
\|\psi\|_{L^2(q)}
\le\frac{10\sqrt{10+\tfrac23pK_C}
              +7\sqrt{4+\tfrac23pK_P}}{\sqrt t}.
\]

Cauchy applied only at this last step proves (2)-(3). What adds content beyond a one-plaquette Ward lower bound is the independent physical calculation (14) and the exact elimination of every scalar Wilson coupling. Optimizing kappa, letting it diverge, or changing its sign cannot evade (2).

### 7. Stronger extension: arbitrary individual plaquette couplings

The same small-penalty hypothesis actually excludes the entire elementary-plaquette exponential family, even if every geometric plaquette has a separate real coefficient depending on beta and volume. At the one marked bond `b`, its reference score is a linear combination of the six variables `Y=(y_{F_1},...,y_{F_6})`. Thus it suffices to annihilate their complete six-dimensional span.

Under the actual law define

\[
G=\mathbb E_q[YY^T],\quad h=\mathbb E_q[Yy_C],
\quad B_P=4pK_P,\quad B_C=4p\sqrt{K_PK_C}.
\]

The finite-link expansion above gives the matrix estimates

\[
\|tG-(3I_6+\boldsymbol1\boldsymbol1^T)\|_{\mathrm{op}}
 \le B_P+o(1),\qquad
\|th-\boldsymbol1\|_2\le B_C/\sqrt6+o(1).               \tag{17}
\]

For the first estimate every latent entry has absolute value at most `2 p K_P/3` after multiplication by `t`; its operator norm is at most six times that bound. For the second each latent entry is at most `2 p sqrt(K_P K_C)/3`. The noise terms are exactly the signed overlap matrices: diagonal four, off-diagonal one, and `C` overlaps each face in one edge. These facts preserve all distinct plaquette marks and use no independence among predictors.

Assumption (1) is `B_P+B_C<=1/2`, so `G` is positive definite at all sufficiently late good strengths. Put

\[
a=G^{-1}h,\quad a_0=\boldsymbol1/9,\quad
\psi_6=y_C-a^TY.
\]

This is an exact physical least-squares projection. It obeys

\[
\mathbb E_q[\psi_6Y]=0,\quad
\mathbb E_q\psi_6^2
=\mathbb E_qy_C^2-h^TG^{-1}h
\le\frac{10+\tfrac23pK_C}{t}.                         \tag{18}
\]

The resolvent identity applied to `tG` yields

\[
\limsup\left|\boldsymbol1^Ta-\tfrac23\right|
\le\frac{B_C+\tfrac23B_P}{3-B_P}\le\frac16,
\qquad
\limsup\|a\|_1\le\frac{6+B_C}{3-B_P}\le\frac{12}5.
                                                               \tag{19}
\]

For the last inequalities substitute `B_C<=1/2-B_P`, `0<=B_P<=1/2`; the first fraction decreases in `B_P` and the second increases. Hence eventually `sum_i a_i<=7/8` and `||a||_1<=3`. By (16), arrange also that the mean prices of `C` and all six faces are at most `1/96`. Applying the exact actual Ward identity separately to every `y_{F_i}` and to `y_C` gives

\[
\left|\mathbb E_q[\psi_6S_b]\right|
=\left|-(1-\varepsilon_C)
       +\sum_i a_i(1-\varepsilon_{F_i})\right|
\ge\frac18-\frac4{96}=\frac1{12}.                     \tag{20}
\]

For arbitrary six real coefficients `kappa_i`, orthogonality (18) implies

\[
\boxed{
\mathbb E_q\left(S_b+\sum_{i=1}^6\kappa_i y_{F_i}\right)^2
\ge\frac{t}{144(10+\tfrac23pK_C)}.}                   \tag{21}
\]

Consequently arbitrary location- and orientation-dependent elementary-plaquette couplings do not remove this actual leading residual either. Coefficient signs, relative sizes, and divergence rates are unrestricted. The extension does not apply to references containing additional rectangle or larger-loop couplings, whose score span must be enlarged and separately tested. Equations (17)-(21) are a same-physical-measure multi-mark consistency obstruction; the finite matrix computation alone is not a substitute for the predictor/noise estimates that justify (17).

### 8. Scope and source pins

The constants are conservative. The theorem neither excludes Wilson extraction for arbitrary fixed p nor proves that every local multi-coupling reference fails. Adding non-plaquette loop couplings changes the finite span against which the Ward tests must be annihilated; that is a separate question. This theorem proves a positive unavoidable residual of order beta in squared L2 for all elementary-plaquette actions over an explicitly allowed small-p regime. It concerns the same scalar physical measure, not the full mixed Majorana source hull, complex tube, donor admission, or all-depth trajectory.

Inputs are the following supplied pinned sources:

* `all_active_incident_score_20261201.md`, input `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be`, §§ Original sources and normalization, Concentration of the actual marked plaquette, Sharp order at a positive fraction of late strengths.
* October `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`, `YM/RG/Block.lean` original normalized radial kernel and same-tag predictor; `YM/Branch/Covariant.lean` same-tag covariance; `YM/RG/Patch.lean` `KernelChoices` records `penalty>0` with no further lower bound in that structure.
* W5 science pin `a901387556ac578738baa8c5e0c5360bcc865656`, original positive bare body, gap, likelihood and physical normalization.
* Fine comparator #208, pin `3cae3ae77c5606b1be91e309bfd443b83778d612`, `coarse_lift_reference.md` §2 and `actual_local_rms_bridge.md` §4.3; complete all-tag local predictor comparison.

No Lean claim is made. The novel continuum argument is (11)-(21), including the two-loop elimination and the complete six-face orthogonal projection. Finite signed-incidence geometry is independently executable and can be checked without sampling the actual physical law.

---

## 附录 B：同测度投影、标定与全局一致性

This is an independent mathematical review of the scalar-reference question for Issue #138 / PR #274. It uses the actual positive normalized coarse density `q` and the physical original noise strength `t=βp`. Its identities do not replace the fine/tag/Pf body or any denominator. The concrete source is `work/sources/all_active_incident_score_20261201.md`, scientific input `0a5c1507914a5cb185e5987fb022e9cd8f1ad7be`, together with the source pins stated there. The source's `q=∫K dπ₀`, `ν_V=K dπ₀/q`, original tag likelihood and original positive intermediate Pf body are retained throughout. The terminal signed Berezin normalization has no role in the following positive-density Hilbert-space identities. No statement here proves C15 closure.

### 1. All six incident plaquettes, exactly

Fix one positive bond `b:x→x+μ` on a legal four-dimensional coarse torus of side at least four. Each of its six incident elementary plaquettes can be inverted/cyclically rebased, without changing its price, so that its oriented word is

`Q_j=V_b R_j`, `j=1,…,6`,

where `R_j` is independent of `V_b`. For a fixed unit imaginary quaternion `A`, put `u_j=Re Q_j`, `y_j=Im_A Q_j`, and let `X_b` be left multiplication by `exp(sA)` on `V_b`. Then

`X_b u_j=−y_j`, `X_b y_j=u_j`.

For the genuine full Wilson action `H=Σ_P(1−Re Q_P)`, with every elementary face present exactly once,

`T_b=X_b H=Σ_{j=1}^6 y_j`, `X_b²H=Σ_{j=1}^6 u_j`.

This is the complete derivative. Omitting incident faces changes the reference action and invalidates the Wilson formulas below.

All expectations below use the one actual `q(V)dV`. Define

`S_b=X_b log q`, `F_b=E_q S_b²`, `c_j=E_q u_j=1−ε_j`, `C_jk=E_q(y_j y_k)`.

Product-Haar integration by parts gives `E_q(y_j S_b)=−c_j`. Gauge invariance at the common base `x` gives the observable formulas

`C_jk=(1/3) E_q[Im Q_j·Im Q_k]`,

`C_jj=(1/3)E_q(1−u_j²)=(2ε_j−E_q(1−u_j)²)/3`.

In particular `C_jj≤2ε_j/3`; off-diagonal entries are genuine same-law face correlations and cannot be discarded.

#### Positive definiteness

`C` is positive definite for the full positive finite-volume density in the source. If `aᵀCa=0`, the continuous function `Σa_jy_j` vanishes everywhere, since `q` is strictly positive. Set `V_b=I` and all transverse links in the six plaquettes equal to `I`. Each plaquette has its own distinct opposite bond parallel to `b`; on periods at least four these six links are distinct. Varying only that link rotates just the corresponding `Q_j`, so each `a_j=0`. The conclusion uses full support of the actual positive density, not a small-field approximation.

Let `α_b=C⁻¹c` and

`I_b=F_b−cᵀC⁻¹c≥0`.

The Hilbert-space projection of `S_b` onto `span{y_1,…,y_6}` is `−Σ_j(α_b)_j y_j`; its orthogonal complement has squared norm `I_b`. Consequently, for every fixed scalar `κ`,

`||X_b log(q/q_ref)||²_{L²(q)} = I_b+(κ1−α_b)ᵀC(κ1−α_b)`,  (1)

where `q_ref=Z_ref⁻¹ exp(−κH)`. The normalization is target-independent, so it contributes no derivative.

This is an exact finite-volume identity. It separates a score component invisible to the six Ward tests from failure of the six required local couplings to agree. Both terms are nonnegative. In particular six Ward equations `c=κC1` do not by themselves control `I_b`.

Set `h_b=1ᵀc`, `g_b=1ᵀC1>0`, `κ_b*=h_b/g_b`. The equivalent scalar decomposition is

`||S_b+κT_b||²=J_b+g_b(κ−κ_b*)²`,

`J_b=F_b−h_b²/g_b=I_b+W_b`,

`W_b=cᵀC⁻¹c−h_b²/g_b≥0`.  (2)

`W_b` is a computable incompatibility cost from actual one- and two-loop moments alone. If it diverges along a sequence, no single Wilson coupling can give a bounded residual along that sequence. Conversely, no such divergence is established by the already-known concentration bound alone.

### 2. A quantitative actual coupling bracket

The source gives the complete-score contraction bound. With `a(t)=E_{c_t}Re W`, it is more precisely

`F_b≤t a(t)≤t`.

Write `E_b=Σ_{j=1}^6 ε_j`, so `h_b=6−E_b`. Since `(Σy_j)²≤6Σy_j²`,

`g_b≤6Σ C_jj≤4E_b`.

IBP plus Cauchy gives `h_b²≤F_b g_b≤t a(t)g_b`. Thus, whenever `h_b>0`,

`h_b/(4E_b) ≤ κ_b* ≤ t a(t)/h_b`.  (3)

These are actual-law bounds. At fixed `L,J,p`, the source's bounds for all six specified faces give `κ_b*=Ω(β/logβ)` and `κ_b*=O(β)`. On its positive-logarithmic-measure late-strength sets with all relevant `ε_j=O(1/β)`, they give `κ_b*=Θ(β)`. The same fixed set of six faces is controlled by the source's translation/comparator estimate. This does not select every preassigned discrete calendar.

If the actual residual RMS is at most `K`, (2) implies

`|κ−κ_b*|≤K/√g_b≤K√(t a(t))/h_b`.  (4)

Therefore a bounded residual forces absolute calibration to the same-law optimum within `O(√β)`, and forces the above growing scale of `κ`. On the good-strength sequence its relative tolerance is `O(β^(−1/2))`.

A sufficient certificate using only same-law loop moments and the known noise bound is

`t a(t)−h_b²/g_b≤C`, `g_b(κ−κ_b*)²≤D`

`⇒ ||S_b+κT_b||²≤C+D`.  (5)

Both left-hand quantities are nonnegative. This is a real sufficient condition but may be much stronger than necessary; no claim is made that actual `q` satisfies its near-saturation hypothesis. In particular the missing posterior information below can be order `t`.

### 3. Several marked bonds and one common Wilson coupling

Choose fixed positive weights `w_b` and a family of marked bonds (or bond/colour marks). Weights can sum to one to discuss volume-averaged RMS; an unnormalized sum over every bond would impose a stronger extensive condition. Apply (2) at each mark and define

`G=Σ_b w_b g_b`, `κ̄=(Σ_b w_b h_b)/G`.

Exactly,

`Σ_b w_b ||S_b+κT_b||²`

`=Σ_b w_b J_b + Σ_b w_b g_b(κ_b*−κ̄)² + G(κ−κ̄)²`.  (6)

This is a necessary and sufficient bounded-residual decomposition along any family: each nonnegative term on the right must be uniformly bounded, and those bounds suffice. It distinguishes the irreducible local error, incompatibility between preferred couplings at different marks, and calibration of the chosen common coupling. Translation invariance may make some `κ_b*` equal in the actual bare model; no anisotropy obstruction should be claimed without measuring or proving it.

### 4. Multi-coupling references and the global integrability condition

For fixed real target-independent coefficients, let

`H_a=Σ_P M_{Pa} price(P)`, `q_ref∝exp(−Σ_a κ_aH_a)`.

At bond `b`, let `M_b` restrict the face-coefficient matrix to its six incident faces. Then `T_{ba}=Σ_j(M_b)_{ja}y_{bj}` and

`Σ_b w_b ||S_b+Σ_aκ_aT_{ba}||²`

`=Σ_b w_b I_b + Σ_b w_b(M_bκ−α_b)ᵀC_b(M_bκ−α_b)`.  (7)

This is the precise global assembly requirement. Fitting six coefficients independently at each bond is insufficient: the same face coefficient must be used at all four of its boundary bonds. For one independent coupling per plaquette, exact matching in every local Ward span requires a single `κ_P` with `κ_P=(α_b)_P` for each incident `b`. A locally fitted collection need not satisfy this condition.

For more general smooth local features, put `T_{ba}=X_bH_a`,

`F=Σ_b w_b E S_b²`,

`G_ad=Σ_b w_b E(T_{ba}T_{bd})`,

`h_a=Σ_b w_b E X_b²H_a=−Σ_b w_b E(S_bT_{ba})`.

Then for every `κ`,

`L(κ)=F−2κᵀh+κᵀGκ`

`=F−hᵀG†h+(κ−G†h)ᵀG(κ−G†h)`.  (8)

`h` lies in the range of `G`: if `Gv=0`, the field `Σ_av_aT_{ba}` is zero in the weighted Hilbert space and hence `vᵀh=0`. Thus the Moore–Penrose formula remains valid for redundant features. Minimizers are `G†h+ker G`. Under the constraint `κ_a≥0`, the optimum is the metric projection onto that cone in the quotient by `ker G`; the unconstrained formula does not guarantee nonnegative individual couplings.

Couplings may depend on `β`, volume and fixed source parameters through actual expectations, but must be independent of the target `V`. Inserting a fitted `κ(V)` into the action adds derivative terms `(X_bκ_a)H_a`. A list of independently prescribed link-score functions need not be a gradient of a global scalar density. Defining actual fixed features first avoids both errors and automatically preserves gauge covariance when the features are gauge invariant.

### 5. Computing the remaining information with the original law

Let `s_b=X_b log c_t(V_bP_b⁻¹)`. The physical generative law and its same posterior give

`F_b=E s_b²−E_q Var_{ν_V}(s_b)`

`=t a(t)−E_q Var_{ν_V}(s_b)`.  (9)

No fine/tag factor is omitted. Equations (1), (2), (7) and (9) express the exact floors in terms of original normalized expectations. A lower bound on the posterior variance can improve sufficient certificate (5). Numerical estimators of these differences need controlled absolute error; subtracting two order-`t` quantities does not automatically establish an order-one floor.

There is also a direct posterior-mean criterion. Regard each original predictor as a unit quaternion and put `m_b(V)=E_{ν_V}P_b`. Write the Wilson local action as

`H(V)=6−⟨V_b,B_b(V_{≠b})⟩+H_{not\,incident}`,

where `B_b` is the sum of all six oriented staples, in the quaternion embedding; it need not have unit length. For the three orthonormal left generators `A_r`,

`S_{br}+κT_{br}=⟨A_rV_b, t m_b(V)−κB_b(V_{≠b})⟩`.

Consequently

`Σ_{r=1}^3 ||S_{br}+κT_{br}||²_{L²(q)}`

`=E_q[|t m_b−κB_b|²−⟨V_b,t m_b−κB_b⟩²]`.  (10)

This is an exact necessary and sufficient geometric condition using the actual normalized posterior: its tangential mean predictor must match the full Wilson staple. The radial component does not enter a link derivative. When `κ~t`, bounded residual requires tangential alignment to order `1/t` in RMS. Existing mean plaquette concentration alone does not supply this accuracy.

### 6. Exact gauge-invariant fixture: every elementary Ward test can match

This section is an abstract control on the same lattice, not the physical generated `q` of the source. Fix one elementary face `P` and `0<|a|<1`. Take

`q(V)=(1+a u_P)²/Z`, `Z=1+a²/4`,

relative to probability product Haar. It is positive, smooth and gauge invariant. For each bond on `P` and each unit colour generator,

`c_P=a/(2Z)`, `C_PP=(6+a²)/(24Z)`, `F_b=a²/Z`.

Each other incident face has a distinct edge independent under Haar; integrating that edge gives `c_j=0`, `C_jj=1/4`, and all off-diagonal entries of the local `C` vanish. Set one globally defined plaquette coupling

`κ_P=12a/(6+a²)`, all other `κ_Q=0`.

Then `q_ref∝exp(κ_Pu_P)` satisfies every elementary face/bond/colour Ward matching equation globally. Nevertheless, on every bond of `P`,

`||X_b log(q/q_ref)||²=a⁴/[Z(6+a²)]>0`.  (11)

For a bond outside `P`, both scores vanish. Thus even globally integrable exact Ward matching does not identify the density or make the residual zero. This bounded fixture alone does not refute a purported uniform upper bound.

#### Uniform boundedness is not implied either: smooth high-frequency construction

Fix any finite lattice and any fixed positive Wilson reference `q₀∝e^(−κH)`. For every marked bond/incident face, form the gauge-invariant Ward constraint

`g_{bj}=−u_{bj}+(κ/3) Im Q_{bj}·Σ_k Im Q_{bk}`.

Every `E_{q₀}g_{bj}=0`. Gauge invariance implies that `E_qg_{bj}=0` is equivalent to `E_q[y_{bj,A}X_b log(q/q₀)]=0` for every unit colour direction `A`.

Let `E` be the finite-dimensional span of the constant and all these smooth invariant `g_{bj}` in `L²(q₀)`. Choose a smooth orthonormal basis of that span. For a fixed elementary face `P`, let

`f_n=(cos(nu_P)−Proj_E cos(nu_P))/2`.

Each projection coefficient tends to zero by the Riemann–Lebesgue lemma: condition on all links except one in `P`; `u_P` has an absolutely continuous Haar halftrace density, and the bounded smooth extra weight is integrable. Finite dimensionality then implies that the projection tends to zero in `C¹`. Thus `|f_n|≤1` eventually and `E_{q₀}f_n=E_{q₀}(f_ng_{bj})=0` exactly.

For fixed `0<δ<1`, set `q_n=q₀(1+δf_n)`. These are normalized, strictly positive, smooth, gauge-invariant laws with all of the above Ward moments exactly matched to the same `q₀`. But for any bond `b` of `P`,

`||X_b log(q_n/q₀)||²_{L²(q_n)}`

`=δ² E_{q₀}[(X_b f_n)²/(1+δ f_n)]`.

Moreover

`n⁻² E_{q₀}(X_b f_n)² → (1/8)E_{q₀}(X_b u_P)²>0`,

again by Riemann–Lebesgue applied to `sin²(nu_P)`. The residual Fisher therefore grows as `Θ(n²)` while every finite elementary Ward consistency equation is exact. This demonstrates why a uniform conclusion requires the orthogonal floor in (1)/(7), or some independent sufficient estimate such as (5)/(9)/(10). This construction is explicitly not asserted to be obtainable from the original physical noise at a fixed `t`; that family has the additional `F_b≤t a(t)` constraint.

### 7. Actual finite-strength exclusion of exact positive Wilson equality

Unlike the fixtures above, this conclusion applies directly to the original physical finite-`t` kernel. Suppose `q_ref∝exp(−Σ_Pκ_P price(P))`, all `κ_P≥0`, and at least one `κ_P>0`. Then `q` cannot equal `q_ref` on the full real target space at any finite `t>0`. Consequently the sum of squared residual scores over all link/colour directions is strictly positive. This result has no asserted late-uniform lower bound.

To prove it, both densities extend holomorphically to the product of complexified link groups. The physical kernel uses the analytic halftrace `u(V_eP_e⁻¹)`; its finite compact integral is holomorphic by domination on every compact subset. If the real densities agreed, the identity theorem on the compact real form would give equality on the connected complexification.

Choose two adjacent boundary links of a face `P` with `κ_P>0`. Put all other target links at identity, and put these two links, with the orientation signs of their traversal in `P`, at `exp(rσ₃)`, where `σ₃=diag(1,−1)` and `r>0`. Thus the chosen face halftrace is `cosh(2r)`. Every other face word is a product of commuting boosts or their inverses and has halftrace `cosh(kr)≥1`, for an integer `k`. Therefore

`q_ref(V(r))≥Z_ref⁻¹ exp[κ_P(cosh(2r)−1)]`.

For a compact predictor `P_e`, the real part of the analytic halftrace on a boosted link is at most `cosh r`: write the predictor's relevant quaternion coordinates as `a,b`, obtaining `a cosh r ± i b sinh r`, with `|a|≤1`. On an unchanged identity target that real part is at most one. If `N_e` is the number of positive target bonds, the actual normalized kernel hence satisfies

`|q(V(r))|≤Z_t^(−N_e) exp[t(N_e−2+2cosh r)]`.

The former has logarithmic growth of order `exp(2r)` and the latter of order `exp(r)`, a contradiction. This uses the original positive normalized prior only to bound the modulus of its integral; all its tags and Pf factors remain present. If all link/colour residuals vanished in `L²(q)`, strict positivity and smoothness would make the ratio constant everywhere on the connected real target manifold, and normalization would give the already-excluded equality.

This argument requires nonnegative plaquette couplings to prevent cancellation among the reference's growth terms. It is not a theorem about arbitrary signed multi-feature actions, a quantitative failure of bounded residuals, or the location of zeros of the physical partition function.

### 8. Scope and proof risks

* The equations above are actual finite-volume identities when `q` is the original positive physical marginal. Actual upper control of the projection floors is still absent from the supplied sources; Appendix A now proves a growing lower bound for the orthogonal floor in its stated small-penalty regime.
* No growing incompatibility cost within the elementary span has been established. Appendix A instead proves growth of the orthogonal floor using a rectangle test. It is a useful same-law falsification statistic, not a claimed obstruction already proved for the source model.
* Every incident face must be included. Face covariance off-diagonals can be of the same scale as diagonal terms.
* Positive definiteness is finite-volume and qualitative; the smallest eigenvalue can shrink with `β` or volume. Bounds using `C⁻¹` need conditioning/error control.
* Real `L²(q)` score control does not give a target supremum, a fixed-radius complex tube, a connected mixed-source/hull price, or a paid C15 family.
* Gauge/site covariance and all original source footprints remain necessary in any later native-support implementation. The reference action is local; its calibrated coefficients may be defined by global physical expectations.
* These are written mathematical proofs. This subtask ran no Lean toolchain and claims no formal PASS.
