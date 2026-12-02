# 补事件收缩：完整 Pfaffian 响应与重叠边界缺口

**结论：得到新的严格部分，尚未证明原质量协方差在任意距离上的收缩。** 本文证明实际归一化块条件核的全 compact 响应界，保留完整 Pfaffian、交叉 Wilson/pin/tag 项、局域 uniforms 和原条件分母。远边界尾对任意距离成立，没有 \(r=O(\beta)\) 窗口。重叠更新保持原测度也已证明。尚缺的是：单个 exterior cell 扰动在整个更新块中造成的、带空间权的联合耦合成本。现有 core-TV 界对边界层给出的成本无法通过本文的充分判据；这不构成原模型不收缩的证明。

## 1. 输入、范围与归属

Task cliff40-04，Wilson–Majorana C15；[Issue #138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/138)，[PR #274](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/274)。已只读核对 live Issue，human owner 为 Renko6626；PR head 与指定输入 **c64603920bde112039193f27b9392c11a34f9faa** 相同。最后核对：2026-12-02。

作者为 OpenAI Codex 主研究上下文，分别委派的 pfaffian_response、block_contraction 上下文贡献对应推导；independent_review 上下文独立审稿。系统按实际 Codex 会话记录，不以请求的模型名称替代可核实的运行信息。

保留原首个 bare elementary \(L=3,W=0,V=I\) 步、两个正 branch cutoffs、\(p>0\)、原 forest、全部物理 spin/colour 分量、AP seam、eligible period/collar 算术和实质量 \(|m|\le\gamma=1/108\)。常数是固定 stage 常数；不声称沿改变的 calendar 一致。本结果属于原 intermediate positive posterior；未估计后续 signed terminal denominator，未完成共同 complex supported admission、完整物理 source hierarchy 或 C15。

已读指定 pin 及 current-main 仓库约定、November priority、COORDINATION、CONTRIBUTING、live Issue/comments、PR #274/#268、research index 和 pinned C15 acceptance/obstructions。仅写本地独立 outputs；未 push、评论、购买 credits 或修改既有项目。

| 原输入 | 使用内容 | 实际 blob SHA |
|---|---|---|
| [posterior_mass_alarm_shell.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/posterior_mass_alarm_shell.md#L12-L40) | L12–40：原 Haar×uniform 联合表示、tag 重算、完整 stencil | f91e2d01a099346e12e8bd28f465a41770bad748 |
| [pinned_chart_mass_covariance.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/pinned_chart_mass_covariance.md#L27-L80) | L27–80：正 Pf、clean tag independence、compact gap、实际有限支撑、Pf 曲率 | 7c6e55ff00c858bd98bd0859395e3b1ed386ad10 |
| [localized_pinned_mass_covariance.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/cliff40_20261126/04/renko_november_generated_admission/localized_pinned_mass_covariance.md#L14-L63) | L14–63：完整 collar、实际条件核、normalized score、rough exterior 的 Pf 响应 | 24fb830072590b4b6032ce3c997d0439dadfe0fd |

前项是同机器 sym-c15-far-covariance/outputs/far_distance_mass_tail.md，特别是 Part A 的 (C4)–(C11)。其在 02772c7… 导入的上述三个 blob 与本次相同；本次只读使用 deep-core 条件 TV 和已支付的坏连接项，不重做报警或坏簇尾。

November donor 直接读取了 [QCD Token.lean，pin 53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31-L78)：Crop L31–35 要求真实 determining support、共同 complex differentiability 和 covariance；joined L47–51 合并真实支撑；Pack L69–78 要求 exact aggregation 及 row/column 支付。本次实概率供应件未自动满足这些完整接口。

## 2. 原联合 law 与条件核

令 \(z_x\) 包含归属于 coarse cell \(x\) 的自由链变量，以及 site/bond sampler 的辅助 uniforms。按固定局域规则分配每个 uniform，并把所有受其影响的 action 的反向 incidence 纳入完整 stencil。记
\[
 d\mu(z)=Z^{-1}f_m(U)e^{-\beta S(U,u)}dH(U)\,du,\qquad S=\sum_\ell s_\ell,
\]
\[
 f_m(U)=L^{-6N_c}\frac{\operatorname{Pf}(C_fM(U))}{\operatorname{Pf}(C_f)}>0,
 \qquad M=D_W(m)+Q^TQ.                                      \tag{1}
\]
每个 \(s_\ell\) 是原 Wilson face 或 coarse pin，读取完整有限 cell stencil \(I_\ell\)，包括 guards、frames、connectors 和 uniforms。其直径至多固定 \(r_0\ge1\)。新 \(U,u\) 使用自己的实际 tags，绝不固定旧 tags。

对 cell 集 \(A\)，完整更新核为
\[
 K_A^w(dz_A)=
 \frac{f_m(U_A,w_U)e^{-\beta S(z_A,w)}dH_A\,du_A}{Z_A(w)},
 \quad Z_A(w)=\int f_m(U_A,w_U)e^{-\beta S(z_A,w)}dH_A\,du_A>0. \tag{2}
\]
这是 (1) 的实际条件分母。不同 exterior 各有自己的原条件分母；比较时必须保留其精确比值。所有条件核均来自同一个全局 \(Z\)，没有另换 reference partition function。冻结全部 uniforms 时，删去 \(du_A\) 即得相应版本。

## 3. 全 compact Pfaffian 双有限差分

令 \(d=d_1\) 为 coarse periodic nearest-neighbour 距离，并设
\[
 u_*=\gamma^{-1},\quad \alpha=\log(1+\gamma/16),\quad
 n_g=4L^4,\quad n_f=12L^4,\quad k=18n_f.
\]
单位群切向的生成元为 \(ia\cdot\sigma,|a|=1\)。任意两链值有长度至多 \(\pi\) 的群测地线。令 \(m_1,m_2\) 是实际 \(D_eM,D_jD_eM\)（\(e\ne j\)）在全部 compact 背景和单位切向上的 operator-norm 上确界；遍历有限链/forest 模板及 periodic identification 前的所有 incidence。这些常数有限、与体积无关。必须将原小 chart 的导数上确界扩大至 compact 群。

原 gap 给出 \(\|M^{-1}\|\le u_*,\|M\|\le10\)。以到 \(F\) 的距离作指数共轭，仅八个 Wilson shifts 改变，总扰动至多 \(8(e^\alpha-1)=\gamma/2\)，cell 内 Gram 不变，故
\[
 \|\Pi_E M^{-1}\Pi_F\|\le2u_*e^{-\alpha d(E,F)}.            \tag{3}
\]
不要求矩阵正规。AP seam 符号不改变估计。

\(M_e\) 两侧支撑均在 \(c_e\) 的 radius-one 集 \(E_e\)，rank 至多 \(9n_f\)；若 \(d(c_e,c_j)>2\)，则 \(M_{ej}=0\)。\(k=18n_f\) 也覆盖 mixed contact 的支撑并集。正向定向 Pf 的平方 determinant 恒等式给出
\[
 D_jD_e\log f_m=\tfrac12\operatorname{Tr}(RM_{ej}-RM_jRM_e),
 \qquad R=M^{-1}.                                         \tag{4}
\]
第一项至多 \(ku_*m_2/2\)。第二项插入两组真实支撑投影，保留两条逆矩阵腿，用 \(d(E_e,E_j)\ge[d(c_e,c_j)-2]_+\)，得到
\[
 |D_jD_e\log f_m|\le H(d(c_e,c_j)),\qquad
 H(r)=\frac{ku_*m_2}{2}1_{r\le2}
       +2ku_*^2m_1^2e^{-2\alpha[r-2]_+}.                   \tag{5}
\]
这里从未对 rough action/guard 求导；Pf 本身在全部 compact 场上光滑。

令 \(\mathcal L(A)\) 为 origins 在 \(A\) 的自由链。对 disjoint \(A,B\)，任意内部值 \(a,a'\) 和 exterior 差异 \(b,b'\)，逐链沿实际群测地线，在两个参数上积分 (4)–(5)：
\[
 |\log f(a,b)-\log f(a',b)-\log f(a,b')+\log f(a',b')|
 \le\mathcal P(A,B),
\]
\[
 \boxed{\mathcal P(A,B)=\pi^2
 \sum_{e\in\mathcal L(A)}\sum_{j\in\mathcal L(B)}H(d(c_e,c_j)).} \tag{6}
\]
整个二参数族在 compact 群内，gap 一直有效。没有矩阵仿射插值、截断 Pf 或 factorization。只改变 uniforms 的 Pf 成本为零。

设
\[
 C_H=e^{4\alpha}(ku_*m_2/2+2ku_*^2m_1^2),\quad
 V_t=\left(\frac{1+e^{-t}}{1-e^{-t}}\right)^4.
\]
则 \(H(r)\le C_He^{-2\alpha r}\)。每个 torus cell 选一个 shortest signed representative，用 \(\mathbb Z^4\) 求和；若 \(d(A,B)\ge a\)，
\[
 \mathcal P(A,B)\le\pi^2C_Hn_g^2|A|V_\alpha e^{-\alpha a}.   \tag{7}
\]
每条链的加权行和还满足
\[
 \sum_jH(d(c_e,c_j))e^{\omega d(c_e,c_j)}
 \le n_g C_HV_{2\alpha-\omega},\qquad 0\le\omega<2\alpha.
\]
短周期、wrapping 不增大这些界；没有距离与 \(\beta\) 的比例限制。

## 4. 实际归一化块响应：近边界和远 Pf 都保留

原 fundamental chord 至多 2，price 为 chord 平方的一半，故 face 的 \(0\le s_\ell\le2\)，pin 的 \(0\le s_\ell\le2p\)。令对应上界为 \(b_\ell\)，定义
\[
 C_{\rm mix}(A,B)=
 \sum_{\ell:I_\ell\cap A\ne\varnothing,\ I_\ell\cap B\ne\varnothing}b_\ell.
                                                               \tag{8}
\]

**定理。** 对任意两个 exterior \(w,w'\) 仅在 \(B\subset A^c\) 不同，包括 rough fields 和不同的 exterior uniforms，
\[
 \boxed{\|K_A^w-K_A^{w'}\|_{\rm TV}
 \le\tanh\left(\frac{2\beta C_{\rm mix}(A,B)+\mathcal P(A,B)}4\right).}
                                                               \tag{9}
\]
TV 为 measurable events 上的 supremum。\(K_A\) 始终含整个 ambient-torus Pf。

证明：令 \(h(z_A)\) 为两未归一化密度的 log ratio。只读 exterior 的 action 因子成为内部常数；归一化后精确消去。同时读 \(A,B\) 的每一项，其 exterior 差分在 \([-b_\ell,b_\ell]\) 内，故内部振幅至多 \(2b_\ell\)。由 (6)，
\[
 \operatorname{osc}_{z_A}h\le2\beta C_{\rm mix}+\mathcal P,\qquad
 K_A^{w'}=\frac{e^h}{K_A^w(e^h)}K_A^w.                    \tag{10}
\]
第二式正是两个原条件分母的比值，保留全部归一化响应。guard/sampler 即使跳变，有限差分论证仍成立。

对任意概率 \(\nu\) 和有界实 \(h\)，
\[
 \left\|\frac{e^h\nu}{\nu(e^h)}-\nu\right\|_{\rm TV}
 \le\tanh(\operatorname{osc}h/4).                         \tag{11}
\]
写 \(Y=e^h\in[a,b]\)、\(m=EY\)，凸函数的 chord 界给出
\[
 \frac{E|Y-m|}{2m}\le\frac{(b-m)(m-a)}{(b-a)m}.
\]
右侧在 \(m=\sqrt{ab}\) 达到 \((\sqrt b-\sqrt a)/(\sqrt b+\sqrt a)\)，即 (11)。两点分布达到等号，常数 \(1/4\) 是准确的。

若 \(d(A,B)>r_0\)，则 \(C_{\rm mix}=0\)。两个 exterior 在整个更新块的完整 collar 上相同，即使共同 collar 很粗糙，局域 action/tag 仍精确相同。因此
\[
 \|K_A^w-K_A^{w'}\|_{\rm TV}
 \le\tanh(\mathcal P(A,B)/4)
 \le\frac{\pi^2C_Hn_g^2|A|V_\alpha}{4}e^{-\alpha a}.        \tag{12}
\]
这付清完整 Pf 的远条件依赖，没有把它变成有限 range。近边界的 (9) 仍有 \(2\beta C_{\rm mix}\)，现有上界可随 \(\beta\) 趋近 1，不能据此主张小收缩。

## 5. 重叠更新、uniforms 与共同耦合

令 \(P_AF=E_\mu[F\mid z_{A^c}]\)。对任意可重叠的 \(A_1,\ldots,A_s\)，tower property 精确给出
\[
 \mu P_{A_1}\cdots P_{A_s}=\mu.                           \tag{13}
\]
每个 \(P_A\) 对原测度可逆（满足 detailed balance，自伴；一般不是可逆线性算子）；组合通常不交换，也不等于 union block 的一次更新。不变性付清了重叠的分母一致性，未给出数值收缩。

**非法 core-only 简化的精确负控制。** 两比特正 law
\[
 \mu(00)=\mu(11)=3/8,\qquad\mu(01)=\mu(10)=1/8
\]
中，按两比特 marginal 重新抽样第一位、保留已经被积分的第二位旧值，得到均匀 law，距原 law 的 TV 为 \(1/4\)。随附脚本又在具有完整非局域 Pf 的四 cell 正模型中检验这一失败。它们反驳更新规则，不是原 gauge 模型的反例。

以下 core 结论保留前项的全部阈值：令 \(h_{\rm chart}\) 为原 good-coordinate cube 半宽，\(t_h=4\sin^2(h_{\rm chart}/2)\)、\(b_*=t_h/(2K_1)\)、\(R_h=R(t_h)\)，并要求
\[
 \beta\ge\max\{1,\beta_0,2K_0/t_h\},\qquad 0<\sigma\le s_0.
\]
这里 \(K_0,K_1,R(t)\) 来自前项 Part A，\(\beta_0,s_0\) 是含完整 stencil 的原 chart 常数；后文几何缩进宽度 \(h\) 与 \(h_{\rm chart}\) 是不同量。

前项 Part A 已给出：若 \(K\subset\Omega\subset\Omega^+\subset B\)、\(d(K,\Omega^c)\ge a\)、\(Q_{R_h}(\Omega^+)\subset B\)，且完整 stencil 容纳在 \(\Omega^+\)，则
\[
 \sup_{v,u}\|(\nu_B^{v,u})_{U_K}-(\pi_{\Omega,1})_{U_K}\|_{\rm TV}
 \le\epsilon:=|\Omega^+|e^{-b_*\beta}
                  +C_\sigma|K|\beta e^{-\sigma a/2}.     \tag{14}
\]
这里引用该结论，没有把它重报为全距离 mass covariance。

为耦合完整 state，还须控制 \(u_K\)。所有 action 的完整读取集有限；将 \(r_0\) 一次性扩大，容纳任何 assigned-to-\(K\) uniform 的全部受影响 action 及其完整反向 stencil。选 \(\Omega^+\) 包含这些集合。原 clean-branch 输入保证，在 \(G_{\Omega^+}\) 上，这些 action 对所有 tag/uniform 都是同一解析函数。故该事件上的密度不依赖 \(u_K\)，它们有 product Lebesgue law \(\lambda_K\)，并与其余变量独立。对剩余 uniforms、exterior 按真实条件边缘平均，再以原条件 bad probability 去掉 \(G\)，证明
\[
 \|(K_B^w)_{(U_K,u_K)}
       -(\pi_{\Omega,1})_{U_K}\otimes\lambda_K\|_{\rm TV}
 \le\epsilon.                                            \tag{15}
\]
该论证明确依赖完整反向 stencil 被容纳；不能把 unrestricted posterior 的 uniforms 当作独立变量。永久冻结全部 uniforms 的链即使在各 fibre 收缩，也不会自动消去 \(\operatorname{Cov}(E[F\mid u],E[G\mid u])\)。

由 (15)，用一次 core maximal coupling，可使整个 core 以至少 \(1-\theta\) 的概率一致，其中 \(\theta=\min(1,2\epsilon)\)。再按各自 core 条件化抽样全部 buffer，扩展为**同一个完整块耦合**，满足
\[
 E\sum_{i\in B}1_{z_i\ne z_i'}\le|B\setminus K|+\theta|K|. \tag{16}
\]
没有把多个不可兼容的逐点最优耦合相加。构造合法，但第一项支付了整个层。

## 6. 精确充分判据与尚未支付的层响应

取一个固定块的所有 translations \(B_t\)，共 \(N\) 个，每 cell 被 \(v\) 个块覆盖。不饱和立方块有 \(v=|B|\)。对 \(j\notin B_t\)，定义完整 cell state 的联合 transport 成本
\[
 c_{B_t}(j;\omega)=
 \sup_{w=w'\ {\rm off}\ j}
 \inf_{Q\in{\rm Cpl}(K_{B_t}^{w},K_{B_t}^{w'})}
 E_Q\sum_{i\in B_t}e^{\omega d(i,j)}1_{z_i\ne z_i'}.        \tag{17}
\]
使用可测共同耦合，或任意接近 inf 的可测 transport bounds。

**充分收缩判据。** 若某 \(\delta>0,\omega\ge0\) 满足
\[
 \sup_j\sum_{t:j\notin B_t}c_{B_t}(j;\omega)\le(1-\delta)v, \tag{18}
\]
则每块 rate-one 的完整 heat-bath dynamics，在权重
\(w_i=e^{\omega d(i,o)}\) 或 \(w_i=e^{-\omega d(i,A_0)}\)
的 Hamming transport 中，以 rate 至少 \(\delta v\) 收缩。

证明先取仅在 \(j\) 不同的两个状态。含 \(j\) 的 \(v\) 个块具有相同 exterior，可同样抽样、消去差异。其余块保留 \(j\)，新差异成本至多 \(w_jc_B(j;\omega)\)，因为 \(w_i/w_j\le e^{\omega d(i,j)}\)。随机选一个块的一步系数至多 \(1-\delta v/N\)。一般状态逐 cell 改动，用 transport triangle inequality，迭代并 Poissonize 即得。任意重叠均包含在计数中。

若 (18) 已被验证且 \(\omega>0\)，它确实提供全距离 covariance。对实值 bounded local \(f,g\)，支撑分别为 \(A_0,C_0\)，块 cell 数为 \(v\)、直径为 \(D\)，
\[
 |\operatorname{Cov}_\mu(f,g)|
 \le\frac{v|C_0|}{\delta}\|f\|_\infty\|g\|_\infty
       e^{\omega D}e^{-\omega d(A_0,C_0)}.                \tag{19}
\]
证明：加权收缩给出
\(\operatorname{osc}_i(P_tf)\le2\|f\|_\infty e^{-\delta vt}e^{-\omega d(i,A_0)}\)。
对 \(L=\sum_B(P_B-I)\)，不变性和各 \(P_B\) 的自伴性给出
\[
 \operatorname{Cov}_\mu(f,g)=
 \int_0^\infty\sum_B E_\mu\operatorname{Cov}_{K_B}(P_tf,g)\,dt.
\]
只有与 \(C_0\) 相交的块贡献，至多 \(v|C_0|\) 个。用实变量 covariance 界
\(\operatorname{osc}(F)\operatorname{osc}(G)/4\)，块内 oscillation 的逐 cell 和，
以及 \(d(i,A_0)\ge d(A_0,C_0)-D\)，积分得到 (19)。复值可拆实虚部分，安全增加因子 4。
这里**没有验证原模型的 (18)**；(19) 也未自动给出 all-degree mass 的 \(\beta^{-2}\) 系数或原 rooted-source price。

### 6.1 四维层成本的精确失败

取边长 \(l>2h\) 的 cell 立方块 \(B\)，core 每面缩进 \(h\)，其中整数
\(h\ge R_h+2r_0+a\)，使 (14)–(16) 的 buffers 全部容纳。设
\[
 v=l^4,\quad k_0=(l-2h)^4,\quad S_l=v-k_0,\quad
 N_{l,q}=(l+2q)^4-l^4,\qquad q\ge r_0.
\]
在每个 period 大于 \(l+2q\) 的 tori 上，固定 \(j\) 不在块内但
\(d_\infty(j,B)\le q\) 的 translations 恰有 \(N_{l,q}\) 个。这些 tori 属于要一致覆盖的范围。
由 (16) 得到 near-boundary 总上界
\[
 N_{l,q}(S_l+\theta k_0).                                 \tag{20}
\]
即使免除 core 失败 \(\theta=0\)，并把 \(h,q\) 乐观降到 1，上界与消去项 \(v\) 的比值仍是
\[
 \frac{[(l+2)^4-l^4][l^4-(l-2)^4]}{l^4}
 =\frac{64(l^2-1)(l^4+4)}{l^4}>1,\qquad l\ge3.             \tag{21}
\]
实际 \(h,q\) 更大只增加这一成本；正空间权也不能降低该粗上界。因此“core 一致、整层任意不同”的现有构造不能借 (20) 验证 (18)。

这是**当前耦合上界的失败**。大上界不是实际最优成本的下界，不能推论原模型、其他耦合或其他方法必然失败。

### 6.2 远 Pf 项可合法纳入同一判据

对 \(d_\infty(j,B)>q\ge r_0\)，(9)–(12) 允许 maximal coupling 整个块。令
\[
 0\le\omega<2\alpha,\quad t=2\alpha-\omega,\quad
 D=4(l-1),\quad C_P=\pi^2C_Hn_g^2/4.
\]
则
\[
 c_B(j;\omega)\le C_Pv e^{\omega D}\sum_{x\in B}e^{-t d(x,j)},
\]
\[
 \boxed{\sum_{B:d_\infty(j,B)>q}c_B(j;\omega)
 \le C_Pv^2e^{\omega D}V_{t/2}e^{-tq/2}.}                 \tag{22}
\]
先以整块 coupling 的失败概率乘 \(\sum_i e^{\omega d(i,j)}\)，再用
\(d(i,j)\le d(x,j)+D\) 得第一式。求 translations 时每个 \(x\) 计数 \(v\) 次；
far 条件给 \(d(x,j)>q\)，一半指数支付 \(q\)、另一半支付 radial sum，即得第二式。
完整 Pf 从未删去。

(22) 给出可直接检查的远项。必须共同选择 \(q,l,\omega\) 并检查 (18)，不能固定 \(q\) 后只增大块径并假定远项不变。需要改进的是 (20) 对**单个** exterior cell 扰动的层响应：例如沿边界局域化的完整 \(c_B(j;\omega)\) 估计，再与 (22) 一起使总和小于 \(v\)。现有 core-TV 常数尚未提供这种切向局域化。

## 7. 补事件的原 connected integrand 仍缺什么

沿用前项的原法则、全局中心化
\(A_y=F_{y,n}-E_\mu F_{y,n}\) 和坏连接事件 \(C_{yz}\)，
\[
 \operatorname{Cov}_\mu(F_{y,n},F_{z,n'})
 =E_\mu[A_yA_z1_{C_{yz}}]+E_\mu[A_yA_z1_{C_{yz}^c}].       \tag{23}
\]
前项已支付第一项。本次还未验证原模型的 (18)，因此未控制第二项。需要的是有符号/复数 connected response，不能以不随距离减小的 absolute product moment 替代。

还有一个具体的条件支撑问题：(10) 对任意**共同**内部 measurable restriction 仍成立，只需相应分母正。但直接把 \(C_{yz}^c\) 放入条件核时，允许内部集合 \(E_w\) 可随 exterior 改变，密度比还含 \(1_{E_{w'}}/1_{E_w}\)。log-Pf 或 action 振幅不能单独支付这个变化。相同正密度分别在两个不同 singleton 上条件化，density 差分为零而 TV=1，便是精确负控制；这不是原事件必然达到 TV=1 的声明。

一条合法闭合路线是对未限制的原联合核证明 (18) 或另一完整 weighted normalized-response 定理，再以 (23) 扣除前项已支付的坏连接项。直接研究补事件的路线则必须显式计入支撑变化。两条均仍需新的实际近边界估计。

## 8. 精确有限验证、独立审稿与 Lean 状态

脚本 [verify_complement_response.py](verify_complement_response.py) 仅用标准库、整数和 Fraction。实际命令：

~~~text
python -I -B outputs/verify_complement_response.py
~~~

主上下文和独立审稿上下文分别执行，均 exit 0：

~~~text
normalized_tilt ordinary sharp: 50 33
pfaffian_derivative fixtures: 25
full_pfaffian kernels rows detailed_balance remote_tilts: 64 768 4
core_only_invariance_defect_TV: 57026869453545595314/317590918823089290259
geometry 4d_shell periodic_tail: 98 96
exterior_dependent_support: 1
~~~

具体范围：

1. 50 个有理 tilt、33 个达到等号的两点分布，不用浮点 log/tanh 代替精确比较。
2. 25 个 \(4\times4\) skew 矩阵，精确核对 \(\operatorname{Pf}^2=\det\)、一阶和 mixed 二阶 log-Pf trace，包括 \(1/2\)。
3. 四 cell \(z_i\in\{0,1\}\) fixture：
\(H_{ii}=5+z_i,\ H_{i,i+1}=H_{i+1,i}=-1\)，
\(\mathcal A=\begin{pmatrix}0&H\\-H^T&0\end{pmatrix}\)，完整 \(\operatorname{Pf}(\mathcal A)=\det H>0\)。
正权重是 \(\det H\prod_{i=0}^2(3\,1_{z_i=z_{i+1}}+1_{z_i\ne z_{i+1}})\)。
检查三种 heat bath 及一个重叠组合的原分母不变性、detailed balance、组合不交换且不等于 union 更新，以及 core-only 错误更新的上述非零 TV defect。
4. 同一 full Pf fixture 中，远 exterior effect 非零；精确检查 normalized tilt，拒绝将 Pf 当作有限-range 因子。
5. 98 个边长的四维层成本恒等式、96 个 1D–4D periodic tail 控制和一个 exterior-dependent support 负控制。

这些有限检查不计算原四维 \(SU(2)\) gauge 积分，也不证明 analytic uniformity；体积一致性来自本文的解析估计。独立 AI 审稿见 [far_complement_native_review.md](far_complement_native_review.md)，不是外部人类审稿。

检查 PATH 未发现 lean、lake、elan 命令，默认 .elan/bin 也无工具链。本次未安装工具链、未编译 Lean、未把辅助代数当作解析形式化：**Lean 未验证**。

本次交付闭合了实际单步响应 (9)、远 Pf tail (12)/(22)、重叠不变性 (13)、完整 core coupling (15)–(16)，并证明了条件收缩判据 (18)。尚未闭合该判据对原法则的近边界输入，亦未获得任意 \(r\gg\beta\) 的原补事件质量 covariance。C15 状态与分数不变。

