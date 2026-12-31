# C15 实际下一层 pin 与扭曲零点

最后核对：2026-12-02。任务为 Issue #138 / cliff40-04，Wilson–Majorana 路线、C15。Human operator 为 Renko6626；主研究为本次 OpenAI Codex，另有两名独立 Codex Sol agent 分别审查真实几何及数学范围。本文是解析证明与原始来源核对，不是整个理论的 Lean 形式化。数学输入固定为 PR #274 的 `c314346715d8feaee109cced66676fe5bbecacf8`；执行期间 PR 已继续推进，本文未混用后续改动。只产生本地产物，无 GitHub 写入、push 或评分更改。

**结论：已知未加 pin 的扭曲零点，能被实际下一层 $L'=3$ pin 消除，并且在固定几何、充分大 $\beta$ 下得到全空间的正实部下界。** 在那个实际八维常数子空间上，pin 恰为 $I_8$，零特征向量被精确提升到特征值 1。整个当前保留空间，包括其正交补，满足

\[
 \operatorname{Re}\bigl[D_{\rm out}(V,m_*)+Q'(V)^TQ'(V)\bigr]
 \succeq\frac1{648}I,
 \qquad\bigl\|[D_{\rm out}(V,m_*)+Q'^TQ']^{-1}\bigr\|\le648.
 \tag{A}
\]

该结论是已有 **all-flat actual admission** 与新扭曲 crossing 的兼容性推论。已有 all-flat admission 的来源是 [actual_local_rms_bridge §7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4839f6c9cc57e21d0992fafc54f5c765ddc9d18/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L177-L216)，本文没有把它重新宣称为新定理。一般 curved/rough $V$ 上统一于 $\beta$ 的下一层 signed gap，仍未解决；本结果也没有构造该一般命题的反例。

## 1 实际对象和量词

从原始 bare Wilson–Majorana 模型、零 incoming interaction $W=0$ 出发，完成一个真实 elementary $L=3$ gauge stage，保留此前积分产生的全部高阶费米相互作用和原始物理源。接下来只取真实 elementary $L'=3$ fermion pin。固定原始 patch order $J$、正 penalty $p>0$、合法 Branches receipt；Wilson 和 noise 使用同一个 $\beta$，noise strength 为 $t=\beta p$。所有环面遵守原始整数可整除条件、AP 约定、even terminal checkerboard、非退化邻块和 nonwrapping patch margins。

当前场空间为 $\mathcal H_c=\mathbb C^{\Lambda_c}\otimes\mathbb C^3\otimes\mathbb C^4$。所有范数为原始 site/color/spin Hilbert 范数，

\[
 \gamma=\frac1{108},\qquad |m|\le\frac1{2592}
\]

这是来源已证明的原始共同 bare interval。若具体使用的 stage 另有更严格的 mass admission，本文估计只在交集上适用；把下文 crossing 应用于该 stage 时，须另外确认其包含 crossing。不能从趋零性推出任意随 β 收缩的 admission 最终包含它。

固定真实 $V,m$ 后，令 $Q_U$ 为上一层真实 shortest-path average，

\[
 M_U(m)=D_W(m,U)+Q_U^TQ_U,\qquad
 G_U(m)=3\bigl(I-Q_UM_U(m)^{-1}Q_U^T\bigr).
 \tag{1}
\]

真实条件律保留全体 Haar 变量和原始标签 $k$：

\[
 d\nu_{V,m}(U,k)=\frac{e^{-\beta S_W(U)}f_m(U)
   \operatorname{likelihood}(U,k)
   \operatorname{noise}_{\beta}(\operatorname{prediction}(U,k),V)}{Z_V(m)}\,dU,
 \quad
 f_m(U)=3^{-6N_c}\frac{\operatorname{Pf}(C_fM_U(m))}{\operatorname{Pf}(C_f)}.
 \tag{2}
\]

在上述真实质量范围内，直接 bare pin estimate 给出 $\operatorname{Re}M_U(m)\succeq\gamma I$，在 $m=0$ 给出 $2\gamma I$。原 charge/quaternionic reality 保证 Pfaffian ratio 为实；严格 accretive homotopy $(1-s)I+sM_U(m)$ 的 Pfaffian 不过零，并从 (+1) 出发。因此 $f_m>0$、$Z_V(m)>0$。这里使用的是带原定向符号的原始模型；正性是这个特定质量区间内的证明结果，没有取 Pfaffian 绝对值。

真实 body-normalized 输出在零外部源下为 $\mathbb E_{\nu_{V,m}}\exp[-\chi^TC_cG_U\chi/2]$。其首个非恒定项为二次，故负对数的精确二次系数为

\[
 D_{\rm out}(V,m)=\mathbb E_{\nu_{V,m}}G_U(m).
 \tag{3}
\]

所有原始源、mixed legs、pure-source contacts、Ward/current insertions 和高阶 connected 系数都仍属于同一个完整 Berezin push。式 (3) 只提取其零源 retained quadratic，并未把完整输出当成 Gaussian。来源为 [signed_mass_composed_window](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/cliff40_20261126/04/renko_november_generated_admission/signed_mass_composed_window.md) 与 [actual_local_rms_bridge §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4839f6c9cc57e21d0992fafc54f5c765ddc9d18/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L9-L21)。

## 2 真实下一层 pin 的公式

当前粗格上的 signed adjoint transport 为 $W'_e=s'_e\operatorname{Ad}(V_e)$。对中心块 $B'(Y)=3Y+\{-1,0,1\}^4$，

\[
 (Q'v)(Y)=\frac19\sum_{x\in B'(Y)}\Pi'(Y\leftarrow x)v(x),
\]

其中 $\Pi'$ 是原始所有 shortest oriented paths 的平均，包括 AP 符号。$Q'$ 实、spin-trivial，故 $Q'^T=Q'^*$。原始物理 kernel 为

\[
 3^{-6N_{\rm next}}
 \exp\!\left[-\frac32
 (\kappa-Q'\chi/\sqrt3)^TC_{\rm next}
 (\kappa-Q'\chi/\sqrt3)\right].
\]

展开 $\chi\chi$ 项，加入当前 quadratic 的量恰为

\[
 P'(V)=Q'(V)^TQ'(V), \tag{4}
\]

系数为一。原始物理 dilation 的 $\sqrt3$ 和 kernel 前系数 3 相消。这里的 fermion $Q'$ 不依赖 gauge tag；gauge prediction、frame 选择和真实 tag likelihood 仍完整存在于 (2)，不是独立重抽的标签。

若把整个 $L'=3^j$ gauge stage 先合成，其 pin 是 $L'^{-1}Q_{L'}^Tc_{L'}^{-1}Q_{L'}$，不能一般写成 raw $Q_{L'}^TQ_{L'}$。本文只取 elementary $L'=3$。来源：[physical composition and normalization (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/october_route_20261125/w2_fermion_block/composition_and_normalization.md#L15-L33)；[actual $Q$, §§1.2–1.4 and Q1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/october_recovery_20261125/15_majorana_block.md#L25-L103)。

## 3 八维常数块上的精确作用

取真实平坦 target：所有空间 links 和非切口时间 links 为 $I$，时间切口 $t=n_t-1$ 上 $V_0=i\sigma_3$，并将当前 AP seam 放在同一切口。令

\[
 E=\operatorname{span}_{\mathbb C}\{e_1,e_2\},\qquad
 \mathcal C=\{v(x)=a:\ a\in E\otimes\mathbb C^4\},\qquad\dim\mathcal C=8.
\]

切口上

\[
 \operatorname{Ad}(i\sigma_3)=\operatorname{diag}(-1,-1,1),\qquad
 W'=(-1)\operatorname{Ad}(i\sigma_3)=\operatorname{diag}(1,1,-1).
\]

因此 **每条** signed link 在 $E$ 上都是恒等。每条实际 $Q'$ 路径都把 $a\in E\otimes\mathbb C^4$ 原样运回 root。块有 81 个 sites，于是

\[
 Q'v=9a,\qquad Q'^T(9a)=a,\qquad P'|_{\mathcal C}=I_8. \tag{5}
\]

这同时验证归一化：当前 sites 数是下一层的 81 倍，故 $Q'$ 在归一化常数向量之间为 isometry。切口可以穿过下一层块内部；signed transport 的相消仍逐 link 成立。

由于 $P'$ 自伴且 $P'\mathcal C=\mathcal C$，对 $w\perp\mathcal C$、$v\in\mathcal C$，有 $\langle v,P'w\rangle=\langle P'v,w\rangle=0$。所以 $\mathcal C\oplus\mathcal C^\perp$ 约化 $P'$。[原扭曲零点证明](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/cliff40_20261126/04/renko_november_generated_admission/signed_mass_twisted_zero.md) 已证明同一分解约化完整 integrated $D_{\rm out}$，且其 $\mathcal C$ 限制 Hermitian。因此若

\[
 v_*\in\mathcal C\setminus\{0\},\qquad D_{\rm out}(V,m_*)v_*=0,
\]

则精确有

\[
 [D_{\rm out}(V,m_*)+P']v_*=v_* . \tag{6}
\]

平坦 target 上 $P'$ 是块内 transported-constant projection，秩为 $12N_{\rm next}$。其正交补仍有大量 block-zero-sum 向量处在 $\ker P'$；式 (6) 本身不能控制全空间，所以下节单独证明全空间下界。

若按实际先前 frames 或 AP relocation 改变基底，写当前变换 $F(x)=z(x)\operatorname{Ad}(g(x))$，下一层 root 变换为 $F_{\rm next}$。实际 covariance 是

\[
 Q'_{\rm new}=F_{\rm next}Q'_{\rm old}F^T,\quad
 P'_{\rm new}=FP'_{\rm old}F^T,\quad
 \mathcal C_{\rm new}=F\mathcal C_{\rm old}.
\]

因此 (5)–(6) 随完整物理字典一起变换。不能改变 frame 后仍把“逐 site 字面常数”作为同一物理子空间。原 October 的 coordinate covariance 对真实 Choices 作 permutation；periodic gauge covariance 对同一个 tag 逐项成立：[Covariant.lean:13–67](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Covariant.lean#L13-L67)。

## 4 全空间下界的解析证明

### 4.1 原始 rooted reference 和零质量 coercivity

使用原始 cell forest 固定 embedded roots；在 rooted slice 中构造 $U^\#(V)$：cell 内 links 为 $I$，跨 face links 为实际 $V_b$。细格 AP seam 放在匹配的 cell boundary。记其真实平均 $Q_0$，则 $Q_0Q_0^T=I$，

\[
 M_\#(m)=D_W(m,U^\#)+Q_0^TQ_0,\qquad
 D_\#(V,m)=3(I-Q_0M_\#(m)^{-1}Q_0^T).
\]

它只是比较对象，(2) 中没有把随机 $U$ 换成 $U^\#$。下述 reference estimate 对任意 compact $V$ 都成立。

在 $m=0$，对任意 $v\in\mathcal H_c$ 令 $u=M_\#(0)^{-1}Q_0^Tv$、$a=Q_0u$、$d=v-a$，并定义

\[
 E_f(u)=\sum_{\mu}\|(T_{\mu,\#}-1)u\|^2,\qquad
 E_c(v)=\sum_\mu\|(T_{\mu,V}-1)v\|^2.
\]

Wilson 实部恒等式直接给出

\[
 \operatorname{Re}\langle v,D_\#(V,0)v\rangle
  =3\left(\|d\|^2+\frac12E_f(u)\right). \tag{7}
\]

相邻 cell 中对应细格 sites 由长度 $L=3$ 的直路径连接，transport 恰为实际 $V_b$，包含匹配 AP sign。对 $Q_0$ 的 81 项和作 Cauchy–Schwarz，再 telescope 直路径；求和时每条同方向细边出现恰好 $L$ 次。因此 $E_c(a)\le L^2E_f(u)$。又 $E_c(d)\le16\|d\|^2$，所以

\[
 E_c(v)\le32\|d\|^2+2L^2E_f(u)
 \le4L^2\left(\|d\|^2+\frac12E_f(u)\right),
\]

最后一步用 $L=3$。结合 (7)，$\operatorname{Re}\langle v,D_\#(V,0)v\rangle\ge E_c(v)/(4L)$。下一层真实 shortest-path Poincaré inequality 是

\[
 \|v\|^2\le\|Q'v\|^2+C'E_c(v),\qquad
 C'=\frac{3^3(3^2-1)}8=27.
\]

因此对整个空间，

\[
 \operatorname{Re}[D_\#(V,0)+P']\succeq
 \frac1{4LC'}I=\frac1{324}I. \tag{8}
\]

这复述并逐常数核对了 [coarse_lift_reference §5:92–134](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4839f6c9cc57e21d0992fafc54f5c765ddc9d18/n1/research/cliff40_20261126/09/coarse_lift_reference.md#L92-L134)。没有使用 Fourier 截断，也没有只在 $\mathcal C$ 上测试。

### 4.2 有符号质量代价

在相同 reference 和质量范围内，$\|M_\#(m)^{-1}\|\le1/\gamma$、$\|M_\#(0)^{-1}\|\le1/(2\gamma)$。用 resolvent identity 以及 $\|Q_0\|=1$，

\[
 \|D_\#(V,m)-D_\#(V,0)\|
 \le\frac{3|m|}{2\gamma^2}=17496|m|. \tag{9}
\]

这里没有改变真实 posterior 的质量。

### 4.3 同一真实 posterior 下的 RMS 比较

在原 root-fixed forest slice 定义 $\epsilon_X$：cell $X$ 所有 incident oriented adjoint links 相对 $U^\#$ 的最大 operator-norm 差，包括反向 links。令

\[
 \sigma(V,m)^2=\sup_X\mathbb E_{\nu_{V,m}}\epsilon_X^2,\qquad\ell=4.
\]

路径长度最多 $ell$，telescoping、块内归一化和八个 Wilson hopping terms 给出，对 deterministic $u,w$，

\[
 (\mathbb E\|\Delta Q u\|^2)^{1/2}\le\ell\sigma\|u\|,
 \quad(\mathbb E\|\Delta Q^Tw\|^2)^{1/2}\le\ell\sigma\|w\|,
 \quad(\mathbb E\|\Delta M u\|^2)^{1/2}\le(8+2\ell)\sigma\|u\|.
\]

后一个估计中的 Gram 差按 $Q_U^T\Delta Q+\Delta Q^TQ_0$ 展开；不假定非平坦 $Q_U$ 是 coisometry。

令 $R_U=M_U(m)^{-1}$、$R_\#=M_\#(m)^{-1}$，则精确有

\[
 Q_UR_UQ_U^T-Q_0R_\#Q_0^T
 =\Delta QR_UQ_U^T+Q_0R_U\Delta Q^T
    -Q_0R_U\Delta M R_\#Q_0^T. \tag{10}
\]

固定 deterministic 左右单位测试向量。首项把 $\Delta Q^T$ 移到左测试向量；第二项作用在右测试向量；第三项的 $R_\#Q_0^Tw$ 是 deterministic。其余随机 inverse 只支付逐点 $1/\gamma$。先作真实期望，再对左右测试向量取 supremum，得到

\[
 \|D_{\rm out}(V,m)-D_\#(V,m)\|
 \le C_{\rm RMS}\sigma(V,m),\qquad
 C_{\rm RMS}=3\left[\frac8\gamma+\frac{16}{\gamma^2}\right]=562464.
 \tag{11}
\]

没有使用对相关随机 $u$ 的错误 RMS 不等式，也没有把 $\mathbb E\sup_X$ 换成 $\sup_X\mathbb E$。来源：[actual_local_rms_bridge:23–59](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4839f6c9cc57e21d0992fafc54f5c765ddc9d18/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L23-L59)。

### 4.4 平坦 target 上的真实固定目标估计

沿用 [同源 §7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e4839f6c9cc57e21d0992fafc54f5c765ddc9d18/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L177-L216) 的全部常数，令 $L=3$、$\beta\ge1$，

\[
\begin{aligned}
 R&=(J+4)L,& D_0&=(8R+1)^2,& C_F&=\max(2,\operatorname{alignCost}(P)),\\
 R_{\rm loc}&=(J+6)L+2,&N_P&=6(2R_{\rm loc}+3)^4,\\
 A&=(2L^4-1+L)D_0+32R(C_F+1)D_0,\\
 C_{\rm pin}&=L+128RD_0(C_F+1),& K_{\rm pin}&=48+2pC_{\rm pin}^2/L^4,\\
 \bar E_\beta&=\frac2\beta\left[6\log(10/\gamma)+K_{\rm pin}
                        +4\log24+6\log\beta\right],\\
 S(\beta)&=\min\left(2,2\left[A\sqrt{2N_PL^4\bar E_\beta}
                       +\sqrt{16L^4\bar E_\beta/p}\right]\right).
\end{aligned} \tag{12}
\]

对每个平坦 $V$，在同一实际 signed-mass posterior 下，

\[
 \sigma(V,m)\le S(\beta)=O_{J,p}\!\left(\sqrt{\log\beta/\beta}\right).
 \tag{13}
\]

证明所用关键量为真实 $S_V=S_W+p\sum_b\operatorname{price}(V_bP_b^{-1})$。在 $U^\#(V)$ 周围取原 product Haar balls，所有原 tag 的 predictor mismatch 同时受 (12) 的 $C_{\rm pin}\beta^{-1/2}$ 控制。实际 tag likelihood 对所有 tags 求和等于一；原 Pfaffian 上下界给出 partition-ratio 下界。比较 $\beta$ 与 $\beta/2$ 时保持同一个 (m,J,p)、kernel 和 tag rule，Jensen 得到 $\mathbb E_{\nu_{V,m}}S_V/N_f\le\bar E_\beta$。

平坦 SU(2) torus target 可由 periodic gauge 变成 constant commuting links。真实 signed coarse translations 和 Choices permutation 因此控制每个固定 face/pin 的矩；其局部最大值平方由有限项平方和控制，得到 (13)。所以这里控制的是每个固定 $V$ 的条件律，且在所有合法 periods、平坦 holonomies 和上述 masses 上统一；不是先对 coarse-body marginal 平均的结论。实际历史仍对所有 rough 和 smooth fine fields 积分。

### 4.5 合并以及质量零点

从 (8)、(9)、(11) 得到对任意真实 compact $V$ 的比较不等式

\[
 \operatorname{Re}[D_{\rm out}(V,m)+P']
 \succeq\left[\frac1{324}-562464\,\sigma(V,m)-17496|m|\right]I.
 \tag{14}
\]

对 all-flat target，(13) 使它成为无需额外假设的实际估计

\[
 \operatorname{Re}[D_{\rm out}(V,m)+P']
 \succeq\left[\frac1{324}-562464S(\beta)-17496|m|\right]I.
 \tag{15}
\]

原扭曲 crossing 定理给出每个兼容 torus 上的实际 $m_*=-x_*$，其中

\[
 0<r_1(\beta)<x_*<x_+(\beta)=32B S(\beta)^2,\quad
 K=(9+3\ell)/\gamma=2268,
 \quad B=(\ell+K)^2+(2+4K)^2/2=46330722.
\]

采用它的原端点条件

\[
 x_+(\beta)\le\min\left(1/2592,\gamma,1/(32B)\right)
\]

在本文指定的原始共同 bare interval 内，再要求

\[
 562464S(\beta)+17496x_+(\beta)\le\frac1{648}. \tag{16}
\]

因 $S(\beta)\to0$、$x_+(\beta)\to0$，固定 $J,p$ 时存在满足上述固定 bare interval、原 crossing 端点条件及 (16) 的 $\beta_0$，且 $\beta_0$ 不依赖 torus 的体积或 crossing 位置。对所有 $\beta\ge\beta_0$，(15) 得到式 (A)。由 Cauchy–Schwarz，$\|Mv\|\ge\operatorname{Re}\langle v,Mv\rangle/\|v\|\ge\|v\|/648$，所以有限维 $M=D_{\rm out}+P'$ 可逆且逆范数不超过 648。charge matrix 为 unitary，因此同一个界也适用于 $C_cM$ 的逆范数。若另有更严格 admission，需假设 $[-x_+(\beta),0]$ 包含于它；对于固定正半径的 admission，趋零性保证最终包含，对于任意 β-dependent admission 则没有此自动推论。

这也展示一个固定的 all-flat signed neighborhood：若

\[
 S(\beta)\le\frac1{728953344},\qquad
 |m|\le\frac1{22674816},
\]

则 (15) 的两个损耗各不超过 $1/1296$，全空间 gap 至少 $1/648$，仍取交原有 admission。常数极保守，目的只是给出可检查且与体积无关的充分条件。

## 5 一般目标与后续 calendar 的准确范围

| 范围 | 当前可严格支持的结论 |
|---|---|
| 一个真实 gauge stage，任意 real compact $V$，固定 $\beta$ | `signed_mass_composed_window` 给出 $\operatorname{Re}D_{\rm out}(V,-x)\succeq[(1-x/g)h-2Lx]I$。在 $x\le r_1=h/(4L+2h/g)$ 内至少 (h/2)；真实 $P'\succeq0$ 保留这个 gap。其 signed window 随 $\beta$ 收缩。 |
| 上一 stage 为 elementary $L=3$，任意平坦 $V$，固定几何、充分大 $\beta$ | (15)–(16) 给出体积统一的 $1/648$，包含已知扭曲 $m_*$，控制整个 $12N_c$ 空间。 |
| 任意 curved/rough $V$，期望同样的非收缩 signed interval 与统一于 $\beta$ 的 gap | 尚无证明或实际反例。式 (14) 精确指出这条比较路线需要控制的真实固定目标 moment；coarse-body joint average 不能替代它。 |
| 从 $m=0$ 开始的任意固定有限 composed calendar | 已有 [massless all-finite-calendar theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/cliff40_20261126/04/renko_november_generated_admission/massless_all_finite_calendar_orbit_gap_extension.md) 给出 all-real-$V$、体积统一的正 gap，常数依赖完整 calendar；加 $P'$ 不会降低它。本文没有把 elementary signed RMS bound 延拓到任意 incoming effective interaction 或深度。 |

已知 rough-target obstruction 否定的是“所有 $V$ 上统一趋于完美的局部 good-event 概率”这一充分路线，并不否定实际下一层 pin gap。尤其不能由 $P'$ 在 $\mathcal C^\perp$ 中有核推出 $D_{\rm out}+P'$ 有核；后者已在上述 flat 域被 (15) 排除。

November donor 的 [Bow.lean `Plan.ballad` 与 `passport`:19–33](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Flume/Bow.lean#L19-L33) 要求所有 Train、real momentum 和 axis 的 ranked real-part floor。本推论解决的是原 recipient 的一个实际有限 stage quadratic supplier，没有证明 recipient 满足 donor 的完整 Train、support 或 analytic hypotheses。PR #273 的 conditional inverse/locality/jet 结论保持其独立范围，本文未重复它。

完整 C15 仍要求同一个实际模型的每个输出参数、全部 generated interactions、完整源和 next-input 域同时受控；见 [frozen C15 acceptance:2748–2768](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b1ad828db63243a62941cc7416fe970710ffc654/n1/milestones/catalog.md#L2748-L2768)。本文不识别物理 critical trajectory，也不声称 broad #137 admission、all-depth closure 或 continuum/volume reconstruction。

## 6 本地验证和独立审查

执行 `python -I -B outputs/verify_next_pin.py`。脚本只使用标准库、整数和 `Fraction` 精确有理数，检查真实四维 centered $3^4$ block 的 $1/9$ 系数、thermal signed transports、$Q'Q'^T=I$、两个 transverse color 常数方向上的 pin=I（spin 为原 $I_4$ spectator）、非平凡 site frames 的 endpoint covariance，以及 $\mathcal C^\perp\cap\ker Q'$ 中的实际零和向量。删除 holonomy 的负控制确实破坏 constant pin=I；同时检查物理 pin normalization、balanced ratio-nine addresses 和 (8)–(16) 的精确常数。

使用 period-six finite geometry 仅检查上述原始局部代数恒等式；它未实例化 October 全部 patch margins。解析证明中的体积统一性来自 (7)–(16) 和原始 fixed-target Haar/Pfaffian 估计，不能由此有限检查替代。脚本没有用 finite rotation ensemble 代替物理 Haar posterior，也没有数值求出 $m_*$。

当前环境 PATH、标准 `~/.elan` 位置及 `G:/dev/tools` 中未找到可用 Lean/lake 安装，因此未宣称本次 Lean 编译。来源已有 Lean 支持性声明的执行记录，不能算作本次 replay。实际本地执行和输出保存在 `next_pin_verification.txt`。

两名独立内部 AI reviewer 分别检查了：真实 physical normalization、frames/tags/AP 和 $\mathcal C$ 上 pin 的作用；全空间参考能量、deterministic-vector RMS split、质量常数、$m_*$ 兼容性和范围。两者均接受上述窄结论，并要求明确它是已有 all-flat 结果的兼容性推论。两份完整审查原稿保存在本地 work；这不是 external human review 或整个 Haar 理论的形式验证。
