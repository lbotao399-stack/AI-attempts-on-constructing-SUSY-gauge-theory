# C15 有限源局部预算：独立数学审查

最后核对：2026-12-02。审查对象为 Issue #138 / PR #274，固定输入 `c64603920bde112039193f27b9392c11a34f9faa`。本文件由独立 Codex 子任务推导和审查；仅写本文件，GitHub 只读。它核对原始 bare elementary $L=3$、原 signed mass window、原 canonical source map 和原 $h,\rho$，没有改写物理模型。

**结论。** 原正 tagged law 本身足以证明：任意 compact real coarse center，包括显式非平坦中心，在有限个 coarse bonds 的明确复邻域中，实际归一化生成函数的任意有限 canonical/retained 窗口具有原半径、全部次数、全部接触项、全部固定阶 ordered jets 的显式预算。此结论不需要假设旧的 $R\ge A^2$ 共同支持预算，也不需要源 proof subradius。它是实际有限窗口 admission。它没有给出体积一致的全 retained coefficient norm 或 complete determining-support catalogue，不能冒称已验证旧的完整 source-lift 假设。

## 1. 核对的原始公式和正性

已读取本机 `centered_physical_source_reference.md` §1、`actual_frozen_chart_quadratic_tube.md` §§1–3，并使用只读 GitHub 在上述固定 SHA 核对：

- [W2 reality_and_complete_sources](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/october_route_20261125/w2_fermion_block/body_soul/reality_and_complete_sources.md)，(9)–(14)、(17)–(20)：accretive homotopy、物理 oriented Pfaffian 正性、完整源公式与符号。
- [W5 odd_ratio_and_complex_tube](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md)，(8)–(13)：所有 compact fine fields 上的实际 signed mass window。
- [W5 open_covariance_supplier](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c64603920bde112039193f27b9392c11a34f9faa/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md)，(11)、(28)：完整 quadratic exponent 与真实源行价格。
- [原 October Block.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean)，`prediction`、`likelihood`、`penaltyZ`、`noise`、`density`：target 只通过 $V_b\operatorname{prediction}_b^{-1}$ 进入 noise，tag likelihood 与 noise normalizers 保持原状。

令 $\gamma=2/[L^3(L^2-1)]$、$u=\gamma^{-1}$；在 $L=3$ 时 $\gamma=1/108$。原窗口 $|m|\le\gamma$ 给每个 compact real $U$ 上

\[
\operatorname{Re}M\ge\gamma I,\quad \|R\|\le u,
\quad M=D_W(m)+Q^TQ,\quad R=M^{-1},\quad \|Q\|\le1.
\]

由原 quaternionic reality 与 accretive homotopy，

\[
 f_m(U)=L^{-6V_c}\frac{\operatorname{Pf}(C_fM)}{\operatorname{Pf}(C_f)}>0.
\]

这是 fluctuation Gaussian 的 oriented ratio；不需要物理 $\operatorname{Pf}(C_fD_W)$ 正或非零。对任意 compact real $V_0$，原 tag likelihood 非负且保留全部概率质量，原 noise 严格正，所以完整标量积分 $Z_0>0$。令 $\mu_0$ 为该实际正概率测度。没有使用 empty flags、all-good chart 或局部 signed division。

在 $\Theta=(\eta,\chi)$ 的原顺序中，完整 quadratic matrix 是

\[
 S=\begin{pmatrix}T&H\\-H^T&K\end{pmatrix},\qquad
 T=-RC_f^{-1},\quad H=\sqrt L\,RQ^T,\quad
 K=-LC_c(I-QRQ^T).
\]

因此 $\frac12\Theta^TS\Theta$ 正好含原 $\eta\eta$ contact、正号 $\eta H\chi$、原 $\chi\chi$ direct term。$S$ 为 transpose-skew complex matrix；无需 Hermitian 或 normal。$C_f,C_c$ 是单位范数的原 signed-permutation charge matrices。

用原一组共同 root-fixed Haar 变量 $g$，$S^g=G_g^TSG_g$。$G_g$ 在 fine source slots 上正交，在 retained slots 上恒等。安全的旧常数

\[
 b=u+2\sqrt L\,u+L(1+u)
\]

给 $\|S^g\|\le b$。对任意有序的 $2r$ 个原坐标，principal compression 的 singular values 都不超过 $b$，故

\[
 |\operatorname{Pf}S^g_I|^2=|\det S^g_I|\le b^{2r}.
 \tag{1}
\]

共同 Haar 投影在实际 moment 内进行，随后才取 log。不能投影每个 factor 或投影未投影的 log。任意窗口只在这一共同投影之后提取；窗口即使不是完整颜色块，(1) 仍然成立。

## 2. 同一 actual law 的有限-bond 分母

令有限 coarse-bond 集为 $\mathcal K$，只在其中改变 target：

\[
 V_b=E_bV_{0,b},\qquad
 E_b=\exp(z_jX_{j,b})\cdots\exp(z_1X_{1,b}),\qquad
 t_b=\sum_i|z_i|\|X_{i,b}\|.
\]

各 $X_{i,b}$ 为固定 fundamental Lie generators，$t_b\le1$。保留顺序，重复 bond、重复方向均允许。写 $Q_b=V_{0,b}\operatorname{prediction}(U,k)_b^{-1}\in SU(2)$。原 noise ratio 精确等于

\[
 D_0(E)e^{\ell(E;U,k)},\qquad
 D_0(E)=\exp\left[\frac{\beta p}{2}\sum_b\operatorname{tr}(E_b-I)\right],
\]
\[
 \ell=\frac{\beta p}{2}\sum_b
       \operatorname{tr}((E_b-I)(Q_b-I)).
 \tag{2}
\]

$D_0$ 与 $U,k$ 无关且不为零，正好在实际 numerator/denominator 中消去。由于 $\|Q_b-I\|\le2$、$|\operatorname{tr}A|/2\le\|A\|$、$e^t-1\le2t$ 对 $0\le t\le1$，

\[
 |\ell|\le 4\beta p\sum_b t_b=:q.
\]

在 $q<\log2$ 时，实际 relative denominator

\[
 D(E)=\mathbb E_{\mu_0}e^\ell,
 \qquad |D(E)-1|\le e^q-1,
 \qquad |D(E)|\ge2-e^q>0.
 \tag{3}
\]

这里只复化 coarse target，积分里的 $U$ 和 $M(U)$ 一直为实 compact 输入。无需再假设 fine complex inverse gap。有限体积 compact 积分的统一有界性给参数 holomorphy；(3) 使 normalized coefficients holomorphic。

## 3. 原半径全有限窗口预算

设 $\mathcal W$ 包含 $n$ 个 tested canonical/retained coordinates；权重 $w_i$ 分别为原 $\rho_i,h_i$，$k=\lfloor n/2\rfloor$。在 (2)–(3) 的同一个原 law 上，实际窗口 polynomial 为

\[
 P_E=\pi_{\mathcal W}
 \frac{\mathbb E_{\mu_0,g}
      [e^\ell\exp(\Theta^TS^g\Theta/2)]}{D(E)},
 \qquad [1]P_E=1.
 \tag{4}
\]

设 $c(q)=e^q/(2-e^q)$、$A_w=\sum_{r=1}^k b^r e_{2r}(w)$。由 (1)，对每个 $|I|=2r>0$，

\[
 |[\Theta_I]P_E|\le c(q)b^r.
\]

定义范数时可以把每个 coefficient 的 complex-domain supremum 放在有限求和内，得到

\[
 \|P_E-1\|_{w;\sup E}\le c(q)A_w,
 \qquad
 \|\log P_E\|_{w;\sup E}
 \le\sum_{j=1}^k\frac{(c(q)A_w)^j}{j}.
 \tag{5}
\]

没有要求 $A_w<1$：log 在 degree $2k$ 截止。全部 saturation、mixed 和 contact coefficients 均保留。常数对窗口的位置和总体积一致，但明确依赖窗口大小和原权重。

### 更精确的 connected coefficient 预算

对 $n=2r$ 定义

\[
 C_n(c)=\sum_{\substack{\pi\text{ 为 }[n]\text{ 的 set partition}\\
                   |B|\text{ 为正偶数}\ (B\in\pi)}}
             (|\pi|-1)!c^{|\pi|}.
\]

实际 exterior log 展开对每个 unordered partition 有一个 shuffle sign。由于每个 block 为偶次数，$j!$ 个 block 顺序的符号一致；log 的 $1/j$ 留下 $(j-1)!$。所以

\[
 |[\Theta_I]\log P_E|\le b^r C_{2r}(c(q)),
 \qquad
 \sum_{r\ge1}C_{2r}(c)\frac{x^{2r}}{(2r)!}
 =-\log[1-c(\cosh x-1)].
 \tag{6}
\]

若 $q\le\log(3/2)$，则 $c(q)\le3$。有理 majorant

\[
 \cosh(1/2)-1
 \le\frac{1/8}{1-1/48}=\frac6{47}<\frac16
\]

给 $-\log[1-3(\cosh(1/2)-1)]\le\log(47/29)<1$。因所有 coefficient 非负，

\[
 C_{2r}(3)\le(2r)!4^r,
 \quad
 \|\log P_E\|_{w;\sup E}
 \le\sum_{r=1}^k b^r C_{2r}(3)e_{2r}(w)
 \le\sum_{r=1}^k(2r)!(4b)^r e_{2r}(w).
 \tag{7}
\]

此界避免 (5) 中允许重叠 source words 的多余收费。它仍是窗口大小相关的预算。

### 精确中心重标定

保持同一模型，选中心的完整实际 polynomial $P_0$ 作为有限窗口 reference。令 $L_E=\log P_E$，$\Delta L_E=L_E-L_0$。偶 nilpotent algebra 给精确恒等式 $P_E=e^{L_0}e^{\Delta L_E}$；这只是输出 reference 分解。

由 (4) 直接相减，利用 $|[\Theta_I]P_0|\le b^r$ 得

\[
 |[\Theta_I](P_E-P_0)|
 \le d(q)b^r,
 \qquad d(q)=\frac{2(e^q-1)}{2-e^q}.
 \tag{8}
\]

对每个有 $j$ blocks 的 partition，乘积 telescoping 给差 $j\,d\,c^{j-1}b^r$，故

\[
 |[\Theta_I]\Delta L_E|\le d(q)b^r C'_{2r}(c(q)),
 \qquad
 \sum_{r\ge1}C'_{2r}(c)\frac{x^{2r}}{(2r)!}
 =\frac{\cosh x-1}{1-c(\cosh x-1)}.
 \tag{9}
\]

在 $c=3,x=1/2$ 右侧至多 $6/29$，所以 $C'_{2r}(3)\le(6/29)(2r)!4^r$。这给实际原窗口下 $\Delta L_E=O(q)$ 的明确预算，无需把源半径变小。中心 reference 一般非 Gaussian，不能替换成其 quadratic truncation。

## 4. 全 retained 次数：能保留什么，不能免费得到什么

对每个固定有限体积，可以在 $\mathcal W$ 中放入全部 retained $\chi$；(4)–(9) 因而精确保留全部 retained 次数。然而相应 $e_{2r}(h,\rho)$ 随 retained slot 总数增长。不能称其为体积一致的全 retained 范数。

另有一个更有用的源插入形式。只保留有限 fine canonical slot 集 $T$，对 fixed $U,g$ 写

\[
 e^{\Theta^TS^g\Theta/2}
 =e^{E_\chi(U)}I_T(U,g),\qquad
 I_T=\exp\left(\tfrac12\eta_T^TT_T^g\eta_T
                        +\eta_T^TH_T^g\chi\right).
\]

令 $\lambda_i(U,g)=\sum_a|H^g_{ia}|h_a$。将每个 source 子集分为 internal source contact 的偶子集 $A$ 和剩余 mixed 行，得到

\[
 \|I_T\|_{h,\rho}
 \le\sum_{\substack{A\subset T\\|A|\text{ 偶}}}
       u^{|A|/2}\rho_A\prod_{i\in T\setminus A}(1+\rho_i\lambda_i)
 \le\prod_{i\in T}[1+\rho_i(\sqrt u+\lambda_i)].
 \tag{10}
\]

证明中的 mixed 行为奇 $\chi$ 线性形式；把其 $\eta$ 收到左边会产生固定符号 $(-1)^{j(j-1)/2}$，取绝对值后没有额外 $j!$。$\|T^g\|\le u$ 给 (10) 的内部 Pfaffian 界。

W5 (28) 已给 actual volume-independent row price。对于原 uniform retained radius $h$，令 $\alpha=\log(1+\gamma/16)$，可取

\[
 \sup_{U,g,i}\lambda_i
 \le\sqrt3\,\frac{24\sqrt L\,h}{\gamma}
       \left(\frac{1+e^{-\alpha}}{1-e^{-\alpha}}\right)^4.
 \tag{11}
\]

$\sqrt3$ 支付一行 root-fixed adjoint rotation 的 row $\ell^1$；若 $h$ 不等则用原 $h_{\max}$。这里仅使用现成行价格，不重新主张完整 posterior spatial decay。

因此有限 source 区域相对于保留的 $e^{E_\chi(U)}$，有随 $|T|$ 至多指数增长的显式原半径 insertion fee。实际公式仍是

\[
 P_E= D(E)^{-1}\mathbb E_{\mu_0,g}
      [e^\ell e^{E_\chi(U)}I_T(U,g)].
\]

$E_\chi(U)$ 依赖同一个随机 $U$，不能移到 $\mu_0$ 积分外；也不能把上述平均换成 retained 平均乘 source 平均。令 $k_\chi=L(1+u)$，一个可证但随体积增长的总界为

\[
 \|P_E\|\le c(q)
 \left(\sum_{r\ge0}k_\chi^r e_{2r}(h)\right)
 \prod_{i\in T}[1+\rho_i(\sqrt u+\lambda_*)].
 \tag{12}
\]

得到 volume-independent complete retained/source catalogue 仍需要原 connected chart 与支持预算。(10) 不能取消 (12) 中的 retained 费用。

## 5. Ordered gauge 和 Grassmann jets

取 $0<\tau<\min(1,\log2/(4\beta p))$。对固定 ordered profiles $X_1,\ldots,X_j$，设

\[
 a_i=\sum_{b\in\mathcal K}\|X_{i,b}\|.
\]

若 $a_i=0$，相应 jet 为零。其余方向取 Cauchy 半径 $r_i=\tau/(j a_i)$，则 $\sum_b t_b\le\tau$，且每个 $t_b<1$。定义原 ordered jet 为

\[
 \mathscr J_{\mathbf X}f(V_0)=
 \left.\partial_{z_1}\cdots\partial_{z_j}
 f(e^{z_jX_j}\cdots e^{z_1X_1}V_0)\right|_{z=0}.
\]

对上述任一 holomorphic coefficient-sup norm majorant $B$，

\[
 \|\mathscr J_{\mathbf X}f(V_0)\|_w
 \le (j/\tau)^j\left(\prod_i a_i\right)B.
 \tag{13}
\]

这是真正 ordered product，不对 noncommuting directions 对称化；每参数微分一次，因此没有额外 $j!$。半径 $\tau/2$ 的内域上可用 $(2j/\tau)^j$。用原 divided derivative norm 时才另外乘其指定的 $1/j!$。

固定 ordered left Grassmann derivative $\partial_I$ 的费用为 $w_I^{-1}$；重复坐标给零。对 $P_E$ 的非空 Grassmann derivative 可以使用 $P_E-1$ 的界。所有 operations 都作用在 (4) 的完整实际 moment 或其 log，mixed contacts 与 signs 保持原样。

若每个方向在 $\mathcal K$ 上满足 $\|X_i(b)\|\le t_i(1+d(b,o))^q$，则 $a_i\le t_i\sum_{b\in\mathcal K}(1+d(b,o))^q$。这是有限 perturbation support 的显式费用。它不提供远处 marks 的衰减，不应改写为已付款的 complete-support Hit norm。

## 6. 显式非平坦局部中心

在不会绕回的局部 patch 选一个 coarse site $x$。令

\[
 c=\frac{1-r^2}{1+r^2},\qquad s=\frac{2r}{1+r^2},\qquad
 V_0(x,1)=c+si,\quad V_0(x,2)=c+sj,
\]

其余 coarse links 均为 $I$，$0<r<1$。两个正 plaquettes 为

\[
 P_{12}(x)=(c+si)(c-sj),\qquad P_{23}(x)=c+sj.
\]

其 imaginary vectors 分别为 $(cs,-cs,-s^2)$ 和 $(0,s,0)$，叉积为 $(s^3,0,cs^2)$，模长 $s^2>0$。因此两个曲率向量确实不共线，中心非平坦。任意小 $r>0$ 都可取；plaquette price 至多 $s^2\le4r^2$，其 link 偏差也随 $r\to0$ 消失。

第 1–5 节在这个具体真实中心上无条件适用，前提仅为既定裸物理 block、原 signed mass window 与原合法 tagged kernel。它由直接正测度论证，不另假定该中心已获完整 E6 all-good source quote。原 October side-cutoff/geometry 的 admission 若为别的定理所需，仍须照原定义核对；本有限窗口结论没有借助或替代那份完整 chart receipt。

## 7. 审查判定与验证边界

**数学判定：通过上述范围内的 actual finite-window admission、实际同分母中心重标定、全次数 coefficient/cumulant majorant 与 ordered jets。** 式 (6) 的 even partition coefficient 和 EGF、式 (9) 的 perturbative derivative EGF 已单独推导，符号计数和 factorial 费用一致。

实际执行了独立的内存 Python 精确计算，exit 0，66 项断言通过：用整数递推 $N_{n,j}=\sum_{m\ge2,\ m\text{ 偶}}\binom{n-1}{m-1}N_{n-m,j-1}$ 生成 even-block partition counts，核对 degree 2 至 64 的 $C_n(3)\le n!2^n$ 和 $29C'_n(3)\le6n!2^n$；以 $r=1/16$ 的有理数核对非平坦例的 $c^2+s^2=1$ 与叉积平方范数 $s^4$。这些有限计算独立检查系数计数和显式几何例，不替代任意阶 EGF 证明或实际 Haar 积分。

必须在主文保留的限制：

1. 窗口只限定外部系数测试；integral 仍在完整原 lattice 上。背景外部变化一般会改变窗口 coefficients，因此 $\mathcal K$ 不是其全部 determining support。
2. 任意 compact real center 的此处 admission 指实际 normalized finite-window holomorphic algebra；不等同于 November `Pack` 或原 $R\ge A^2$ source/retained/support 预算。
3. 全 retained 次数可在每个有限体积精确保留，当前无条件 coefficient norm 随体积增长。有限 source insertion 的较好费用不消除该增长。
4. 本文覆盖 bare $W=0$ 与 canonical $F=I$。其他 gauge-dependent/nonlinear source dictionary 需要把其实际 insertion 留在原分子并支付原行、stencil、$1/g$ 等费用；incoming interacting $W$ 需要自己的正性和预算。
5. 本文没有运行 Lean，没有新的 Lean 编译或完整 C15 验收声明；也没有把上游 finite algebra checks 当作本次 replay。

## 8. 对主稿的最终独立复审

已逐式检查本任务 `actual_local_source_budget.md`：式 (17)–(26) 的 even-partition coefficient、$c_6=c+15c^2+30c^3$、两种 EGF、$d(q)\le8q$ 与完整窗口 $\tau_{\mathrm{cal}}$ 正确。式 (28)–(30) 的 half-tube Cauchy、ordered exponent 顺序、Grassmann contraction 以及重复坐标为零的规则均正确。上界 $k n!\max(1,2\sqrt b\,w_*)^n$ 正确，来源是 $(2r)!\binom n{2r}=n!/(n-2r)!$。

已独立确认主稿局部 patch 的几何陈述：两条 outgoing links 共影响 11 个 positive plaquettes，其中 10 个 scalar part 为 $c$、1 个为 $c^2$；总 trace-price 为 $10(1-c)+(1-c^2)\le24r^2$。对 $r\le1/16$，最大 fundamental chord 为 $\sqrt2s\le2\sqrt2r$；所选 $r\le t_H/8$ 给它小于 $t_H/2$。此局部阈值检查不替代主稿明确保留的完整 E6 acquisition。

主稿拟加入的全 retained 插入引理已审查通过：

\[
 \lambda_* =\sqrt3\,\frac{24\sqrt L\,h_{\max}}\gamma
                       \coth(\alpha/2)^4,
 \quad
 R_T=\prod_{i\in\text{all canonical slots over }T}
                   [1+\rho_i(\sqrt u+\lambda_*)],
\]
\[
 \|P_E\|_{h,\rho}
 \le c(q)R_T\,\mathbb E_{\nu_0}\|e^{E_\chi(U)}\|_h
 \le c(q)R_T\sum_{r\ge0}[L(1+u)]^r e_{2r}(h).
\]

当 $T$ 表示 fine sites 时，乘积遍历 $12|T|$ 个原 canonical slots。这个不等式精确保留全 $\chi$ 次数，并明确展示仍随体积增长的 retained fee；不得拆开同一 $U$ 下的 expectation。它与本审稿式 (10)–(12) 一致。

已实际只读执行主会话提供的 `python -I -B outputs/verify_local_source_budget.py`，exit 0，最终输出 `ALL CHECKS PASSED`。执行涵盖完整十二 $\eta$ 与 joint 四 $\eta$ 加四 $\chi$ rational-state fixtures 的全 saturation、Pfaffian coefficients、exp/log、同一 changed denominator、负控、even-partition EGF、全部 11 个实际 quaternion patch plaquettes，以及原 grade/cold inequalities。脚本没有评价 physical tagged Haar/posterior；主稿对这项有限验证的解释准确。

**最终判定：主稿的实际有限窗口结论、中心重标定、插入扩展与全阶有限-$\mathcal K$ jets 在标明范围内通过独立数学审查。** 没有发现需要修正的数学错误。该审查不验收未证明的 complete-support budget、完整 E6 L3 入口或 C15。
