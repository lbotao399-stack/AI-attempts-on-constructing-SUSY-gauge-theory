# 实际质量协方差的局部归约与规范轨道正交性

最后核对：2026-12-02。任务 Issue #138 / cliff40-04，冻结目标 C15，Wilson–Majorana 路线，PR #274。研究输入 `d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a`；读取时 PR head 与此相同。Issue human owner 为 Renko6626。本文由本任务的原生 OpenAI Codex 研究上下文推导；两个单独的 GPT-6.1 Sol 子代理分别核对 source 与数学。本文不把内部 AI 核对称作外部审稿或形式化证明。

## 结论与适用范围

目标为第一 bare $L=3$、$V=I$、$W=0$ 的**原始 tagged 条件律**中的

\[
 C_{yz}=\operatorname{Cov}_{\nu_I}(A_y,A_z),\qquad
 A_y=\tfrac12\operatorname{Tr}(P_yM^{-1}),\quad M=D_W+Q^TQ.
\]

得到两条严格的 actual-law 结论。

1. 将每个 $A_y$ 换成由**同一实际 $M$** 的有限幂构成的局部多项式，截断阶数随两点距离增长。原协方差与局部多项式协方差之差，其指数加权 root sum 为 $O(\log\beta/\beta)$，常数与体积无关，指数范围明确限于下文的 $\lambda<\kappa/8$。局部多项式仍在原 $\nu_I$ 中取协方差；没有新测度、好场条件化或 tag 重归一化。
2. $A_y$、$A_yA_z$ 和完整 commuting mass moment 都属于规范不变通道。历史包中所有非空、每个独立站点只标记一次的 star-score 乘积都与这些量正交。因此已有 mixed-star Bessel 不等式在这个通道给出零左侧，不能补上剩余空间求和。

**尚未证明完整 $\sup_y\sum_z w_{yz}|C_{yz}|=O(\log\beta/\beta)$，也未构造其实际反例。** 剩余量是下文 (12) 的、同一 posterior 中两个分离局部质量多项式的 connected covariance。第二条是针对所用供应者的严格非蕴涵范围说明，不是对目标定理的否定。本文不使用仍在审查的 `weighted_root_hull` 候选结果。

固定原阶段的 $J,L',p>0$，保留全部 eligible periods、原 AP thermal seam、同质量比较与 signed bare window

\[
 |m|\le\gamma=\frac{2}{L^3(L^2-1)}=\frac1{108},\quad u=\gamma^{-1}.
\]

质量可随 β 变化，但每次 entropy/resolvent 比较使用同一个质量。原有 canonical radii $\rho_i,h_i$ 不变；本文只抽取原质量源的指定 jets，其权重保留为原 $\tau_y$。后续 interacting $W$、一般 terminal $V$、changing calendar、完整 determining-gauge-read norm 和终端 signed physical denominator 不在本结论中。

## 1 原 law 与已核对的输入

在原 cell forest slice 上，保留每个原始 tag $k$、free-edge probability Haar、noise 的原 normalizers，

\[
 d\nu_V(U,k)=\frac{e^{-\beta S_W(U)} f(U)
       \operatorname{likelihood}(U,k)
       \operatorname{noise}_\beta(\operatorname{prediction}(U,k),V)}{Z(V)}\,dU,
 \qquad f(U)=L^{-6N_c}\frac{\operatorname{Pf}(C_fM_U)}{\operatorname{Pf}(C_f)}.
 \tag{1}
\]

$Z(V)$ 是分子在全 lattice、全 tag 上的积分，$f>0$ 在上述 bare window 成立。没有除以未 pin 的 physical fine Pfaffian。这个正 conditional body 与最终进行 retained Berezin 积分后的 signed physical partition 分开保留。原始 gauge law 的 tags 与 noise 见 [October `StepData.likelihood`, `noise`, `density`][block]；物理 Gaussian 的所有 prefactor 与 source contacts 见 [W5 原公式][gap] 和 [当前 same-law 定义][centered]。

写 $M_0=M_{U^\#(I)}$、$R=M^{-1}$、$R_0=M_0^{-1}$。这只是确定性比较矩阵，不替换积分 law。原 [gap 输入][gap] 的 (11)–(13) 给出所有 compact real $U$

\[
 \operatorname{Re}M\succeq\gamma I,\qquad \|M\|<10,\qquad \|R\|\le u.
 \tag{2}
\]

同样适用于 $M_0$。取 $\ell=2(L-1)=4$、$d=8+2\ell=16$。令 $\epsilon_X$ 为原 forest slice 中与 cell $X$ incident 的 adjoint-link 最大缺陷，定义

\[
 \sigma^2=\sup_X E_{\nu_I}\epsilon_X^2.
\]

真正的 fixed-flat conditional entropy 结果是 [PR #208 RMS bridge §7][rmsflat]，不是该文 §4 的 joint average。其界为

\[
 \begin{split}
 e_\beta&=\frac2\beta[6\log(10/\gamma)+K_{\rm pin}+4\log24+6\log\beta],\\
 \sigma&\le s_\beta:=\min\{2,2[A_{LJ}\sqrt{2N_PL^4e_\beta}
                      +\sqrt{16L^4e_\beta/p}]\}.
 \end{split} \tag{3}
\]

这些是固定阶段、体积一致的常数，故 $\sigma^2=O(\log\beta/\beta)$。同一来源的 deterministic-vector 估计给出

\[
 \|(M-M_0)v\|_{L^2(\nu_I;\ell^2)}\le d\sigma\|v\|
 \quad\text{对每个确定性 }v.
 \tag{4}
\]

不能将一个与 $M$ 相关的随机向量放进 (4)。以下所有展开都把 (4) 作用在确定性右端。原 $Q$ 的路径只在其 cell 内，Wilson hopping 只跨相邻 cells，所以 $M$ 在 cell metric 中传播距离至多一；每个矩阵元素的 determining reads 也包含实际的 within-cell $Q$ 路径。[对应的全路径传播声明][openwords]

## 2 每对位置的实际质量协方差

$P_y$ 投影到原 fine site $y$ 的全部 12 个 spin-colour components。由

\[
 R-R_0=-R(M-M_0)R_0
\]

及 (2)、(4)，对确定性 $v$，

\[
 \|(R-R_0)v\|_2\le d u^2\sigma\|v\|.
\]

将 $P_y$ 的十二个单位基向量分别代入再用三角不等式，设 $a=6du^2$，得到

\[
 \|A_y-A_y^0\|_2\le a\sigma,\qquad
 \|A_y-EA_y\|_2\le a\sigma,
 \qquad |C_{yz}|\le a^2\sigma^2.                 \tag{5}
\]

这里 Cov 是 bilinear covariance，不含复共轭；绝对 Cauchy–Schwarz 仍适用。中心化为 $L^2$ 正交投影，故去掉任意常数再中心化不会增大范数。这证明每对点的体积一致二阶小量，未产生距离因子。直接求和只能得到 $a^2\sigma^2\sum_z w_{yz}$。

## 3 保留二阶小量的局部截断定理

取

\[
 \alpha=\frac\gamma{100},\quad q=1-\frac{\gamma^2}{200},\quad
 T=I-\alpha M,\quad T_0=I-\alpha M_0,\quad \kappa=-\log q>0.
\]

此处 $q$ 是本文在 real compact domain 的收缩常数，不是原 physical source radius，也不替换 W5 复管所用的较弱收缩常数。对任意向量，用 (2) 得

\[
 \|Tv\|^2\le(1-2\alpha\gamma+100\alpha^2)\|v\|^2
 =(1-\gamma^2/100)\|v\|^2\le q^2\|v\|^2.
\]

故 $\|T\|,\|T_0\|\le q$，并有真实矩阵的 norm-convergent 展开

\[
 R=\alpha\sum_{k\ge0}T^k,\qquad
 R_n=\alpha\sum_{k=0}^{n}T^k,
 \qquad A_{y,n}=\tfrac12\operatorname{Tr}(P_yR_n).
 \tag{6}
\]

$A_{y,n}$ 是同一 $M(U)$ 的实际有限多项式。它读取 cell $\pi(y)$ 的 max-distance ball $B(\pi(y),n+1)$ 内全部必要 fine links，包括 $Q^TQ$ 的路径与 crossing-link endpoints。用矩阵乘积的中间索引逐项证明：每步最多走一个 cell，涉及的 $Q$ 路径不离开被访问 cell；增加一圈涵盖所有 endpoint reads。所有 term 都保留，AP seam signs 仍是原固定符号。这里无需新的 $B$ 分组、非绕行条件或日历选择，torus metric 和有限路径本身足够。

关键是对**已减去确定性参考的尾项**作 RMS，而非仅使用尾项的确定性范数。非交换 telescope 恒等式为

\[
 T^k-T_0^k=\sum_{j=0}^{k-1}T^j[-\alpha(M-M_0)]T_0^{k-1-j}.
 \tag{7}
\]

每个 $T_0^{k-1-j}v$ 都是确定性的。左边的随机 $T^j$ 只用逐配置范数 $q^j$，因此

\[
 \|(T^k-T_0^k)v\|_2\le k\alpha d\sigma q^{k-1}\|v\|.
\]

Minkowski 与可求和的几何级数允许对 $k>n$ 取极限。令

\[
 h_n=q^n[1+n(1-q)]\le1,
\]

则

\[
 \begin{split}
 \|[(R-R_n)-(R_0-R_{0,n})]v\|_2
 &\le\alpha^2d\sigma\sum_{k=n+1}^{\infty}kq^{k-1}\|v\|\\
 &=4du^2\sigma h_n\|v\|.                 \tag{8}
 \end{split}
\]

$h_0=1$，且 $h_n-h_{n+1}=(n+1)(1-q)^2q^n\ge0$。跟 (5) 一样取十二个 trace entries，再中心化掉确定性尾项，得到

\[
 \|\mathring A_y-\mathring A_{y,n}\|_2\le4a\sigma h_n,
 \qquad\|\mathring A_{y,n}\|_2\le a\sigma+4a\sigma h_n.
\]

圆圈表示减去**原 law 下**的均值。没有使用 $E\|R-R_0\|$，也没有将随机向量当作 (4) 的确定性向量。对任意 $y,z,n\ge0$，分别分解两个中心化因子，得

\[
 \boxed{
 |C_{yz}-\operatorname{Cov}_{\nu_I}(A_{y,n},A_{z,n})|
 \le a^2\sigma^2(8h_n+16h_n^2)
 \le24a^2\sigma^2h_n.}
 \tag{9}
\]

这是对真实 covariance 的定理，不要求 conditional independence 或 clustering。小量 $\sigma^2$ 来自两端中心化 RMS，而尾指数来自实际 fluctuation matrix 的 finite-range contraction。

## 4 远距 root sum 的精确剩余量

令 $r=d_\infty(\pi(y),\pi(z))$ 为 coarse-cell periodic max-distance，并取

\[
 n(r)=\max\{0,\lfloor r/4\rfloor-1\},\qquad
 C^{\rm loc}_{yz}=\operatorname{Cov}_{\nu_I}
       (A_{y,n(r)},A_{z,n(r)}).
 \tag{10}
\]

对 $r\ge4$，两个完整 cell read balls 半径 $n(r)+1\le r/4$，距离至少 $r/2$。当 $n=0$ 时 $A_{y,0}=6\alpha$ 为常数，local covariance 还精确等于零。**读集分离不使它们在 $\nu_I$ 下独立。**

因 $1-q\le\kappa$、$1+x\le2e^{x/2}$ 对 $x\ge0$ 成立，以及 $n(r)\ge r/4-2$，

\[
 h_{n(r)}\le2e^{-\kappa n(r)/2}
      \le2e^{\kappa}e^{-\kappa r/8}.
\]

将每 cell 的 $L^4$ 个 fine sites 保留，使用 torus 上的 shell 上界 $(2r+1)^4$，对任意 $p_0\ge0$、$0\le\lambda<\kappa/8$，得到

\[
 \boxed{
 \sup_y\sum_z e^{\lambda r}(1+r)^{p_0}
       |C_{yz}-C^{\rm loc}_{yz}|
 \le K_{\lambda,p_0}\sigma^2,}
 \tag{11}
\]

\[
 K_{\lambda,p_0}=48e^\kappa a^2L^4
       \sum_{r=0}^{\infty}(2r+1)^4(1+r)^{p_0}
                    e^{-(\kappa/8-\lambda)r}<\infty.
\]

此常数很大，所保证的指数很小，但它是明确的、固定-stage、对全部 eligible periods 的体积一致常数。若原目标已经规定一个不满足 $\lambda<\kappa/8$ 的指数，本结果不控制那个既定范数，不能通过改小原权重宣称完成。没有把这里的常数解释成日历可接纳性。

因此完整 root norm 与

\[
 \boxed{\mathcal S_{\lambda,p_0}(\beta)
 =\sup_y\sum_z e^{\lambda r}(1+r)^{p_0}
   |\operatorname{Cov}_{\nu_I}
       (A_{y,n(r)},A_{z,n(r)})|}
 \tag{12}
\]

之间的差至多为 $K_{\lambda,p_0}\sigma^2$。这来自逐项 $\big||C|-|C^{\rm loc}|\big|\le|C-C^{\rm loc}|$ 再对 root 取 supremum，两个方向都成立。特别地，目标 $O(\sigma^2)$ 与同阶 (12) 等价，常数相差显式余项费用。本文没有估计出 (12)。由于 $n(r)$ 随 pair 改变，$C^{\rm loc}$ 是用于绝对 root norm 比较的数组，不声称它是某个单一固定随机向量的 covariance matrix。

原 mass radii 只需乘回：所有公式先逐项乘 $\tau_y\tau_z$。若原固定阶段给 $\tau_y\le\tau_*<\infty$，(11) 的右边乘 $\tau_*^2$；若无此统一上界，保留逐点加权 shell 和，不改变 radii 来取得结论。对于 Taylor coefficient 而非 Hessian，$y=z$ 的 coefficient 是 Hessian 的一半；该碰撞 factorial 必须原样保留。

(11) 是固定 $V=I$ 的 source-position root bound。它未提供把积分后系数分解为 terminal $V$ 的 `LocalOn` 函数，也未支付所有 gauge determining reads 的 November `Crop`/`Pack` 费用。fine-field 局部读集经过 conditional integration 后不能直接当作 terminal 读集。[November 原定义][token]

## 5 规范轨道分数对该通道的精确正交性

先在未切片的原积分中证明，再用 root-fixed invariant integration 返回 (1)。设 $g$ 为 retained site gauge，按 actual calendar 提升到 fine gauge $O_g$。原 covariance 给

\[
 M(gU)=O_gM(U)O_g^{-1},\qquad
 P_yO_g=O_gP_y.
\]

因此 $A_y(gU)=A_y(U)$，$A_{y,n}$、$A_yA_z$ 也不变。原 likelihood 在同一 tag 下不变，prediction 按端点变换，pre-terminal-noise measure 不变。实际 change of variables 导出，对任何有界 invariant payoff $F$，

\[
 E_{\nu_{g\cdot V}}F=E_{\nu_V}F.                \tag{13}
\]

这里没有声称固定 $V$ 的 posterior 在只改变 $U$ 时不变。必须先同时改变 target，随后作上述 change of variables。signed bare window 用 (2) 的正 body 重新证明此步骤，不把任意 finite-history $m\ge0$ 定理扩展到负质量。

对于互不相邻、无自环的 terminal site 集 $S$，每点一次轴标记 $j$，定义原 noise star scores 的乘积 $s_{B,j}$，$\varnothing\ne B\subset S$。[历史包实际 identity (9)][bessel] 在原同一 normalized denominator 上给

\[
 \partial_{B,j}E_{\nu_V}F=E_{\nu_V}(Fs_{B,j}).
\]

由 (13)，

\[
 \boxed{E_{\nu_V}(A_y s_{B,j})
       =E_{\nu_V}(A_yA_zs_{B,j})=0.}              \tag{14}
\]

同样对 $A_{y,n}$ 及 invariant sigma algebra 中所有 bounded $F$ 成立，因而 $E(s_{B,j}\mid\mathcal I)=0$。可直接以原文的 auxiliary Haar lift 验证：给定 history 与 $S$ 外 gauges 后，剩余 star gauge 独立，每个 score 条件均值为零，而 invariant $F(gU)=F(U)$ 不依赖这些坐标。

将这些 payoffs 代入 Bessel，所有非空项给零。因此该工具没有给 invariant covariance 的空间信息。重复同站 marks 的裸 score 乘积不由 (14) 覆盖；重复标记必须把 score contacts 一起取导，完整轨道 derivative 才为零。

此结论还覆盖原完整 commuting mass moment。令

\[
 F_\delta(U)=\frac{\operatorname{Pf}[C_f(M+\sum_y\delta_yP_y)]}
                  {\operatorname{Pf}(C_fM)}.
 \tag{15}
\]

在任一有限窗口和有限体积中，它是有限 polynomial；gap 保证分母不为零，故在 compact real $U$ 上有界。它在 lifted gauge 下不变，所有 mass coefficients、碰撞与饱和项都服从 (13)–(14)。没有在 full complex mass polydisc 上预设 logarithm 零点自由。

[annealed 包][annealed] 的 (L^2) 是对实际 terminal marginal (Q(V)dV) 取平均，而且控制预先选好的 gauge directions。其量词不能给出特定 (V=I) 的 (12)，并且这些 directions 与两个独立 mass positions 是不同的变量。正交性 (14) 已直接定位 orbit 工具留下的 invariant sector。

## 6 原质量 Hessian 与直接估计策略

原 action 加 $\delta_y\lambda_y^TC\lambda_y/2$，积分因此插入负指数，但固定 Gaussian matrix 是 $M+\sum_y\delta_yP_y$。保留零 shift denominator，定义原 mass moment

\[
 \mathcal P(\delta)=E_{\nu_I}F_\delta,\quad\mathcal P(0)=1.
\]

在零点作 formal logarithm 足够；不需要整 polydisc 的解析 logarithm。Pfaffian derivative 与 inverse derivative 给

\[
 \partial_y\log F_\delta|_0=A_y,\qquad
 \partial_z A_y|_0=-\tfrac12\operatorname{Tr}(P_yRP_zR).
\]

对原积分求导再取 log，完整 Hessian 是

\[
 \boxed{H_{yz}:=\partial_y\partial_z\log\mathcal P(0)
  =C_{yz}-E_{yz},\qquad
  E_{yz}=\tfrac12E_{\nu_I}\operatorname{Tr}(P_yRP_zR).}
 \tag{16}
\]

此式包括 $y=z$。不能将 $C_{yz}$ 单独称为完整 connected physical mass response。原六对 even derivative operators 保留每 site 的 $0,\ldots,6$ 次 mass power 和 saturation，并须先对 moment 操作再取 log。[原 mass convention][mass]、[完整 contacts 与 finite jets][massjets]

若使用同质量 flat replica 的 $H^0,E^0$，则 $H^0=-E^0$，所以

\[
 C_{yz}=(H_{yz}-H^0_{yz})+(E_{yz}-E^0_{yz}).       \tag{17}
\]

(17) 只是精确分解；本稿不借用尚待审查的 exchange root estimate 来宣称闭合。

下一步可以直接从 (12) 进入，避免重做已解决的 open inverse locality。

* 对每对 $y,z$ 采用上文 $n(r)$，以 $A_{y,n(r)}-EA_{y,n(r)}$ 和 $A_{z,n(r)}-EA_{z,n(r)}$ 作为两个确定的局部 held insertions。每个都是原 finite $M$-word trace 的组合，全 $Q$ 路径与 AP signs 已确定。其根位置、读集与原 $\tau_y\tau_z$ 也已确定。
* 所需估计可写成原分母下的原 numerator cancellation，令 $W_I$ 为 (1) 的完整分子，$Z=\int W_I$、$N_F=\int FW_I$、$N_{FG}=\int FGW_I$：

\[
 \operatorname{Cov}_{\nu_I}(F,G)
    =\frac{N_{FG}Z-N_FN_G}{Z^2}.                 \tag{18}
\]

  精确双副本等式为

\[
 \frac1{2Z^2}\iint(F(U)-F(U'))(G(U)-G(U'))
                W_I(U,k)W_I(U',k')\,dU\,dU'.    \tag{19}
\]

  双副本是同一 law 的两个 independent copies；没有假设原 lattice cells 独立。式 (18) 的 cancellation 必须在实际 hard branches、likelihood、Pfaffian 与 noise 一起处理后成立。
* 源优先的分析目标是只对这些具体 trace insertions 证明，例如

\[
 |C^{\rm loc}_{yz}|\le B\sigma^2(1+r)^b e^{-\mu r},\qquad\mu>\lambda,
 \tag{20}
\]

  或直接给出 (12) 的求和界。这里 (20) 是**待证供应者**，没有作为本文定理的前提偷渡。可从原 two-mark numerator 的 connected expansion/局部替换开始，使用原 tagged-law source/insertion 定理，逐项保留分母 subtraction；尤其先控制可连接两块 read balls 的实际 scalar connected terms，以及强相关 rare configurations 的 joint 费用。单点 RMS 仅给每块自身的 $L^2$，不能给这个连接费用。

这条路线有确定验收条件：在原 law 下得到 (12) 或 (20)，再代入 (11)，完整 mass covariance 的 source-position root sum 就闭合。若目标进一步要求 November `Pack`，还需真实 terminal determining-support decomposition 与 common complex germs；该附加步骤不由 (11) 自动获得。

## 7 可重放检查与独立核对

`verify_actual_mass_covariance.py` 使用 Python 标准库 `fractions.Fraction` 做非交换矩阵、归一化 covariance、质量 Hessian 与尾级数的精确有限检查。实际执行 `python -I -B outputs/verify_actual_mass_covariance.py`，退出码 0，共 1,702 个检查用例通过。质量检查使用每 site 六个 duplicated symplectic pairs，故 site projector rank 为 12、Pfaffian ratio 为 $\det(D)^6$，包括非对称 $D$ 及同 site 两个独立标记。它不抽样实际 Haar measure，不证明 physical covariance decay，不把 algebra fixtures 当作本任务的实际反例。完整执行范围见随稿的检查记录。

本机实际查找 `lean`、`lake` 未发现可用命令；没有安装工具链，没有执行 Lean，也没有生成占位 `.lean`。所有无限体积一致界、条件积分、geometry 与 Ward 结论为本文书面证明，Lean 状态为**未验证**。

两个独立 GPT-6.1 Sol 核对上下文分别检查了：原 law、signed gap、fixed-V RMS、matrix norm <10、各 source pins；非交换展开的 deterministic-vector 位置、trace rank 12、尾级数、$h_n$ 界、距离截断与 shell 计数；以及质量 Hessian 的符号、同点 contact、Ward 正交性的同时 target transformation。它们一致要求明确保留 (12)，不把局部读集分离当作独立。source_audit 子代理另外完整读取了最终正文与 verifier，并独立重放得到相同的 1,702 项通过，最终数学/source 审查 PASS。用户指定的 GitHub 只读约束保持：未 checkout、未修改仓库、未发评论、未 push、未更改设置。

## 8 不可变 source pins

| 用途 | 仓库与 revision | 文件与核对范围 |
|---|---|---|
| 当前实际源与 normalization | recipient `d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a` | `04/renko_november_generated_admission/centered_physical_source_reference.md` L15–45、L49–98、L139–165 |
| 真正 fixed-flat RMS | recipient `3cae3ae77c5606b1be91e309bfd443b83778d612` | `09/actual_local_rms_bridge.md` §2、§7 L177–216 |
| 原 fluctuation gap 与 orientation | recipient `a901387556ac578738baa8c5e0c5360bcc865656` | `conditional_measure/odd_ratio_and_complex_tube.md` L149–178 |
| 实际 full-path propagation | 同上 | `conditional_measure/operator/open_covariance_supplier.md` L103–115 |
| 原始 tag 与 noise | `yang-mills-group/OpenAI-YM-20261028` `3456e5e75cf8d4cd558955a5c7638fba2d68f464` | `YM/RG/Block.lean` L36–72、L123–155；读取了定义及 normalization proof |
| 原 mass convention | recipient `0990c20ef270141628cdc9ca697c9189cbf3075d` | `n1/research/intrinsic_covariance_20261125/local_mass_sources.md` L69–94 |
| history mixed Bessel | 当前 input | `04/renko_november_generated_admission/actual_dense_orbit_variation.md` L16–28、L95–122 |
| history mixed/annealed 的范围 | 当前 input | `actual_longitudinal_mixed_support.md` L60–84；`actual_annealed_terminal_score.md` raw-law、two-directions、concluding quantifiers |
| November 的实际支持契约 | `yang-mills-group/OpenAI-QCD-20261104` `53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7` | `proof/YM/QCD/Runnel/Token.lean` `Crop` L31–35、`Pack` L69–78；读取定义与组合证明，未将 donor Dirac theorem直接移植 |

recipient 为 `lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`。`04/`、`09/` 均相对于 `n1/research/cliff40_20261126/`，`conditional_measure/` 相对于 `n1/research/october_route_20261125/w5_soul_step/`。`AGENTS.md`、November priority、`COORDINATION.md`、`CONTRIBUTING.md` 已同时核对指定输入与读取时的 `main`，科学范围不因最新指令而扩大。Issue owner 与 #273/#274 分工已读；输出仍只在本任务目录。

[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L36-L72
[gap]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md#L149-L178
[centered]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a/n1/research/cliff40_20261126/04/renko_november_generated_admission/centered_physical_source_reference.md#L15-L45
[rmsflat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3cae3ae77c5606b1be91e309bfd443b83778d612/n1/research/cliff40_20261126/09/actual_local_rms_bridge.md#L177-L216
[openwords]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/operator/open_covariance_supplier.md#L103-L115
[token]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Runnel/Token.lean#L31-L78
[bessel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_dense_orbit_variation.md#L95-L122
[annealed]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a/n1/research/cliff40_20261126/04/renko_november_generated_admission/actual_annealed_terminal_score.md
[mass]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0990c20ef270141628cdc9ca697c9189cbf3075d/n1/research/intrinsic_covariance_20261125/local_mass_sources.md#L69-L94
[massjets]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d453923a50dacb9fc0fb10bb336ca8c1af8e9f0a/n1/research/cliff40_20261126/04/renko_november_generated_admission/centered_physical_source_reference.md#L139-L165
