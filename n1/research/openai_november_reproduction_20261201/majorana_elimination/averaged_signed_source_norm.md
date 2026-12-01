# The integrated coefficient norm of the actual averaged Majorana density

Wilson–Majorana B08/C14/C18, Li Botao and OpenAI Codex. Input `f1f314fa51e82fa73c9075bc3b85944fc0c1b36a`. At a specified homogeneous bare mass, the November QCD integrated coefficient norm can be bounded **after the physical averaged fermion kernel**. The estimate includes its Gaussian contact and the original signed thermal denominator. [November integrated norm and testing inequality][donor] · [Exact coordinate-to-averaged bridge][bridge]

Use the centered ratio-three kernel composed to $L=3^j$ with $j\ge1$ and $L\mid N$. Its mean is $B\lambda$, with $B=L^{-1/2}Q_L$, $\|Q_L\|\le1$. Its spin-trivial symmetric noise contact is $c_L$, $I/3\le c_L\le I/2$. The kernel integrates to one in the packet's oriented coarse Berezin measure. These are the actual ordered transports and the accumulated contact of the preceding kernels. [Composed kernel, equations (4)–(8)][kernel]

Let $R$ be the coordinate roots of those cells, $E$ their complement, $n=6(N/L)^4$, and $\delta=m+\lambda_L$. Assume $m\ge-\lambda_L/2$, where $\lambda_L$ is the killed scalar gap. There are $2n$ coarse Majorana coordinates. The Wilson matrix on $E$ has inverse $G_E$ with $\|G_E\|\le1/\delta$. Integrating $E$ gives a positive factor $F_E$, the root matrix $C_R S$ with $\|S\|\le M=12+m$, and
$$
 \frac{\int F_E\,d\mu_{\rm g}}{Z_m}\le c(m)^n .
 \tag{1}
$$
Here $c(m)$ is the scalar spatial return bound at the same mass and $Z_m$ is the original thermal partition. [Signed pressure, equations (1)–(5)](signed_retained_pressure.md)

For an external source $\eta$ coupled on the left to the actual output $\chi$, integrate $\chi$ against its normalized kernel first. This produces the mean term $\eta^TB\lambda$ and the quadratic $-\eta^Tc_L C_c^{-1}\eta/2$. The eliminated Gaussian then supplies the additional source quadratic $-\eta^T B_EG_E C_E^{-1}B_E^T\eta/2$ and the cross term $\eta^T(B_R-B_EG_E D_{ER})\lambda_R$. The two source quadratics come from independent integrations. Both are retained.

At a root the eight adjacent sites are distinct and no two roots share an adjacent site. Let $P_\partial$ project onto these eliminated neighbors. The Wilson spin projectors give $\|D_{ER}\|\le2$ and $P_\partial D_{ER}=D_{ER}$. For $H_E=(D_{EE}+D_{EE}^\dagger)/2$, the killed bonds give $H_E\ge P_\partial/4$ and the scalar gap gives $H_E\ge\delta I$. Therefore $H_E\ge P_\partial/8+\delta I/2$. For $y=G_E D_{ER}v$ this implies
$$
 \frac\delta2\|y\|^2\le2\|P_\partial y\|\|v\|-\tfrac18\|P_\partial y\|^2
 \le 8\|v\|^2 .
$$
The source quadratic has operator norm at most $H$, and the cross matrix has norm at most $b$, where
$$
 H=\tfrac12+\frac1{L\delta},\qquad
 b^2=\frac{1+16/\delta}{L}.
 \tag{2}
$$
Indeed the shifted mean is $B$ applied to the whole vector $(v,-G_ED_{ER}v)$ and all charge matrices here are unitary.

## Retaining all source coefficients through a singular root matrix

At fixed gauge history, the generating polynomial is $F_E$ times the normalized root top coefficient of the joint Gaussian in the roots and $\eta$. Unitarily reduce the root skew block to $n$ two-dimensional skew blocks with amplitudes $0\le\sigma_i\le M$. The change of root coordinates has unit determinant modulus and preserves the cross-matrix bound. Freeze the cross block and the source quadratic in this basis. The entire vector of source coefficients is affine separately in each $\sigma_i$ since each root pair appears only once in the exterior algebra. It is thus the convex combination of its values at $\sigma_i=\epsilon_i M$, with weights
$$
 \prod_{i=1}^n\frac{1+\epsilon_i\sigma_i/M}{2},\qquad
 (\epsilon_1,\ldots,\epsilon_n)\in\{-1,1\}^n .
$$
At each such corner the oriented top has modulus $M^n$ and the root inverse has norm $1/M$. Gaussian elimination there leaves a source quadratic of norm at most $H+b^2/M$. This argument also applies when the true root matrix has a kernel.

The absolute coarse source moments equal the absolute coefficients of the coarse density with complementary indices, since the charge orientation has modulus one. For a source-pair degree weight $t^p$ on a moment of degree $2p$, sum the absolute coefficients, integrate all gauge links, and divide by $Z_m$. Applying the degree estimate (7) of the [coordinate calculation](signed_retained_pressure.md) to the source quadratic at each corner gives
$$
 \frac1{Z_m}\int\!
 \sum_{\substack{I\ \mathrm{even\ coarse\ subsets}}}
      t^{|I|/2}|\text{raw coarse moment } I\text{ at the fine links}|\,d\mu_{\rm g}
 \le\big[c(m)M\{1+(t(H+b^2/M))^{2/3}\}^{3/2}\big]^n .
 \tag{3}
$$
At $t=1$ this bounds the actual normalized coefficient norm integrated over retained gauge fields. Pushing the gauge history through its given normalized positive kernel decreases the integrated norm by the triangle inequality. A bounded spectator on the complete joint gauge history costs its supremum. The construction uses the gap of the **coordinate complement** only. The original Dirac matrix, its root Schur complement and the actual averaged coarse matrix may have zeros.

For a fixed list of $q$ additional fine rows assembled as $F$, take the joint row map $(B,F)$ in the same calculation. Before eliminating $E$, only the coarse-coarse noise block has $c_L C_c^{-1}$. After elimination the full skew covariance contains the coarse-fine block $B_EG_E C_E^{-1}F_E^T$, its skew transpose and the fine-fine block. Here the subscript on a row map restricts its columns to $E$. If $q$ is even, replace $1/L$ in the row-map contributions to (2) by $1/L+\sup_U\|F(U)\|^2$. The root factor in (3) stays $[c(m)M]^n$ and the exponent on the source factor $\{1+(t(H+b^2/M))^{2/3}\}^{3/2}$ becomes $n+q/2$. For odd $q$ pad by one zero row. Polynomial insertions are obtained by coefficient extraction including at coincident sites. The dimensions and norms of the extra source rows enter explicitly. [Joint covariance and signs][bridge]

## Mass and depth

At $L=3$ and $|m|\le1/2592$, the certified $\lambda_3\ge13/310$ gives $\delta>1/25$. Thus $H+b^2/M<20$, using $M\ge12-1/2592$. With $20<(68/25)^3$, $(1+(68/25)^2)^3<(49/2)^2$ and $c(m)<2/7$, the right side of (3) at $t=1$ is less than $85^n$. This is a volume-independent cost per coarse pair for the first actual averaged block.

At the negative benchmark $m=-3/(25\log N)$ on the divisible cutoffs satisfying $18L^4\le25\log N$, the [scalar gap](coordinate_decimation.md) yields $\delta>1/(6L^4)$. Then $11<M\le12$, $H+b^2/M<15L^3$, and $c(m)M<7/2$ by the $4^3$ bound at $m=-1/40$. Since $15<(5/2)^3$ and $(1+(5/2)^2)^3<20^2$, (3) gives
$$
 1\le \operatorname{Stated}\le(70L^3)^{6(N/L)^4},\qquad
 0\le N^{-4}\log\operatorname{Stated}
 \le 6L^{-4}\log(70L^3).
 \tag{4}
$$
Here $\operatorname{Stated}$ denotes the analogue of the donor's unit-radius norm for the actual normalized coarse density. Its integral of the oriented top coefficient is one, proving the lower bound. The intensive logarithm tends to zero on compatible sequences with $L\to\infty$. The per-coarse-pair constant in (3) is bounded uniformly on bounded mass families with $L\delta$ bounded below. On the negative benchmark (4) still permits logarithmic growth of the price per coarse pair. Proving the local chessboard estimate needs its reflection and support hypotheses. The prescribed Ward root, control of the actual renormalization trajectory and uniform physical-resolution source bounds remain open.

Independent internal AI review by OpenAI Codex verified the physical kernel normalization, multi-affine interpolation, complete mixed contacts and the comparison with previous fixed-terminal-field estimates. The [exact singular-root replay](check_averaged_signed_norm.py) compares every even moment with the convex combination and the corner Schur integrals. The singular fixture has vacuum zero and four-mark coefficient $-165/256$.

[donor]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L15-L24
[bridge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3e0d68f1ac0c5a65684c82b3fcf31b03b4416163/n1/research/openai_november_reproduction_20261201/joint_rg/lattice-chiral-rg/su2_coordinate_averaged_bridge.md
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md#L45-L93
