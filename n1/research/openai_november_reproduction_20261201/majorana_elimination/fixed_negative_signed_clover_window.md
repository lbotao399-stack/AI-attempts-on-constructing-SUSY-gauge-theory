# Unfiltered signed gluino–clover correlations at fixed negative Wilson mass

Wilson–Majorana B08/C14, [issue 107][issue], input [06043de3][input]. Use the [November marked Grassmann marginal][qcd] and the [chiral marked integral][chiral] with the original gauge weight and both endpoint rows. Fix $m=-d$, $0<d\le1/2592$, $\beta=4\log N$, $g^2=4/\beta$ and $3\mid N$. Write $Z_s(F)$ for the undivided Wilson–Majorana integral of $F$ in real spin seam $s$, $Z_s=Z_s(1)$, and $Z_{\rm A}$ for the all-antiperiodic partition. The prescribed seam is periodic in space and antiperiodic in time. Every cofactor below has its polynomial value on a singular gauge field.

For a fixed local gauge-invariant contraction of an even number of original gluino rows, with fixed finite transport paths and a continuous test of polynomial growth in finitely many rooted $\sqrt\beta$-scaled curvatures, let $w_m(F)$ be its product free massive Wilson and three-color lattice Maxwell expectation with the original row order and charge matrix. Then
$$
 \frac{Z_s(F)-Z_s w_m(F)}{Z_{\rm A}}\longrightarrow0 .                 \tag{1}
$$
In particular the original unfiltered signed joint moments converge in their own vacuum for the all-antiperiodic seam. The earlier [signed local theorem][wick] takes $m_N\to0$. Here the fixed free singular gap gives uniform bounds on local source cofactors of every fixed order after reflection, including at $m=-1/2592$.

## Reflected source estimate in a rectangle

For a rectangle $Q$ let $|Q|$ count its sites. Let $H_r$ be the product of the singular values of the skew Majorana matrix $A=CD_m$ clipped from below at $r=d/2$, counted once per skew pair. The absolute degree-$2k$ cofactor on unit rows is at most $r^{-k}H_r$ by [the exterior-power estimate][clip]. This includes nonorthogonal rows by the exterior Gram-volume inequality. Apply [four-axis reflection][reflect] and [the parity-unitary seam bound][seams] to an even invariant insertion with arbitrary contractive local gauge multiplier and $2k$ unit rows in $Q$. Reflect in each axis up to the largest dyadic multiple of its side length that fits the torus. For sides at most $N/2$ this produces $J$ disjoint copies with $V/J\le16|Q|$, $V=N^4$. Take the $J$th root of the all-antiperiodic upper bound with degree $2kJ$. Reflected rows retain their norms. An original open color expansion is gauge averaged after forming its invariant contraction.

There is a stronger bound with one plaquette $P$ in $Q$ marked by $\exp(\alpha y_P)$, where $y_P=\beta(1-\operatorname{tr}U_P/2)$ and $\alpha=1/4$. The $J$ reflected plaquettes form a set $S$ of one orientation. For the pure Wilson law $\mu$ the [temporal-kernel bound][moment] gives $\mathbb E_\mu\exp(\alpha\sum_{P\in S}y_P)\le 2^{3J/2}$. Write $W_S=\exp(-\beta E+\alpha\sum_{P\in S}y_P)$, where $E$ is the sum of all unscaled plaquette defects. Under the probability proportional to $H_r W_S$ the mean $E/V$ is at most $C/\beta$ uniformly in $S$. Indeed its partition is at least $Z_{\rm A}\ge Z_s$ for the physical thermal $s$, while $H_r\le9^{6V}$ and multiplication by $\exp(\beta E/4)$ leaves at least half of the pure stiffness. The pure half-stiffness ratio and the thermal lower bound $Z_s\ge e^{-CV}Z_{\rm g}$ give the estimate by Jensen; $Z_{\rm g}$ is the pure partition.

Relative entropy against $W_S/\int W_S$ bounds $\log(\int H_r W_S/\int W_S)$ above by the mean of $\log H_r$. The [trace-norm tree estimate][clip] at box length $\lfloor\beta^{1/4}\rfloor$ and the $1/r$-Lipschitz clipped logarithm bound this last mean by $\log p_m(I)+C_d V\beta^{-1/4}$. Here $p_m(I)$ is the flat physical Pfaffian. The flat singular gap is at least $d$ and changing three seams changes the trace norm of the hopping matrix by at most $CN^3$. The [quarter-power signed pressure][pressure] gives the matching lower bound on $\log(Z_s/Z_{\rm g})$ in the physical seam. Combining these estimates before taking the root yields the bound
$$
 r^{-k}\,2^{3/2}
   \exp[C_d |Q|(\beta^{-1/4}+N^{-1})]                              \tag{2}
$$
for the absolute marked integral in $Z_{\rm A}$ units, for every real seam. Without the plaquette factor the prefactor $2^{3/2}$ is replaced by one. Bounds hold for local signed variation since the local gauge multiplier can contain the phase of the marginal after integrating the exterior links. This is variation on $Q$; the full gauge integral of an absolute cofactor can be much larger.

If $|Q|\le C\beta^{1/4}$, (2) also bounds every fixed-degree product of scaled plaquette chords, uniformly over the choices of faces in $Q$. Use $\sqrt\beta\,\|I-U_P\|\le C\sqrt{y_P}$ and bound the product by a fixed constant times the sum of the individual $\exp(\alpha y_P)$. Divide the multiplier by this positive sum before applying (2) one face at a time. The same argument applies to normalized, field-dependent rows and keeps any local transporting matrices unitary.

## Local gauge and gluino limits

For a bounded Lipschitz curvature test use the reflection-symmetrized box averages in [the signed local variation proof][variation]. The pure law has exponentially small probability at speed $V$ when the translated average deviates from its Maxwell value by a fixed amount. The same event with $H_r$ in the numerator and $Z_{\rm A}$ in the denominator has bound $e^{-cV}$. On $E/V\le C_0/\beta$ the clipped trace-norm estimate above holds pointwise with constant depending on $C_0$. On the complement, the pure half-stiffness ratio, $H_r\le9^{6V}$ and $Z_{\rm A}\ge e^{-CV}Z_{\rm g}$ give the bound by taking $C_0$ large. It follows from the $J$th-root inequality that the integral of the box deviation on either marked event is at most $C_f e^{-c|Q|}$ when the copies cover all but an $O_f(1/l)$ fraction for box side of order $l$. On arbitrary periods take $J_1$ the largest power of two with $J_1 l\le N$ and use side $\lfloor N/J_1\rfloor$, as in the donor. The unmarked part costs at most the deviation tolerance times the untilted local variation, which has limiting upper bound one at fixed box size. Taking $N\to\infty$, then $l\to\infty$, then the tolerance to zero proves (1) for gauge tests. The subtracted constant always carries $Z_s/Z_{\rm A}$, whose modulus is at most one for every real seam. The local exponential bounds extend the statement to the indicated polynomial-growth tests by truncation.

For a gluino source column $f_i$ take its free solution $A_0^{-1}f_i$ with $A_0$ the infinite flat massive precision. Its kernel decays exponentially in lattice distance. Indeed the finite-range Fourier matrix is invertible on the real Brillouin zone with smallest singular value at least $d$; an imaginary displacement of sufficiently small fixed norm changes the matrix by less than $d/2$. Shifting the Fourier contour gives the bound. Cut the solution at distance $R$ and transport each value back from the source root along coordinate-ordered paths. Call this field-dependent column $v_i$ and put $r_i=f_i-A v_i$. For two rows the exact ordered identity is
$$
 f_i^T A^{-1} f_j=-v_i^T f_j+r_i^T v_j+r_i^T A^{-1}r_j .            \tag{3}
$$
After multiplying by the Pfaffian it holds also at a zero. The prepared term $-v_i^Tf_j+r_i^Tv_j$ is skew in $i,j$ since $A^T=-A$. For more rows expand the original ordered Pfaffian in the residual subsets exactly as in [the source translation proof][wick]. Multilinear continuation retains saturated zero pairs.

In the frame rooted at $i$, a hop at distance $h$ from the root differs from its flat counterpart by a sum of at most $C(1+h)$ elementary plaquette chords. Move the last edge through the remaining coordinate segments, telescoping the unitary products. Each such error multiplies a column coefficient bounded by $C_d e^{-c_d h}$. At the cutoff boundary there is also a deterministic exponentially small tail. Thus at fixed $R$ the local marked variation of every term with a link error tends to zero by (2), and cutoff errors vanish as $R\to\infty$. This argument includes both electric clover time slices, contact terms, and any fixed number of gluinos. Equations (2)–(3) leave the free ordered contractions times the original signed gauge test. The preceding gauge limit proves (1).

## A growing spatial sum on the prescribed thermal seam

Use either temporal spin and either ordered electric or magnetic clover at each end of the original Ward row. Divide each clover by $g$. Fix a separated time $j$ and retain all spatial displacements $|x|_\infty\le L$ in the [original zero-momentum sheet normalization][sheet], where
$$
 L=\left\lfloor\left(\frac{\beta^{1/4}}{\log\beta}\right)^{1/3}\right\rfloor .
$$
Translation invariance removes one full spatial average. In $Z_{\rm A}$ units this windowed signed row differs by $o(1)$ from $Z_s/Z_{\rm A}$ times the complete infinite-volume massive Wilson–Maxwell row at $j$. The statement holds simultaneously for each fixed list of lags, including the centered differences. In particular all modes of the Wilson inverse and both signs of its Pfaffian enter the result.

For each displacement truncate both free columns at $R=\lceil K_d\log\beta\rceil$ with $K_d$ sufficiently large. Use one coordinate tree rooted at each source. Include both balls, the two clovers and the coordinate path joining their roots in a rectangle with spatial side lengths at most $|x_i|+2R+C$ and temporal side at most $j+2R+C$. Its volume is $O_j(\beta^{1/4})$. Apply (2) to the two residual rows divided by their norms, retaining their norms in the gauge multiplier. More explicitly the residual at site $z$ is bounded by $C_de^{-c_d|z-i|}$ times the sum of the chords along the reduced hop there, plus a boundary term with sum at most $C_de^{-c'_d R}$. The sum of these exponential weights times $1+|z-i|$ is bounded independently of $R$. Expanding the positive norm upper bounds and applying (2) to their chord factors and the two divided clovers gives
$$
 \left|Z_s\!\left((\text{two clovers}/g^2)\,
                 r_i^TA^{-1}r_j\right)/Z_{\rm A}\right|
 \le C_d(\beta^{-1/2}+e^{-c'_dR})^2
$$
in integrated cofactor notation. For the linear term $r_i^T v_j$ the two exponential envelopes overlap. Their convolution, with the additional factor $1+|z-i|$, is bounded by $C_d e^{-c'_d|x|}$. Its integrated bound is $C_d[\beta^{-1/2} e^{-c'_d|x|}+e^{-c'_dR}]$. The term $-v_i^T f_j$ gives the free propagator times the two signed gauge clovers with their coordinate transporter, with an additional error $C_d e^{-c'_dR}$ upon removing the cutoff. This estimate also applies when their balls are disjoint. These bounds permit different endpoint frames because their matrices in the overlap are unitary and (3) holds in the original frame.

Summing gives a matter-to-gauge reduction error at most
$$
 C_{d,j}\big[\beta^{-1/2}+L^3/\beta+L^3 e^{-c'_dR}\big]
 \le C'_{d,j}\beta^{-1/2}.                                             \tag{4}
$$
The gauge clover expectation in $Z_{\rm A}$ units is bounded independently of $x$ in this window by (2) with $k=0$. Its free-propagator multiplier decays exponentially in $|x|$. Truncate that summable envelope at a fixed radius, apply the gauge case of (1), and let the radius tend to infinity. This proves the stated $o(1)$ window result. Equation (4) is the rate for removing the matter residual; the signed curvature limit used afterward is qualitative.

## Reflection of two separated clover–gluino sources

The same fixed-clock limit holds for $L=\lfloor\exp(c_d\beta^{1/12})\rfloor$ with a sufficiently small constant $c_d>0$. Each endpoint is a gauge-invariant odd source with its own clover, gluino and internal transport. The estimate uses this local color contraction.

Choose a separating spatial axis as transfer time and pad the two source boxes to equal width $s_0$ in that axis. Write $A_1,A_2$ for their marked transfer kernels, $T$ for the positive unmarked transfer, and $a,b$ for the two empty gaps, $a+b=N-2s_0$. At the seam $V_s$ is the identity or fermion parity; it is unitary and commutes with $T$. Moving the seam into an empty cut can give an overall sign for an odd source. The [coherent reflection identity][odd] includes the adjoint of the complete odd word on each box. Hilbert–Schmidt Cauchy–Schwarz applied to $T^{a/2}A_1T^{b/2}$ and $T^{b/2}A_2 V_s T^{a/2}$ gives
$$
 |\operatorname{Tr}(V_sT^a A_1T^b A_2)|^2
 \le \operatorname{Tr}(T^a A_1T^b A_1^\dagger)
       \operatorname{Tr}(T^b A_2T^a A_2^\dagger).                     \tag{5}
$$
For fixed $a+b$, each factor is bounded by its maximum at the two endpoints $a=0$ and $b=0$. In the spectral basis of $T$, a pair of positive eigenvalues $\lambda,\mu$ contributes a nonnegative squared matrix element times $\lambda^a\mu^b$, convex in $a$. A zero eigenvalue can contribute only at an endpoint. The endpoint traces contain a **single** odd box adjacent to its physical adjoint with ordinary antiperiodic closure in the chosen axis. Padding by an unmarked layer on either side separates all inserted variables at the join. The finite-volume padded kernels are Hilbert–Schmidt: each source has bounded coefficients at fixed cutoff, the finite fermion Fock factor is bounded, and the unmarked positive-width gauge kernel is square integrable on the compact link group. The other three seams retain their original signs. The doubled box has even degree, so (2) applies in $Z_{\rm A}$ units. Its volume is independent of the distance between the original boxes.

For an integer $K\ge1$, use the truncated flat convolution inverse $S_R$ in the coordinate-tree frame of each endpoint, with kernel supported at radius $R$ in lattice units. The massive exponential bound gives
$$
 \|S_R\|_{1\to1}\le C_d,\qquad
 \|I-A_0S_R\|_{1\to1}\le C_d e^{-c'_dR}.
$$
Here the norm sums absolute column entries, including the fixed spin and color multiplicities. In that same frame use the finite preparation
$$
 v_i=\sum_{\substack{0\le q<K\\\mathrm{inverse\ iterations}}}
             S_R(I-AS_R)^q f_i,\qquad
 r_i=f_i-A v_i=(I-AS_R)^K f_i .                                      \tag{6}
$$
Only sites within $K(R+1)$ of the endpoint enter. Use one padded tree on that box for the whole product and return to the original frame before contracting rows. It transforms covariantly at the root since the flat color kernel is the identity in color space. For separation exceeding $4K(R+1)+8$ both contact terms in (3) vanish identically. The remaining two endpoint insertions are each the local residual contracted with the original divided clover.

Here is the dependence on $K$. Fix $R=R_0(d)$ once so that $\eta=\|I-A_0S_R\|_{1\to1}<1/8$. Expand each factor in (6) as $(I-A_0S_R)-(A-A_0)S_R$. In a term with $h$ interacting factors the free factors cost $\eta^{K-h}$ in absolute column sum. For each interacting hop the tree path uses at most $C K(R+1)$ plaquettes. Expanding the telescoping path, one obtains positive absolute majorants with numerical weight sum at most $[C_d K]^h$ times $\eta^{K-h}$, multiplying one unscaled chord per interacting hop. The finite hopping coefficients, the bound on $S_R$, and the adjoint-representation chord inequality are included in $C_d$. This coefficient summation uses the deterministic flat matrices and the unit norm of the remaining transporters, so it precedes the gauge integration.

In the doubled box, a product of $u$ scaled chords, including both divided clovers, costs at most $(C\sqrt u)^u$ times the exponential in (2). In fact the arithmetic–geometric mean bounds $\prod_{i=1}^u\sqrt{y_{P_i}}$ by $u^{-1}\sum_i y_{P_i}^{u/2}$, and $y^{u/2}\le[u/(2e\alpha)]^{u/2}\exp(\alpha y)$. Repeated faces obey the same inequality. Dividing by the resulting positive majorant leaves a contractive local multiplier in (2). There are precisely two residual Grassmann rows, so clipping costs $r^{-1}$ for all $K$. With $u=h+h'+2\le2K+2$, summing the two binomial expansions (with $h,h'$ interactions on the two reflected copies) bounds each positive trace on the right of (5), divided by $Z_{\rm A}$, by
$$
 C_d(K+1)\exp[C_d(K+1)^4(\beta^{-1/4}+N^{-1})]
       (\eta+C_d K^{3/2}/\sqrt\beta)^{2K}.                            \tag{7}
$$
The box bound follows by padding to side at most $C_d(K+1)$; the two scaled clovers account for the prefactor $K+1$. Each of the other $u-2$ chords carries $\beta^{-1/2}$.

Choose $K=\lfloor\epsilon_d\beta^{1/12}\rfloor$. Then $K^{3/2}/\sqrt\beta\to0$ and $(K+1)^4\beta^{-1/4}/K\to\epsilon_d^3$. Choose $\epsilon_d>0$ small enough that the exponential loss in (7) is at most $2^K$ for all sufficiently large $N$. The last factor is then at most $4^{-2K}$. Thus (5) bounds each distant divided two-point integral in $Z_{\rm A}$ units by $C_d e^{-c'_d\beta^{1/12}}$. For $3c_d<c'_d$ the sum of this bound over the stated cube tends to zero.

To cover its inner region, first use (4) through distance $C_d\log\beta$, choosing this constant greater than $4A_d+2$ for the following logarithmic cutoff. Between that radius and $4K(R_0+1)+8$, apply (5)–(6) with a **single** iteration and $R=\lceil A_d\log\beta\rceil$, $A_d$ large enough that $\|I-A_0S_R\|_{1\to1}\le\beta^{-1/2}$. Each doubled box now has volume $O_d((\log\beta)^4)$, one hop costs $C_d\log\beta$ faces per residual, and the fixed-degree moment costs a constant. Each divided pair is bounded by $C_d(1+\log\beta)^2/\beta$. There are at most $C_d\beta^{1/4}$ displacements in this intermediate region. The free spatial tail beyond $C_d\log\beta$ vanishes by massive exponential summability. This proves the larger window for the original electric, magnetic and mixed entries and their fixed centered differences.

On two independent copies the windowed Ward determinants in $Z_{\rm A}^2g^4$ units equal $(Z_s/Z_{\rm A})^2$ times their full free fixed-clock values plus $o(1)$. In the all-antiperiodic case their iterated large-$j$ limits follow [the massive fixed-clock calculation (3)][clock]. The full physical sheet still requires the remainder out to $N/2$ and control of errors in units of the physical $Z_s$. The sign at $j=N/3$ remains open.

Li Botao, human operator. OpenAI Codex, calculation. Distinct OpenAI Codex AI reviewer transfer_review checked the rectangle and sparse plaquette bounds, seam normalization and the overlap of the endpoint parametrices, and supplied the separated odd-box and iterated residual argument (5)–(7).

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/06043de3
[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L49-L78
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[clip]: endpoint_pfaffian_pressure.md
[pressure]: routed_signed_pressure.md
[moment]: fixed_negative_clover_bulk.md
[wick]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_signed_local_wick.md
[seams]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_physical_seam_local_bridge.md
[reflect]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_all_ap_reflection.md
[variation]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_signed_local_variation.md
[sheet]: massive_shell_ward_fit.md
[clock]: ward_clock_strip.md
[odd]: ../finite_interfaces/original_graded_clover_reflection.md
