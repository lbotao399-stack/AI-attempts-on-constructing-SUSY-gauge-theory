# A quantitative mass calibration on the full spatial Ward sum

Keep the original temporal spin seam, signed gauge integration, clovers and spin traces of the [mass condition][rc]. On the cubic torus take $3\mid N$, $\beta=4\log N$, $g^2=4/\beta$, and $|m|\le1/2592$. Put $\delta_0=\beta^{-1/2}$. We use the [November massive-QCD same-vacuum calibration][qcd] and the [chiral reflected-source pairing][cone] with the physical one-gluino signed measure. The source at each end has constant spatial profile $N^{-3/2}$, so translation invariance gives exactly the original sum against a fixed probe. For every fixed $0<b<77/100$, $M>0$, the measured Ward mass $\mathfrak m_N$ satisfies
$$
 \sup_{-b/\beta\le m\le M/R^4}
 \left|R^4(\mathfrak m_N-m)-\frac{21}{2}\right|\longrightarrow0,
 \qquad R\to\infty,\quad R=o(\beta^{1/64}).                         \tag{1}
$$
The mass interval is intersected with the stated bare cap. The original determinant is positive throughout this window for all sufficiently large cutoffs. The [previous full-sum proof][angular] and its [Wilson-residue calculation][residue] gave $21/2$ at unspecified growing clocks and the bare-mass term in the free comparison. Here the clock range is explicit and masses of order $R^{-4}$ contribute in the interacting signed quotient. On each positive interval $a\le mR^4\le M$ with $a>0$ the full-sum limit also holds when
$$
 R^{20}\log^3(2+R)=o(\sqrt\beta).                                   \tag{2}
$$

## Uniform error for the two original planes

Let $G_\sigma(t)$ denote either reflected temporal-spin matrix of the electric and magnetic clover rows in [the native two-plane convention][wronskian]. Uniformly for $-b/\beta\le m\le\rho_N$ with $\rho_N\to0$ nonnegative, at all disjoint positive lags up to $N/2$, its entries divided by $g^2$ differ from their infinite-lattice free Wilson–Maxwell values by at most
$$
 C_b\delta_0^{1/4}=C_b\beta^{-1/8}.                                 \tag{3}
$$
Use the free bare mass $m$ when $m\ge0$ and zero when $-b/\beta\le m<0$. One may use zero also for $0\le m\le C/\beta$ with a constant depending on $C$. Complex entries, real polarizations, both signs and the fixed spin trace factors obey the same bound. The free period is infinite only in this estimate. The physical matrices are integrated on the finite thermal torus.

Use the [reweighted angular bound $77/100$][stars] in [the all-period angular estimate][angular]. On its common good set the accretive part of the original Wilson matrix dominates a fixed multiple of $W+\beta^{-1}+\max(m,0)$, where $W$ is the kinetic Wilson half-Laplacian. Its original vacuum is positive there and the normalized complement costs $C_b\beta e^{-c_b\beta^2}$ for two-row minors. A polynomial in $N$ times this error is negligible. The good-set probability has all fixed moments of scaled face chords bounded uniformly. The signed and absolute local averages differ by an exponentially small error for bounded products of scaled faces. The angular result applies uniformly up to any fixed sequence of positive upper bounds tending to zero. All positive masses used below satisfy this condition.

We use the [rooted Hodge estimate](quantitative_magnetic_ward_probe.md) and [all-plane centered-clover version](spatial_window_ward_mass.md). Their proofs apply with this angular input. In the single-link integration by parts the signed Pfaffian derivative on the good set is bounded by a local inverse entry. Its bound is uniform by the scalar four-dimensional diagonal heat integral for $W+\beta^{-1}$. On the complement use the undivided two-row bound above. Each cube and path reordering uses the same absolute face moments. To obtain the sign of the straight skew face pair, the comparison with the all-antiperiodic measure on the common angular good set costs $C_bN^3\beta e^{-c_bN/\beta}$ from the [axis-twist estimate][angular], in addition to the exceptional mass. Consequently for like elementary faces, or for **any** two centered clover planes, the covariance discrepancy in a common coordinate frame at displacement $z$ is at most
$$
 C_b\{h+\delta_0(1+|z|)^2\log(2+\beta)\},\qquad
 h=[\delta_0\log(2+\beta)]^{2/3},\quad |z|\le\delta_0^{-1/2}/8.      \tag{4}
$$
Concatenating or reversing ordered words of total length $s$ in this range costs $C_b\delta_0(1+s)^2$ in the paired moment by plaquette filling and Hölder. For a single estimator norm with several elementary planes we use the triangle inequality before squaring. Thus (4) for like elementary faces suffices there.

**Filtered inverse on both ends.** For an integer $H$ with $1\ll H\ll\delta_0^{-1/2}$ let $a_H$ be uniform counting probability on the spatial cube of radius $H$ and $\ell_H=2a_H-a_H*a_H$. Here $*$ denotes spatial convolution. The low part of a source transports its gluino by the coefficients $\ell_H$, along the coordinate-ordered path for each net displacement. The high part has coefficients $q_H=\mathbf1_{\{0\}}-\ell_H$. Their sum is the native source on each gauge history, including all four clover leaves. Both filters have bounded absolute coefficient sum. The Fourier multiplier of $q_H$ is $(1-\widehat a_H)^2$, so all its spatial moments through order three vanish.

For the free inverse column at the comparison mass convolve spatially with $q_H$ to obtain the spin kernel $K_H(z)$ on the covering four-lattice. The free column and its differences through order four obey $C_j(1+|z|)^{-3-j}$ by the [uniform free symbol estimate](spatial_window_ward_mass.md). Within $8H$ the sum of the translated undifferenced bound is $O(H)$, since $\sum_{|z|\le C H}(1+|z|)^{-3}\le C H$ in four dimensions (in the maximum norm). Outside $8H$ discrete Taylor expansion to degree three gives $|K_H(z)|\le C H^4(1+|z|)^{-7}$. Equivalently apply the centered translate remainder of order two twice for the two copies of $\mathbf1_{\{0\}}-a_H$. It follows, for $j=0,1,2$, that
$$
 \sum_{z\ {\rm lattice\ displacements}}(1+H+|z|)^j |K_H(z)|
 \le C_j H^{1+j}.                                                    \tag{5}
$$

Use this kernel in the [transported sheet parametrix][filtered] at each source, sending each clover to the endpoint along its ordered word, with the original seam sign on winding words. Its sum of $L^2$ sheet norms is at most $CH$ by (5). In applying the actual Dirac operator, the added hop misses the ordered word by at most $C(1+|z|)$ elementary faces. Hence the sum of the residual sheet norms is at most $C_b\delta_0 H^2$ by (5) and the chord estimate. The comparison mass cancels the bare mass exactly on the positive side. Using zero as comparison when $|m|\le C/\beta$ costs at most $C|m|H$. These are bounds for normalized spatial rows, since each fixed displacement maps a source sheet by a spatial translation. On the good set the inverse between two sheets of rows has bilinear norm at most $C_b/\delta_0$ by the temporal heat integral in [the angular proof][angular].

For a high bra $u$ and high ket $v$ write $r=v-D_m\Phi_v$, $l=u-D_m^\dagger\Phi_u$ using the respective parametrices. Exactly,
$$
 u^\dagger D_m^{-1}v=u^\dagger\Phi_v+\Phi_u^\dagger r+l^\dagger D_m^{-1}r .
$$
The integrated last two terms cost at most $C_b\delta_0(H^3+H^4)$. In the first term the bra adds a displacement of at most $2H$ with bounded absolute coefficient sum. For $|z|\le\delta_0^{-1/2}/32$, (4) and the path estimate cost $C_b[h+\delta_0(1+H+|z|)^2\log(2+\beta)]$ per paired clover moment. Summing by (5) costs $C_b[hH+\delta_0 H^3\log(2+\beta)]$. Beyond this ball use bounded second moments and the kernel tail, at cost $C H^4\delta_0^{3/2}$. This also pays all winding images, both in the comparison with the infinite-time kernel and in preserving the physical antiperiodic sign. For $0<t\le N/2$ only the ordinary time image can occur inside the ball. All bounds hold at each separated lag individually.

**Removing the two low terms.** In replacing the high–high pair by the original pair it suffices to bound a low row against an unfiltered or high row. The complete rows have uniformly bounded thermal norms in both orderings in divided-clover units by the [original coherent estimates][thermal]. The other high row is the difference of an original row and its low part. A normalized spatially averaged face of one orientation has squared norm in the absolute gauge law at most
$$
 C_b[H^{-3}+h+\delta_0 H^2\log(2+\beta)] .                           \tag{6}
$$
Indeed its flat covariance on a time sheet has bounded momentum density by integrating the four-dimensional curl projection. The squared filter norm is at most $C H^{-3}$ by Young's convolution inequality, and (4) bounds each rooted discrepancy after reordering the two paths. The absolute mass comparison pays the exceptional fields. For magnetic sources (6) controls the original two thermal squares by the native canonical anticommutator.

For an electric corner use the [two coherent endpoint cuts, equations (2)–(4)][electric]. We give the dependence on $H$ in the operator estimate. After reindexing at the gluino endpoint $y$, its symmetric differential $D_y$ sums the invariant bond generators $J_e$ near $y$ with multiplication coefficients given by $\ell_H$ times adjoint transport entries. The label $e$ includes the bond and its color component. The sum over $e$ of their sup norms is bounded by $C$. The same bound holds for first and second derivatives with respect to any specified bonds: each coordinate-ordered transporter contains a bond at most once. The symmetrizing multiplication and its single derivative are therefore bounded, by summing each coefficient's own weight. All these coefficients are supported within radius $C H$ of $y$.

Differentiating the first transfer kernel gives the spatial and temporal face averages of (6), plus the bounded relative derivative of its local Fock factor; its size after dividing by $\sqrt\beta$ is $C\delta_0$. Squaring that kernel is the original two-slab integral with the single Gauss projection at the remote seam. The two unmarked factors give $T^{N-2}$ also for odd $N$, as in [the original all-period proof][angular]. This bounds $\beta^{-1}\omega_T(D_y^2)$ by (6) plus $C\delta_0^2$, where $\omega_T$ is the normalized physical thermal trace.

For the remaining first-order operator the leading sum is $N^{-3/2}\sum_y M_yD_y$ before its common $\beta^{-1/2}$, where $M_y$ are the native bounded canonical rows. Their scalar anticommutator matrix has uniformly bounded operator norm. For each Hermitian row in the decomposition of [the endpoint proof][electric], moving one differential from the quadratic Gram term gives the principal bound $C N^{-3}\sum_y\omega_T(D_y^2)$. The commutations in that proof satisfy the following bounds.

* $[D_y,D_z]=0$ for $|y-z|>CH$. In each remaining pair it is first order. The sums of the sup norms of its first-order coefficients and its bounded multiplier are $O(1)$, by the product of the absolute filter weights, the transport derivative bounds above and the same-bond Lie bracket. Each term has thermal norm at most $C(1+\sqrt\beta)$ by $\omega_T(J_e^2)\le C\beta$.
* $[D_y,M_z]$ and the differentiated scalar Gram in that quadratic term have norm at most $C\exp[-c(|y-z|-CH)_+]$. The spatial Wilson factor has a convergent exponentially local power series, also for its single-bond derivatives, uniformly on the mass cap. In the differentiated Gram the derivative on the row at $y$ overlaps the row at $z$ only through their tails. Summing either bound over $z$ costs $C H^3$. Each accompanying $D_z$ has thermal norm at most $C(1+\sqrt\beta)$.
* The difference between the leading spatial sum and its adjoint, and the remainders from differentiated transports, rows and relative Fock factors, are normalized sums of bounded odd multiplication operators. Each has an approximation supported on the ball of radius $CH+s$ about its endpoint with uniform error $C e^{-cs}$. This follows by truncating the canonical factors, using the bounded absolute weight sum. Disjoint odd approximants anticommute, so the squared norm of each normalized sum is at most $C H^3$. Absorb the product of the adjoint difference and the leading sum by the quadratic Young inequality. The scalar derivative of the spatial gauge weight multiplies a canonical row directly and is bounded by (6).

Together the commutations cost $C H^3(1+\sqrt\beta)/\beta$ in both thermal squares. All normalized full-sum low rows thus have thermal norm at most
$$
 C_b[H^{-3}+h+\delta_0 H^2\log(2+\beta)+\delta_0 H^3]^{1/2}.        \tag{7}
$$
The free low rows obey the $C H^{-3/2}$ norm bound as well. For instance in spatial Fourier space every disjoint free two-plane product has its positive photon/gluino residues bounded on the Brillouin zone after a fixed disjoint damping interval, uniformly in $m\ge0$ in the cap; the low gluino factor then contributes its squared counting norm. Mixed terms follow by reflected Cauchy–Schwarz. Alternatively the same bound follows from the free equal-time magnetic and electric oscillator covariances, both bounded on spatial momentum space. Thus the comparison removes the low filter at both ends in both laws. Taking $H=\lfloor\delta_0^{-1/6}\rfloor$ in (5)–(7) proves (3). The estimates for the logarithms retain spare powers. In particular (3) is an absolute entry estimate, including for the unfiltered electric–electric term.

## The quotient and the positive-mass range

Return to the original spin traces and take the centered clock differences at fixed bare mass. Formula (3) multiplied by $R^8$ tends to zero in (1); it suffices at each of the three clocks. Using $b_0=9/(32\pi^2)$ from the [explicit pole calculation](spatial_window_ward_mass.md), the normalized numerator and determinant satisfy, uniformly when $mR^4$ lies in the stated interval,
$$
 \begin{aligned}
 R^{13}(s_2\tau_1-s_1\tau_2)/(4g^2)^2
     &=(32mR^4+336)b_0^2+o(1),\\
 R^9(c_1\tau_2-c_2\tau_1)/(4g^2)^2&=32b_0^2+o(1).
 \end{aligned}
$$
For negative masses $R^4|m|\le bR^4/\beta=o(1)$. The spatial divergence vanishes exactly by summation on the torus. The two gauge integrals in each product are performed before forming their determinant. Equation (1) follows, as does a limiting unit secant slope between any two distinct bare masses $\mu_1/R^4,\mu_2/R^4$ with fixed nonnegative $\mu_1,\mu_2$.

For (2) the positive mass gives $\operatorname{Re}D_m\ge mI$ on every gauge history. The [distance conjugation][odd] with exponent $\log(1+m/16)$ bounds an inverse entry by $(2/m)e^{-c m\,{\rm dist}}$, where $c>0$ is absolute on the cap. The Pfaffian is positive by continuation to large positive mass. Truncating the spatial sum at $L=\lceil K_a R^4\log(2+R)\rceil$ costs $C m^{-4}[1+(mL)^2]e^{-c m L}$ in divided-clover units by the bounded clover moments and three-dimensional shell count. The same bound applies to the free tail. Choose $K_a$ with $caK_a>30$. Both tails then cost $o(R^{-8})$ at all three lags. Inside the ball use the [two-sided entry proof](spatial_window_ward_mass.md) with the matched mass. The additional residual from the distance between roots costs $C\delta_0(L+R)\log(2+\beta)$ in the energy norm, at most $C\delta_0^{1/2}$ by (2). Each inverse-entry discrepancy therefore costs $C\delta_0$ in the original normalized clover integral. Their sum is $O(\delta_0 L^3)=o(R^{-8})$. In (4) of that proof substitute $L$ for the spatial support radius. In the vector estimate the terms after scaling are bounded by $C R^5[h\log(2+L)+\delta_0 L^2\log(2+\beta)]$. In the scalar estimate they are at most $C R^8[h(R^{-3}+mL)+\delta_0\log(2+\beta)(R^{-1}+m L^3)]$. They tend to zero by (2) and $m\le M/R^4$. These estimates use the scalar Wilson column of order $d^{-6}+m d^{-2}$ with $d=1+R+|\boldsymbol x|$. The full-sum free pole calculation now gives (1) on this larger positive-mass range. The fixed negative bare endpoint at $R=N/3$ still requires a signed numerator estimate.

Li Botao, human operator. Wilson–Majorana B08, Issue 107, input [fdd7a4fc][input]. Calculation by OpenAI Codex. Distinct OpenAI Codex AI review and contributions by transfer_review on the massive tail, high filtered kernel, thermal commutators and quantitative exponents. [Exact filter and power checks](check_full_spatial_ward_mass.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fdd7a4fcbae2ee1ba492cb7b5fbad9b938d6aa98
[rc]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
[residue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
[wronskian]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[filtered]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_filtered_ward_test.md
[electric]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_true_unfiltered_ward_time.md
[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_full_current_spatial_profile.md
[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/separated_odd.md

[stars]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L55-L86
[cone]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean#L23-L36
