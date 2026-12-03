# Adjoint insertions for the six signed Ward rows at fixed negative mass

Li Botao, human operator. OpenAI Codex, calculation. Wilson–Majorana B08, [Issue 107][issue], input [639183ec][input]. The November QCD definition [Calibration.Transported][qcd] fixes the marked density and its normalization. The November chiral lemma [Metered.twiceX][chiral] prices a supported mixed reading by a reflected square under normalized linearity and positivity on its specified band. Here the original Majorana thermal transfer supplies the positive norm for a comparison of marked densities.

Take the original gauge period $N=3t\ge36$, stiffness $\beta=4\log N$, and signed partition $Z_m$ with periodic space and antiperiodic gluino time. Use the two original spin projections, the $N^{-3/2}$ spatial profile on each sheet, and the centered shifts at $t\pm1$. The [six integrated readings](single_history_ward_moments.md) divided by $Z_m$ are the two entries of each of $c,\tau,s$. The column $c$ has no clock difference, while $\tau$ and $s$ have one. The undivided Ward numerator and denominator are $P_N=Z_m^2\det(\tau,s)$ and $\widehat\delta_N=Z_m^2\det(c,\tau)$.

**Claim.** There are explicit gauge-covariant comparison insertions depending only on the adjoint links of each history. Use them in the same spin projections, orders and spatial sums, denoting the resulting readings by primes. Uniformly on $|m|\le1/2592$,
$$
 \beta\|c-c'\|+N\beta\bigl(\|\tau-\tau'\|+\|s-s'\|\bigr)\le C\beta^{-1/8},
 \qquad
 \frac{N^2\beta^2}{Z_m^2}|P_N-P'_N|
 +\frac{N\beta^2}{Z_m^2}|\widehat\delta_N-\widehat\delta'_N|
 \le C\beta^{-1/8}.                                                \tag{1}
$$
This covers the constant endpoint $m=-1/2592$. The fundamental Wilson weight is integrated on every center fiber, and each product in a determinant uses two independent histories. On the intersection of the cap with $m\ge-b/\beta$, for each fixed $0<b<77/100$, both left sides are bounded by $C_b/\beta$ for all sufficiently large $N$.

## Constructing the comparison at the correct clock

Write a fundamental plaquette as a unit quaternion with real component $q_P$ and imaginary vector $w_P$ in the original color frame. The product $q_Pw_P$ is determined by its adjoint rotation since both factors reverse under the center. On a magnetic leaf replace $w_P$ by $q_Pw_P$.

For an electric leaf first split its native coherent insertion into its creation and annihilation placements. In the electric frame let $K$ be the central temporal convolution and $T=K^{1/2}AK^{1/2}$, with $A=vF$ the spatial Wilson weight $v$ times the full canonical Fock density $F$. A based left or right Haar derivative $D$ and its constant coherent pin $H$ commute with each other and with $K$. For the two placements in which $D$ and $H$ are separated by $T$, use the original identities
$$
 H T D=H D T-H K^{1/2}(D A)K^{1/2},\qquad
 D T H=T D H+K^{1/2}(D A)K^{1/2}H.                                \tag{2}
$$
Here $D A$ within parentheses differentiates the spatial multiplier. Each term retains the signed prefactor of the original leaf, of magnitude $2/\beta$ before the native clover and spin coefficients. The other two placements are already aligned. Equation (2) is the [native shared-bond Haar identity][ibp] for the two time slabs. It is applied before modifying either leaf, with the original based derivatives and coherent order, also at the seam. The disjoint sheet supports let it be applied at both ends of each row. [Four oriented leaves and both coherent orders][ordering]

On each resulting aligned kernel replace $w_P$ by $q_Pw_P$. In each contact of (2) insert the following spatial density in place of $D A$:
$$
 v\left[\beta\left(\sum_{\substack{P\ni e\\\mathrm{spatial\ faces}}}
                  q_P Dq_P\right) F+D F\right].                      \tag{3}
$$
The sum counts the spatial plaquettes touching the differentiated bond $e$, each with its original orientation. Indeed $D A=v[(D\log v)F+DF]$ and $D\log v=\beta\sum_{P\ni e}Dq_P$. The identity $q_P Dq_P=(D\operatorname{tr}_{\rm Ad} U_P)/8$ follows by differentiating $\operatorname{tr}_{\rm Ad} U_P=4q_P^2-1$. All entries of $F$ and their based derivatives depend on adjoint transport alone. This keeps the derivative of the Fock determinant scalar and each ordered fermion contact. Its relative canonical coefficients have the exponential spatial locality of the original force bound. Apply the reconstruction linearly before assembling the three physical columns. Thus (2)–(3) define center-invariant coefficients after the common Wilson factors are extracted. The resulting comparison uses the adjacent time slab and a force on the shared slice. A literal substitution on a mismatched leaf would put a spin-dependent multiplier on the opposite side of $T$ from $H$ and would give a different insertion.

## The signed thermal estimates

For a spatial face the squared error of the $\sqrt\beta$-scaled vector satisfies
$$
 \beta|(1-q_P)w_P|^2=\beta(1-q_P)^3(1+q_P)
 \le 8\beta(1-q_P).
$$
Each $|Dq_P|$ is bounded by $|w_P|/2$ with the original parallel transport. Finite incidence and the [coherent linear-pin bound][pins] therefore dominate the two squared forms of a scaled magnetic error or a scaled force error from (3) by a constant times the sum of those spatial means. The prefactor $2/\beta$ in (2) cancels the $\beta$ in (3).

For a temporal face use the one-link kernel $k_\beta=\exp[\beta(q-1)]$. With the [upper-end derivative convention](distinct_electric_clover.md), $Dq=-w^i/2$ for the indicated color component $i$. The product rule gives
$$
 D[(1+\beta^{-1}-q)k_\beta]=\beta(1-q)(Dq)k_\beta .
$$
On the spin-$\ell/2$ link, of dimension $d=\ell+1$, the central eigenvalue is $\lambda_d=2e^{-\beta}I_d(\beta)/\beta$, where $I_d$ is the modified Bessel function. Multiplication of the kernel by $q$ gives the [relative eigenvalue][bessel] $Q_\ell=1+\partial_\beta\log\lambda_d$. Thus the defect in the *aligned* relative insertion is exactly $-(2/\beta)(1+\beta^{-1}-Q_\ell)D$ in this convention. Reversing a native orientation reverses its corresponding generator sign.

In a fixed direction with one incident link per spatial site, the bare coherent pin commutes with the link Casimirs. Different sites have anticommuting homogeneous CAR pins and commuting link generators. Within one site the squared color generators are controlled by the link Casimir $(d^2-1)/4$. By the [aligned CAR form estimate][words], both squared forms of the spatially summed, $\sqrt\beta$-scaled error are dominated by a constant times
$$
 \overline{\frac{d^2-1}{\beta}\left(1+\beta^{-1}-Q_\ell\right)^2}.   \tag{4}
$$
The bar is the direction mean. The scalar multiplier commutes with every generator in its own link block. Split the finite number of pin types, orientations and signs before taking the form bound and restrict to the Gauss space after the contracted sum.

The [Bessel bounds, equation (5)][besselbound] give both
$$
 |1+\beta^{-1}-Q_\ell|\le C(1+d)/\beta,\qquad
 \beta|1+\beta^{-1}-Q_\ell|\le C(1+d^2/\beta).
$$
We next bound (4) and the spatial defect in the fixed mass cap with a rate.

## Tail estimates on a thermal slice

Let $V=N^4$. We apply the [routed signed pressure comparison](routed_signed_pressure.md) to two changes of the plaquette weights. Each modified kinetic kernel is positive as an operator and in coordinates. Each modified spatial Wilson multiplier is positive. Denote their combined full-lattice gauge weight by $W$, including the original action, and suppose $e^{-\beta E}\le W\le e^{CV}e^{-7\beta E/8}$ for $E$ the sum of the plaquette defects. The tilts are translation invariant. Their signed log partition cost per site is at most their pure log partition cost per site plus $C(\beta^{-1/4}+N^{-1})$.

To prove this, replace the spatial Fock multiplier $F$ on each slice by $\|F\|I$ in the kinetic frame. Congruence and eigenvalue comparison increase the thermal trace. Restoring the temporal holonomy gives a Fock character bounded by $2^{6N^3}$, and hence an upper bound by that factor times the integral of $W\prod_t\|F(U_t,m)\|$. The [canonical norm bounds][norm] put this product between $e^{-CV}$ and $e^{CV}$. In the probability proportional to that last integrand, Jensen applied to $e^{\beta E/4}$ and the [pure pressure ratio][pure] between $\beta/2$ and $\beta$ bound the mean $E/V$ by $C/\beta$. Translation invariance gives that bound for a face in each orientation. Compare the log of the norm integral divided by $\int W$ to the mean of $\sum_t\log\|F(U_t,m)\|$ by nonnegativity of relative entropy. The routed spatial box form bounds this mean divided by $V$ by $N^{-3}\log\|F(I,m)\|+C(l^{-1}+l/\sqrt\beta)$: cutting box boundaries costs $C/l$ per site and each internal link's tree filling contains at most $Cl$ face chords of mean at most $C/\sqrt\beta$. Apply $l=\lfloor\beta^{1/4}\rfloor$ and subtract the lower bound on the original signed pressure in that comparison. The factor from the Fock character costs $6\log(2)/N$. This proves the stated cost in the original signed vacuum units.

In the electric frame put $\psi(d)=\min(d^2/\beta,d)$. By [the one-link stiffness comparison][besselbound] there are fixed $c>0,C$ with
$$
 \frac{\lambda_d(2\beta)}{\lambda_d(\beta)}\ge \exp[c\psi(d)-C].
$$
Fix a direction and a threshold $R\ge4C/c$. On all its $N^3$ bonds per slab, in every slab, add $e^{-cR/2}$ times the doubled-stiffness kernel to the original kernel. The relative multiplier is positive and at least $\exp[(c/4)\psi(d){\bf1}_{\psi(d)>R}]$ on each bond. In gauge coordinates each added factor multiplies the original weight by $1+e^{-cR/2}e^{-\beta(1-q_P)}\le1+e^{-cR/2}$. The pure log cost is at most $e^{-cR/2}$ per site. The preceding comparison bounds the signed log cost per site by $e^{-cR/2}+C(\beta^{-1/4}+N^{-1})$.

For a spatial face set $Y=\beta(1-q_P)$. At every slice and every translate of one plane, tilt the spatial weight by $\exp[Y{\bf1}_{Y>R}/8]$. The positive spatial transfer is preserved. In the pure gauge law rotate one of the two axes of the plane to time. For any subset of $k$ such faces, the [temporal subset estimate][temporal] gives $\langle\exp[(3/8)\sum_P Y_P]\rangle_{\rm g}\le(8/5)^{3k/2}$ where the sum runs over the selected temporal faces. Since $(e^{Y/8}-1){\bf1}_{Y>R}\le e^{-R/4}e^{3Y/8}$, expansion of the product bounds the pure log partition increase per site by $(8/5)^{3/2}e^{-R/4}$. The tilted weight is between $e^{-\beta E}$ and $e^{-7\beta E/8}$. The Fock norm comparison therefore bounds the signed log cost per site by $C(e^{-R/4}+\beta^{-1/4}+N^{-1})$. The rotation was used only in the pure gauge integral.

In the relevant positive frame let $P$ project on $\overline{\psi{\bf1}_{\psi>R}}>s$ or $\overline{Y{\bf1}_{Y>R}}>s$, respectively. The bar averages the $N^3$ bonds or faces of the chosen orientation. The commuting one-slice relative tilt $W$ satisfies $P\preceq \exp[-vN^3s]W$, with $v=c/4$ or $1/8$. Hölder followed by congruence and eigenvalue comparison gives
$$
 \omega(P)\le\left[\frac{\operatorname{Tr}[(T^{1/2}PT^{1/2})^N]}{Z_m}\right]^{1/N}
 \le \exp[-vN^3s]\,(Z_{\rm tilted}/Z_m)^{1/N}.                    \tag{5}
$$
Here the trace is of the $N$th operator power. The trace with the relative slice multiplier $W$ inserted in each step equals $Z_{\rm tilted}$ by cyclicity in the corresponding frame. For the unbounded electric ratio this holds by monotone spectral truncation of the relative multipliers; the modified kinetic kernel is a finite sum of trace-class convolution products at fixed lattice size. Choose $R$ a sufficiently large fixed multiple of $\log\beta$. Integrating the minimum of one and the exponential bound in (5) yields for each fixed $p\ge1$
$$
 \big\|\overline{\psi{\bf1}_{\psi>R}}\big\|_p+
 \big\|\overline{Y{\bf1}_{Y>R}}\big\|_p\le C_p\beta^{-1/4}.        \tag{6}
$$
Explicitly a pressure cost $\eta$ gives a norm at most $\eta/v+\Gamma(p+1)^{1/p}/(vN^3)$.

On $Y\le R$ the squared spatial error in scaled units is at most $2R^3/\beta^2$ and on $Y>R$ it is at most $8Y$. The force error has the same bound up to the fixed incidence and pin constants. For (4), on $\psi\le R$ the second Bessel bound gives $C(1+R)^3/\beta^2$. On $\psi>R$ and $j=(d-1)/2$ below a fixed large multiple of $\beta$, the first Bessel bound gives $C\psi$. For the remaining spins take $J_0=\lceil A_0\beta\rceil$ of [the component estimate, (3)](electric_slab_moments.md). For a fixed $p$ that bound reads $\overline{(j-J)_+}\le C_{p,M}\beta\,\overline{{\bf1}_{j>J}}+X_J$, with $\|X_J\|_p\le C_{p,M}(2+J)^{-M}$, on the mean over all spatial bonds. Take $M=8$, integer stride $\Delta=\lceil2C_{p,M}\beta\rceil$ (enlarge the constant to at least one), and $J_n=J_0+n\Delta$. For $g_n=\overline{(j-J_n)_+}$ the indicator at $J_n$ is bounded by $(j-J_{n-1})_+/\Delta$. Thus
$$
 g_n\le g_{n-1}/2+X_{J_n},\qquad
 \|g_0\|_p\le C_p\beta^{-1/4}.
$$
The initial bound follows from (6) in each direction since $j\le C\psi{\bf1}_{\psi>R}$ on $j>J_0$. Iterating the geometric convolution gives $\sum_{n\ge0\ {\rm thresholds}}(n+2)^4\|g_n\|_p\le C_p\beta^{-1/4}$: the exceptional contribution is bounded by $C_p\beta^{-8}\sum_{n\ge1\ {\rm thresholds}}(n+2)^4(1+n)^{-8}$. On $J_{n+1}<j\le J_{n+2}$ the empirical fraction is at most $g_n/\Delta$, while $j^k\le C_{p,k}\beta^k(n+2)^k$. The range up to $J_1$ was covered by the fixed-multiple estimate. It follows by positivity, also for a single direction at cost at most three, that
$$
 \left\|\overline{j^k{\bf1}_{j>J_1}}\right\|_p
      \le C_{p,k}\beta^{k-1-1/4},\qquad k=2,3,4 .
$$
The high part of (4) is dominated by $C(d^2/\beta)(1+d/\beta)^2$, so (4) is $O(\beta^{-1/4})$ in each fixed $L^p$. The spatial squared-form bound obeys the same estimate throughout the cap.

An unmodified scaled mark has uniformly bounded thermal squared-form moments by [the propagated-current proof](physical_current_root_contact.md). Each comparison mark is the sum of this mark and the errors just bounded, using (2) before subtraction. For a group $M$ with $MM^\dagger\preceq Q$, a heat gap $u>0$ and Schatten exponent $p=N/u\ge2$, that proof gives $\|T^u M\|_p\le[Z_m\,\omega(Q^{p/2})]^{1/p}$ with thermal state $\omega=T^N/Z_m$ in the corresponding frame. Use the native displaced gaps, the polar unitary between frames, and Hölder in the trace. Telescoping the comparison at the two ends bounds a bare row difference by $C\beta^{-9/8}$. The same bounds hold on a fixed disk of complex clock displacements $z$ in units of $N$, since the real gaps retain fixed macroscopic guards and imaginary heat powers are unitary. Cauchy's estimate on a smaller disk then gives $C/(N\beta^{9/8})$ for the centered difference at $t\pm1$. The original ordinary and centered rows are bounded by $C/\beta$ and $C/(N\beta)$. Bilinearity in the separately integrated columns gives (1).

## One-link cost and a stronger estimate on the angular interval

In the electric state $d^2/\beta$ tends to $X$ with density $2\sqrt{x}\,e^{-x}/\sqrt\pi$ on $x>0$. On compact $d/\sqrt\beta$ ranges the [endpoint Fourier calculation](endpoint_maxwell_ward.md) gives the joint limit $\beta(1+\beta^{-1}-Q_\ell)\Rightarrow(5-X)/2$. In the positive spatial state $\beta|w_P|^2\Rightarrow X$ and $q_P\to1$. It follows that the single-link sum of the squares of the **relative kinetic generators** of the defect, multiplied by $\beta^3$, tends in law to $X(5-X)^2/4$. The spatial squared vector in the same units tends to $X^3/4$. The kinetic quantity takes a square after passing to the relative generator; a coincident double mark on one kinetic kernel has a different multiplier. Since the first three moments of $X$ are $3/2,15/4,105/8$, both limiting laws have mean $105/32$. Positive bounded truncation therefore gives $\liminf\ge105/32$ for each uncut mean along every mass sequence in the cap.

For $-b/\beta\le m\le\rho_N$, with $\rho_N\ge0$ tending to zero, [the angular estimate](full_spatial_ward_mass.md) bounds every fixed moment of the scaled face chord on its common good set in absolute vacuum units. On its complement the absolute vacuum weight is bounded by a polynomial in $N,\beta$ times $\exp(-c_b\beta^2)$. These facts bound spatial moments of all fixed orders since $(1-q)^2|w|^2\le 2(1-q)^3$. For the electric state insert the $k$th power of the one-link Casimir on its original temporal kernel. In coordinates the insertion divided by $\beta^k$ is
$$
 \frac{(-\sum_{i\ \mathrm{orthonormal\ colors}}D_i^2)^k k_\beta}
      {\beta^k k_\beta}.
$$
Here the sum is the link Casimir in the supplied invariant metric. In the product rule for $2k$ ordered derivatives, a block of size one contributes at most $\beta|w|/2$, and a block of size $h\ge2$ costs at most $C_k\beta^{h/2}$ for $\beta\ge1$. After division the absolute multiplier is bounded by $C_k(1+|\sqrt\beta w|^{2k})$. This proves bounded electric moments of all fixed orders for $d^2/\beta$. The second Bessel bound above gives uniform integrability of both $\beta^3$ squared errors, hence convergence of both means to $105/32$ here. Jensen on translates gives bounded fixed moments of the corresponding spatial means. Repeating the trace estimate gives bare row error $C_b/\beta^2$ and centered error $C_b/(N\beta^2)$, as asserted.

For a sequence with positive mass limit $m_*>0$, the Pfaffian orientation is positive by accretivity of the Wilson matrix $D_m$ and continuation from large positive mass. The [single temporal face bound][temporal] then gives the absolute moment $\langle\exp[\beta(1-q_P)/2]\rangle_m\le2^{3/2}$. To use it on a spatial face, change the antiperiodic axis to one axis in that face and permute axes. On any gauge field the Hermitian parts of both Wilson matrices are bounded below by $m_*/2$ eventually and norm at most $13$, by the four forward and four backward projector hops and the diagonal $4+m$. For a constant $u>169/m_*$, the norm of $I-D_m/u$ is at most $r=(1-m_*/u+169/u^2)^{1/2}<1$. In the convergent trace expansion for the logarithm of the determinant, closed words of length less than $N$ cannot wind around any axis. All terms of order less than $N$ agree for the two spin structures. The two real log determinants consequently differ by at most $24N^4r^N/(1-r)$, uniformly in the links. Taking half the difference compares their positive Pfaffians. This bounds the ratio of their normalized positive face integrals by $\exp[24N^4r^N/(1-r)]$ and transfers all the required moments. Every sequence on the larger interval admits a subsequence in the angular regime or with positive limiting mass. Thus the sharper error and the two uncut limits hold uniformly there.

## The cofactor measure on a center fiber

The same pressure argument also improves the [two-center covariance estimate](separated_center_ward_covariance.md) in cofactor units. Let $F_1$ be the product of the skew singular pairs of the Majorana matrix omitting the smallest pair, and let $\nu$ be the positive probability proportional to $F_1e^{-\beta E}$. For fixed links in temporal gauge the [coherent gluing formula][source] expresses each coordinate two-row cofactor as a Fock trace, with unitary temporal transports and at most two bare bounded pins in their prescribed order. At coincidence it uses the single coherent density with its ordered creation and annihilation factors. Hence each entry has absolute value at most $C2^{6N^3}\prod_t\|F(U_t,m)\|$. The operator norm of that cofactor matrix is $F_1$, by skew singular decomposition, also at zeros by continuity. Its dimension $12V$ gives the same bound times $12V$. Conversely $F_1\ge|\operatorname{Pf}(CD_m)/\operatorname{Pf}C|/13$ by the Wilson norm bound. In particular its partition is at least $Z_m/13$.

The coarse bounds give $\mathbb E_\nu E/V\le C/\beta$ by the same half-stiffness argument. The rooted spatial comparison therefore applies under $\nu$ itself. With $\mu$ the pure Wilson probability and $H$ the relative entropy, the identity $H(\nu\mid\mu)=\mathbb E_\nu\log F_1-\log\mathbb E_\mu F_1$ gives
$$
 V^{-1}H(\nu\mid\mu)\le C(\beta^{-1/4}+N^{-1}).
$$
For the number $n_-$ of nonpositive fundamental half-traces in one plane orientation, the pure subset bound gives $\log\mathbb E_\mu e^{\beta n_-/4}\le V\log(1+2^{3/2}e^{-\beta/4})$ by expanding the product. Translation and the entropy inequality imply $\Pr_\nu(q_P\le0)\le C\beta^{-5/4}$. Since $F_1$ is constant on a center fiber, both conditional Wilson replicas have that marginal. Their relative face sign can differ at $P$ only if one of their half-traces is nonpositive. The two-copy covariance identity thus bounds the mean absolute conditional covariance of any probe and sink center signs by $4C\beta^{-5/4}$ on the entire cap. This last estimate uses the integral of $F_1$ as its unit; (1) uses $Z_m$.

The remaining B08 endpoint test needs the sign of the adjoint-field integral at the scale of the actual signed determinant together with control of the comparison error at that scale. Equation (1) supplies an absolute error at the indicated thermal scale.

[Exact checks](check_adjoint_ward_insertions.py). Distinct internal OpenAI Codex AI reviewers `scope_review` and `transfer_review` checked (2), the two frames, the tail split, both independent histories and the scope of the center-invariant comparison. Both independently checked the quantitative slice tilts and the recurrence. The former checked the routed pressure improvement and supplied the cofactor entropy bound. The latter supplied the angular-interval electric moment estimate and the positive-mass seam comparison. The local replay checks 96 oriented center identities, four noncommuting orderings, 377 Haar character series coefficients, 150 compressed trace inequalities and the two Gaussian moments. The endpoint pressure, routed pressure, distinct electric contacts, full spatial Ward calibration and separated center covariance replays also passed with `python3 -I -B`.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/639183ec5931435660d85ccefce724df9a5a48e0
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L153-L169
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L70
[ibp]: ../../stage45_wilson_signed_magnetic_20261128/signed_thermal_electric_difference.md
[ordering]: ../ward/TEMPORAL_LEAF_JOINED_SCALAR_TRANSPORT.md
[pins]: ../ward/NEAR_POLE_SPATIAL_SUM_AND_MARKED_MASS_RESPONSE.md
[words]: ../../stage45_wilson_signed_magnetic_20261128/signed_uncut_electric_source_words.md
[bessel]: ../ward/TWO_ELECTRIC_KINETIC_CONTACT_SPECTRUM.md
[norm]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_slice_gluino_hierarchy.md#L12-L23
[pure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/pure_su2_pressure_ratio.md
[source]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_20261124/sources/physical_resolution_transfer_bound.md#L33-L73
[temporal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md#L31-L56
[besselbound]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e06f7e5fc21501a25af30fe8ba3a90ac63f25271/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md#L47-L56
