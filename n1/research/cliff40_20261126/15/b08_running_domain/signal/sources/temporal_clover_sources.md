# The temporal clover and the full gluino source integral

Use the original compact $SU(2)$ Wilson lattice with $V=N^4$, $N\ge3$, $\beta=4/g^2$, $0<g\le1$ and real bare mass $|m|\le1/2592$. Gauge links are periodic, the adjoint Majorana field is periodic in space and antiperiodic in time. Write $Z_m$ for its positive thermal partition and $d_C\lambda$ for the Berezin measure oriented by the unitary charge matrix $C$. The spatial and temporal clovers, full supercurrent, and odd variation $Q_\xi$ have the normalization of [the Wilson Ward identity, Eqs. (1)–(5), (15)–(21)](../stage30_20261124/wilson/ward/current_and_ward.md). The positive thermal trace exists also when individual spacetime Pfaffians have either sign. The [electric transfer estimate](../wilson_signed_electric_flux/README.md) supplies the input for §1.

**Results.** On the entire signed interval the expectation of the squared temporal clover is bounded above by $3/\beta+C_1/\beta^2$. For every fixed $A\ge0$ and $m\ge-A/V$ in that interval, the complete two-current Berezin coefficient, with either electric or magnetic curvature at either insertion, has a uniform absolute gauge-integral bound after both $1/g$ factors. The bound allows any fixed number of additional bounded local gluino rows and any bounded spacetime gauge spectator. Under the running-coupling and spectral hypotheses in §4 this extends to a negative interval of order $g^2$, and a separated odd cluster satisfies an explicit decay estimate. Sections 5–7 treat the separated two-current function at arbitrary signed mass, all fixed curvature powers on the running window, and a boundary term with a local SUSY ghost profile.

## 1. The exact temporal transfer insertion

Use temporal gauge with the seam placed away from the displayed links or kept in the final Gauss projection. For time slices $t-1,t,t+1$ denote the respective sets of spatial links by $W,U,V'$. At site $x$ let $e=(x,i)$ and $b=(x-e_i,i)$ denote the outgoing and incoming positively oriented spatial bonds. With $T_j=-i\sigma_j/2$ and $Q=q_0 I+2q^jT_j$, the temporal clover $F_{0i}^j$ is half the sum of the $q^j$ of
$$
 V'_e U_e^{-1},\quad U_e W_e^{-1},\quad W_b^{-1}U_b,\quad U_b^{-1}V'_b .
$$
Let $D_i^j=L_e^j+R_b^j$, with $L,R$ the skew derivatives of multiplication by $\exp(sT_j)$ from the left or right. Differentiating the outgoing and incoming Wilson kernels on the future slab multiplies them by $\beta q^j/2$ in the respective color frames. For the positive kinetic convolution $K$, spatial plaquette multiplication $v$ and canonical Fock density $F_{\rm can}$, write $T=K^{1/2}vF_{\rm can}K^{1/2}$. If $O^j$ is a local gluino insertion at the middle slice, replace $F_{\rm can}$ by its **joint** Berezin source $F_{\rm can}[O^j]$ to obtain $T_{O^j}$. Both half-clovers together insert
$$
 \frac1\beta\sum_{j\,\mathrm{colors}}(D_i^jT_{O^j}+T_{O^j}D_i^j). \tag{1}
$$
This includes time-dependent compact links and any spatial-link dependence of the gluino coefficient.

For two identical electric clovers at one site the derivative of $q^j$ contributes a central contact on each common bond. For example the symmetric part of $L^j q^k(V'_e U_e^{-1})$ is $-q_{0,e}\delta_{jk}/2$. Write $R_e$ in the next display for the **central multiplier** with eigenvalue $1+\partial_\beta\log\lambda_l(\beta)$ on bond $e$ of spin $l/2$, and likewise on $b$. Its kernel after multiplication by $K$ is $q_{0,e}K$ by differentiation. With $P$ the Gauss projection, tracing the same-slab second derivatives and the two opposite-slab terms gives
$$
 \langle |F_{0i}|^2\rangle_m=
 \frac3\beta\left(1-\langle 1-\operatorname{tr}_{\bf2} U_{0i}/2\rangle_m\right)
 -\frac{2}{\beta^2Z_m}
 \sum_{j\,\mathrm{colors}}\left[
 \operatorname{Tr}\big(P T^N(D_i^j)^\dagger D_i^j\big)
 +\operatorname{Tr}\big(P T^{N-1}(D_i^j)^\dagger T D_i^j\big)\right]. \tag{2}
$$
The central term before translation averaging is $3\langle R_e+R_b\rangle/(2\beta)$. Both subtracted terms are positive by the squared Hilbert–Schmidt norm; in the second, $T$ acts on the full kinematic space between the two color generators. The factorial decay of the convolution eigenvalues permits finite representation cutoffs followed by trace-norm limits at each fixed lattice. Equation (10) of the electric-flux proof gives the claimed upper bound. Positivity of an integrated thermal trace does not give a lower bound on this signed spacetime scalar. The [operator review](operator_review.md) derives the shared-slab correction also for different spin-color insertions and adjacent time labels.

For the full current and full magnetic-plus-electric gluino probe $\bar\lambda\gamma(F)$, the Dirac-equation contact at $x=y$ is exactly $-I_4\langle\sum_{\mu<\nu\,\mathrm{planes}}|F_{\mu\nu}|^2\rangle_m$. The scalar follows by Clifford multiplication; spatial inversion kills the averaged pseudoscalar. This is a polynomial Berezin identity through every Pfaffian kernel. [Full spin and contact signs](../stage35_20261124/currents/positive_mass_contact.md)

## 2. Domination of the physical source polynomial by a displaced mass

Write $D=D_W(m)$ and take $m'=|m|+1/V$, $D'=D_W(m')$, $\delta=m'-m$, $H'=\operatorname{Re}D'=K_{\rm s}+m'I$, where $K_{\rm s}=\tfrac12\sum_{\mu\,\mathrm{axes}}(T_\mu-I)^\dagger(T_\mu-I)$ is the *spacetime* covariant scalar Wilson form with the spin seam. For a matrix of $2k$ possibly gauge-dependent rows $R$ acting on the full site–spin–color field, denote by $P_{m,R}$ the unnormalized Berezin integral with the ordered product of all $2k$ rows. The rows are kept fixed when a mass in the comparison changes. At every gauge field,
$$
 |P_{m,R}|\le
 \frac{\operatorname{Pf}(CD')}{\operatorname{Pf}(C)}
 (1+\delta/m')^k
 \prod_{j\,\mathrm{rows}}\|R_j (H')^{-1/2}\|_2 . \tag{3}
$$
The prefactor in (3) is positive. For a source of order zero this includes $|\operatorname{Pf}(CD)/\operatorname{Pf}(C)|\le\operatorname{Pf}(CD')/\operatorname{Pf}(C)$.

Indeed $B=DD'^{-1}=I-\delta D'^{-1}$ is a contraction: $\|D'v\|^2-\|Dv\|^2=2\delta\operatorname{Re}\langle v,D'v\rangle-\delta^2\|v\|^2\ge0$, since $0\le\delta\le2m'$. The Wilson Majorana transpose identity $D'^TC=CD'$ implies that $CB$ is skew-symmetric. Its unitary skew normal form, and unitarity of $C$, imply that the singular values of $B$ occur in equal pairs. Order these increasingly as $b_1,b_1,b_2,b_2,\ldots,b_{6V},b_{6V}$. The absolute Pfaffian ratio between the two masses is $\prod_h b_h$.

First suppose $B$ is invertible. The bound $\|(H')^{1/2}D'^{-1}(H')^{1/2}\|\le1$ follows by writing its inverse as identity plus a skew-Hermitian matrix. The exact identity
$$
 D^{-1}=D'^{-1}+\delta D'^{-1}B^{-1}D'^{-1}
$$
now bounds the decreasing singular value of index $2h-1$ of the skew covariance $(H')^{1/2}D^{-1}C^{-1}(H')^{T/2}$ by $1+\delta/(m'b_h)$. Here $H'$ is real symmetric, acts trivially on spin, and commutes with $C$. The singular-value estimate uses $s_j(X+Y)\le\|X\|+s_j(Y)$ and the two end factors have norms bounded by $(m')^{-1/2}$ before including $\delta$. Each singular value of the skew covariance is also repeated twice. On the $2k$-row compression, the determinant bound on the $2k$th exterior power, followed by its square root, costs at most the product of the largest $k$ paired singular values and the product of the row norms in (3). Multiplying by the vacuum Pfaffian ratio cancels all inverse powers of $b_h$ since $0<b_h\le1$. Wick's formula with the prescribed Majorana ordering gives (3). For a singular matrix, continuity in the real mass of the source polynomial and of the strictly massive reference yields the same result. Antisymmetry makes every odd coefficient zero.

For a row at one site the last factor in (3) is at most $C\|R_j\|_2$ uniformly. To see this, expand the heat kernel of $K_{\rm s}$ in nearest-neighbor paths. All transports have norm one, including the temporal seam. Taking absolute norms pathwise gives the periodic scalar heat kernel, and Laplace integration therefore bounds the norm of the diagonal block of $(H')^{-1}$ by
$$
 \frac1V\sum_{p\,\mathrm{periodic\ momenta}}
 \frac1{m'+2\sum_{\mu\,\mathrm{axes}}\sin^2(p_\mu/2)}\le C . \tag{4}
$$
The zero momentum term is at most one. For nonzero integer momenta in the centered zone, the denominator is at least $c|n|^2/N^2$. Shells of integer radius $h$ have at most $C(1+h)^3$ points. Their sum after multiplying by $N^{-2}$ stays bounded. A row of fixed finite support costs at most $C$ times its sum of sitewise Euclidean norms. There is no requirement that the sites of different rows be close.

The ratio of the two **integrated** partitions is controlled in the canonical transfer. In the Fock density the middle eigenvalues are products of spatial Wilson eigenvalues over at most $6N^3$ empty modes. Increasing the mass by $\delta$ increases each factor by a ratio at most $1+\delta/(1+m)$; the two triangular congruence factors are identical. Positive transfer min–max thus gives
$$
 \frac{Z_{m'}}{Z_m}\le \left(1+\frac\delta{1+m}\right)^{6V}.
 \tag{5}
$$
The proof uses the same scalar and mass Jacobian conventions as [the canonical density](../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md). The comparison covers $0<m'\le1/2592+1/81<1$: the spatial Wilson eigenvalues are positive throughout and $\|D'\|\le8+m'<9$. For $m\ge-A/V$ one has $V\delta\le 1+2A$, so (5) is uniform in $N,g,m$ for fixed $A$. The comparison mass and its probability measure enter only the upper estimate. The source on the left of (3) has the original target mass.

## 3. Both curvature factors and temporal gluino spectators

At the comparison mass the whole spacetime marginal is positive. For either spatial or temporal plane $\mu\nu$, apply the pressure chord directly to the **spacetime** Wilson sum of $u_p=1-\operatorname{tr}_{\bf2}U_p/2$ over that orientation. The positive vacuum Pfaffian is bounded by $9^{6V}$, while its unperturbed thermal partition is at least $e^{-18V}Z_{\rm g}$ for $m'\ge0$. Tilting by $+\beta\sum_p u_p/2$ in the exponent halves that orientation's coupling. The rotated **pure** transfer ratio is at most $2^{3V/2}$ by the [single-plane convolution bound](../wilson_signed_magnetic_contact/README.md#3-the-upper-bound-at-the-same-scale). Hence $\langle u_p\rangle_{m'}\le C/\beta$ for every plane. The clover quaternion formula and $|\operatorname{Im}U_p|^2\le 2u_p$ give $\langle|F_{\mu\nu}|^2\rangle_{m'}\le Cg^2$ for all six clovers.

Suppose $s\in\{0,1,2\}$ specified rows of a $2k$-row term each have site norm bounded by a constant times the modulus of one clover. The other rows have bounded site norms and fixed support sizes. All bounds here also allow bounded gauge parallel transports in the rows and arbitrary bounded measurable spacetime gauge spectators $J$. Multiplying (3) by $|J|$ and integrating (4)–(5), Cauchy–Schwarz in the comparison probability for the two designated clovers gives
$$
 \frac1{Z_m}\int dU\ e^{-S_W/g^2}\,|J P_{m,R}|
 \le C_{k,A}\|J\|_\infty\,g^s ,
 \qquad m\ge-A/V . \tag{6}
$$
Constants include the stated row bounds. The clovers may coincide or involve complementary spacetime planes. The same proof applies to $s$ external clover factors multiplying bounded rows. At positive or zero original mass the positive-measure small-ball pressure bound of the [magnetic proof, §2](../wilson_signed_magnetic_contact/README.md#2-the-lower-tail-and-the-lower-bound) applies verbatim to temporal planes as a spacetime tilt. Thus $cg^2\le\langle|F_{0i}|^2\rangle_m\le Cg^2$ there.

In (6) take one full $S_\mu=\gamma(F)\gamma_\mu\lambda$ and the full $\bar\lambda\gamma(F)$ probe. Finite spin and color expansions give a uniform bound for the absolute integral after dividing both by $g$, with additional fixed local gluino spectators of any even total source degree. For $Q_\xi(\bar\lambda\gamma(F))/g$, differentiating the gluino gives a two-curvature term divided by $g^2$. Differentiating a leaf gives a finite sum of two-gluino terms with bounded transports and coefficients bounded by $C\|\xi\|_\infty$ because $Q_\xi U$ contains a factor $g$. Thus the normalized single-probe variation also obeys a uniform absolute bound with the same additional spectators. The product rule includes both endpoints of temporal links and retains their thermal seam sign. This bounds individual terms in the actual Ward calculation; it does not establish cancellation of the Wilson defect or conservation of a current.

## 4. Local rows near the signed spectral threshold

For clarity state the spectral input exactly. Put $u=g^2/146279772979200$, $b=m+u>0$, and $\eta=N^4\exp[-1/(1016064u^2)]$. Assume $N>2\lceil u^{-1/2}\rceil+2$, $Vu\ge1$ and $\eta<1/4$. The common good event in [the Ward mass proof, §§4–5](../wilson_compact_ward_root/README.md#5-a-bound-on-the-whole-odd-thermal-subspace) has $K_{\rm s}>uI$ for every spin seam. Its complement costs at most $\eta$ under each nonzero absolute law of a **bare coordinate minor** or the vacuum. The per-link quaternion polynomial degree of those coefficients is at most four even at nonzero source order: the rank-two spin projectors in the link hopping exponential leave the minors of two copies of the adjoint rotation as functions of that link. [Degree-four calculation and probability estimate](../wilson_compact_ward_root/ward_review.md)

Even at signed mass the **absolute vacuum law**, normalized by $Z_{\rm abs}$, gives $\mathbb E_{\rm abs}|F_{\mu\nu}|^2\le Cg^2$ for all six planes. Indeed its unmodified partition is at least $Z_m\ge [e^{-18}(1-1/2592)^6]^V Z_{\rm g}$, the absolute Pfaffian is bounded by $9^{6V}$, and the ordinary positive-law pressure estimate of §3 applies. On the good set the original Pfaffian has positive orientation all the way from $m$ to positive mass. Hence $Z_m\ge(1-2\eta)Z_{\rm abs}$.

The loss in the local inverse close to $m=-u$ depends on the local spectral weight. On the good event put $H_m=K_{\rm s}+mI$. At each site,
$$
 \| (H_m^{-1})_{xx}\|\le C\left(1+\frac{u^2+V^{-1}}b\right). \tag{7}
$$
To prove this, the spectral projector of $K_{\rm s}$ below $2u$ is bounded in positive operator order by $e^2\exp(-K_{\rm s}/u)$. Its diagonal block norm is at most $C(u^2+1/V)$ by heat-kernel domination as in (4). Explicitly, in one coordinate the periodic Gaussian momentum sum divided by $N$ is bounded by $C(N^{-1}+\sqrt u)$ by the integral test; take its fourth power. Below $2u$ the inverse costs at most $1/b$. Above $2u$ we have $K_{\rm s}+mI\ge K_{\rm s}/2$, and $1/s\le2/(s+1/V)$ for eigenvalues $s>2u$. Equation (4) controls this second piece. This proves (7).

The same bound holds with a factor two for $(H_m-bI/2)^{-1}$. For a real lattice function $f$ increasing by at most $\log(1+b/16)$ per nearest-neighbor link in absolute value, the Wilson hopping formula gives $\|e^f D e^{-f}-D\|\le8(e^{\log(1+b/16)}-1)=b/2$. Choose $f$ to be $\log(1+b/16)$ times the periodic graph distance from $y$. The Hermitian part of the conjugated operator dominates $H_m-bI/2>0$. Use the accretive contraction in this latter metric and (7) on each external row. Undoing the conjugation gives
$$
 \|(D^{-1})_{xy}\|
 \le C\left(1+\frac{u^2+V^{-1}}b\right)
            (1+b/16)^{-{\rm dist}(x,y)} . \tag{8}
$$
The distance is counted in lattice edges, including across the spin seam.

For the sources of (6), let $d$ be the distance between two collections partitioning all the row supports, each containing an odd number of rows; without this condition set $d=0$. At least one factor crosses the two collections in every pairing. Apply (8) to that factor and (7) with accretivity to the others, keeping the clover coefficients. On the good set the gauge integral of their product costs at most $Cg^s$ in the absolute vacuum law. On the bad set expand all rows into coordinate minors first, bounding their gauge coefficients by their compact suprema. Each such minor has absolute bad integral at most $\eta/(1-\eta)$ times its absolute good integral. The same crossing applies to its good integral; unlike on the original good set the unused curvature factors now cost only their suprema. This argument never divides by a vanishing polynomial. Therefore
$$
 \frac1{Z_m}\int dU\ e^{-S_W/g^2}|JP_{m,R}|
 \le C_k\|J\|_\infty
 \frac{g^s+\eta/(1-\eta)}{1-2\eta}
 \left(1+\frac{u^2+V^{-1}}b\right)^k
 (1+b/16)^{-d}. \tag{9}
$$
Here the number and sizes of the supports are fixed. On $g_N^2=K_0/\log N$ with fixed $K_0>0$ the small probabilities absorb the factors $g^{-s}$. In particular the canonical two-curvature bound is uniform down to $m\ge-u+c u^2$ for every fixed $c>0$ and all sufficiently large $N$. For odd clusters separated by a fixed positive fraction of the box, the canonical absolute coefficient in this window decreases faster than every inverse power of $N$. A critical trajectory with sustained odd propagation must leave this range. No lower bound on the physical critical bare mass follows.

## 5. An all-mass comparison for separated currents

Let $Z_1$ denote the original partition with antiperiodic time. Let $Z_2$ have an additional antiperiodic spin seam in one spatial axis; it is independent of which such axis is chosen by cubic symmetry. Both are positive ordinary thermal partitions when quantized in the original time direction. For any fixed spin components of two local curvature–gluino insertions $S,O$ (including the full current and probe in §3),
$$
 \frac{|\langle S(x) O(y)\rangle_m|}{g^2}
 \le C\,\frac{Z_2}{Z_1},\qquad 3\le d_t\le N-3 . \tag{10}
$$
Here $d_t$ is the forward separation of the center times; the spatial positions are arbitrary. This compares **normalized correlations**, whereas (6) and (9) bound the absolute gauge integral of a complete minor.

It suffices to take one curvature plane per insertion. Represent each bare insertion by its two-step kernel $W_S$ or $W_O$ between the original-time slices immediately before and after its center, splitting the endpoint spatial multiplication weights as in the physical transfer construction. This applies to an electric clover and includes an unmarked transfer on either side for a magnetic insertion. The one-slice gluino coefficient uses the coherent Berezin map. The half-link kernels with a bounded compact clover and the finite Fock factors define bounded operators at each fixed cutoff. The two-step kernels are physical after the color contraction. The numerator is the trace of $W_S T^{d_t-2}W_O T^{N-d_t-2}$ in the matching end-slice transfer convention. Hilbert–Schmidt Cauchy–Schwarz, splitting each intervening positive transfer power into two halves, bounds the normalized absolute value by the geometric mean of
$$
 Z_1^{-1}\operatorname{Tr}\big(W_S T^{d_t-2}W_S^\dagger T^{N-d_t-2}\big),\qquad
 Z_1^{-1}\operatorname{Tr}\big(W_O^\dagger T^{d_t-2}W_O T^{N-d_t-2}\big).
$$
Each is nonnegative in the original Hilbert space. Reversing the two-step kernel reverses its leaf paths and applies the transfer reflection to the single gluino row. The original reflection maps the coherent annihilation and creation rows into each other with a unitary spin change. The adjoint thus has the same spatial base and the same curvature plane, with the reflected row and orientation signs. This use of adjoints does not require a reflection symmetry of an arbitrary pair of different sources. [Transfer reflection and the exact source map, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

In each of the two traces independently, quantize along a spatial axis $j$ outside that trace's curvature plane. The two reflected gluinos and both entire clovers lie on a **single** $j$ slice. The old antiperiodic time becomes a spatial sign; the old periodic $j$ boundary produces a parity insertion in the trace. Removing that unitary in the absolute estimate costs $Z_2/Z_1$. More explicitly, at fixed links the joint two-gluino source operator has norm at most $C |F(x)||F(y')|$ for the reflected copy $y'$ of $x$, by the [same-slice source estimate](../stage35_20261124/sources/physical_resolution_transfer_bound.md). Parity commutes with the scalar multiplication by the two clover norms. Pull the two scalar norms out before estimating the trace by the operator norm, using positivity of the ordinary $j$-axis slice state. Cauchy–Schwarz on that slice and the magnetic estimate with the real unitary spatial seam bound its mean by $Cg^2$. This proves (10). Constants absorb the finite spin and color sums. Rotation also gives $|\langle|F_{0i}|^2\rangle_m|\le Cg^2 Z_2/Z_1$ for all signed masses. The ratio is unestimated on a candidate critical trajectory. Neither the unscaled point-source bounds nor (10) imply a nonzero continuum correlation of the dimension-$7/2$ current.

[Independent operator and source review](operator_review.md) · [Independent rotation and contact review](rotation_review.md) · [Finite replay](verify_sources.py)

## 6. Arbitrary curvature powers in the running thermal measure

Write $Z_s$ for the partition with antiperiodic gluinos on $s$ axes including the original time axis and periodic gluinos on the others. The actions are isotropic, so permutations with the corresponding spin lifts give the same $Z_s$ at fixed $s$. Use all four antiperiodic axes first. An elementary plaquette is a spatial multiplier when quantizing in any axis outside its plane. Its one-plaquette law is therefore positive even at negative mass. For $0\le t\le2$ its tail satisfies
$$
 \Pr_4(u_p\ge t)\le \exp\{6^4(D_0+\tfrac32\log2)-\beta t/2\},\qquad
 D_0=\log[9^6e^{18}(1-1/2592)^{-6}]. \tag{11}
$$

Put the plaquette strictly inside a box of three lattice steps in each axis. In the chosen transfer direction let $A$ be an $L$-step marked slab with unmarked end weights, initially $L=3$. Its adjoint is the reflected slab: real spatial multipliers reverse in order and temporal kernel multipliers interchange their two spatial-link arguments. For $2L\le N$, Hilbert–Schmidt Cauchy–Schwarz with $T^{(N-2L)/2}A$ and $T^{N/2}$ gives
$$
 |\operatorname{Tr}(A T^{N-L})|^2\le Z_4\operatorname{Tr}(AA^\dagger T^{N-2L}).
$$
Disseminate the mark by doubling until $L=3M$, where $M$ is the largest power of two not exceeding $N/3$. Repeat in the other axes. Marks remain strictly interior in each fresh axis, also when the unmarked periodic arc has odd length. There are $M^4\ge V/6^4$ distinct marked plaquettes, all with the same orientation up to reversal. On their common event spend half the action on that orientation to gain $e^{-\beta t M^4/2}$. The remaining pure partition costs at most $2^{3V/2}Z_{\rm g}$, the absolute Pfaffian costs at most $9^{6V}$, and the original canonical denominator bound holds for every real unitary spatial spin seam. Taking the $M^4$th root proves (11).

To recover the **original absolute vacuum law**, use the common event of §4. The pointwise log ratio of the two unnormalized good-field vacuum Pfaffians has magnitude at most $E_N=384N^4e^{-Nb/16}/(Nb)$ by [the trace polynomial estimate, Eq. (11)](../wilson_compact_ward_root/README.md#5-a-bound-on-the-whole-odd-thermal-subspace). Both vacuum absolute laws give the bad set probability at most $\eta$, and both are positively oriented on its complement. Conditioning first on that complement, and subtracting the bad signed contribution in the four-antiperiodic measure, gives
$$
 \Pr_{\rm abs,1}(u_p\ge t)
 \le \eta+\frac{e^{2E_N}}{1-\eta}\,[\Pr_4(u_p\ge t)+\eta].
 \tag{12}
$$
For $g_N^2=K_0/\log N$ and $b\ge c u^2$ with fixed positive $K_0,c$, $E_N$ is bounded and $e^{2\beta}\eta\to0$. Integrating (12) against $\theta\beta e^{\theta\beta t}$ gives a uniform bound on $\mathbb E_{\rm abs,1}e^{\theta\beta u_p}$ for each $0<\theta<1/2$. The constant from the good exponential tail involves $\theta/(1/2-\theta)$; the integration of the constant bad tail ends at $t=2$. Since $|F_{\mu\nu}|^2\le2\sum_{p\,\mathrm{four\ leaves}}u_p$, convexity of the exponential gives
$$
 \sup_N\mathbb E_{\rm abs,1}\exp(\theta\beta |F_{\mu\nu}|^2/8)<\infty
 \tag{13}
$$
along the indicated sequence from sufficiently large $N$. Thus all fixed powers of $|F_{\mu\nu}|/g$ have bounded moments, in every plane. Hölder applies to any fixed number of clover factors at arbitrary sites, including coincidences. In (9) this replaces $s\le2$ by **any fixed number $s$** on this running window. The bad-set contribution still costs $\eta/g^s$ after canonical normalization. The same reasoning applies to a fixed local source polynomial by expanding into its finite list of ordered monomials. This proves the bound on the full source coefficients in the original thermal law, including the absolute value *after* Grassmann integration.

As an application of (9), take a local spinor profile equal to a constant commuting SUSY ghost on an interior cube and zero outside a larger cube contained in a single thermal coordinate patch. Its discrete derivative is supported on the boundary shell. For a sharp cube of lattice radius $R<N/4$, that derivative is bounded by the ghost norm and has at most $C(R+1)^3$ nonzero links. If the other local insertions have odd total gluino number and are supported in a fixed central box, the current-to-probe term in the smeared Ward identity, with canonically normalized curvature factors, is bounded by
$$
 C(R+1)^3(1+b/16)^{-(R-C_0)}
$$
in the running window of (13); $C_0$ accounts for the fixed supports and point splitting. On $R=\lfloor N/8\rfloor$ it vanishes faster than every inverse power of $N$ for all four spinor components, including after any fixed field-dimension rescalings. The profile defines a section with the thermal seam sign. The action variation still contains local Wilson and mass defects. This proves decay of a boundary term on a mass window excluding propagating odd sources. It does not build the supersymmetry quantum master action or a nontrivial conserved charge.

## 7. A weaker spin free-energy hypothesis for the separated full current

In (10) the spin ratio can be raised to a power that tends to zero. In the same signed mass interval, for $4\le d_t\le N-4$,
$$
 \frac{|\langle S(x)O(y)\rangle_m|}{g^2}
 \le C\left(\frac{Z_4}{Z_1}\right)^{16/N}. \tag{14}
$$
Thus $\log(Z_4/Z_1)\le C_0 N$ suffices for this bound on a candidate mass trajectory. Such a free-energy estimate at the interacting critical mass is open.

Place each single-plane source at the center of a block of four steps with all its links interior. Use the two-source Hilbert–Schmidt inequality of §5 with strip width four. For either repeated-source trace in that estimate, the transfer eigenbasis gives a sum of nonnegative terms of the form $|W_{ij}|^2\lambda_j^{d_t-4}\lambda_i^{N-d_t-4}$, where $W$ is the four-step source kernel and $\lambda_i$ here denotes a physical transfer eigenvalue. Hölder makes this sum log-convex in $d_t$. Its maximum on the interval occurs at an endpoint, yielding one adjacent marked block $WW^\dagger$ or $W^\dagger W$ of length eight with an unmarked complement. Repeat the doubling inequality of §6 in the original time. If $M$ is now the largest power of two not exceeding $N/4$, the bound for each **individual source** is the $M$th root of the normalized trace of $M$ ordered reflected copies along time.

Replicate in each remaining axis. When quantizing along a previously periodic axis, the original numerator contains parity on its unmarked exterior. In the first doubling, its unitary norm preserves the Hilbert–Schmidt bound; the positive reference trace is the ordinary transfer partition $Z_{s+1}$. Dividing by the input $Z_s$ costs $Z_{s+1}/Z_s$ once before taking the roots inherited from the earlier axes. Subsequent doublings proceed with the ordinary trace. All marked rows remain interior to their fresh four-step slabs. Reversing the entire ordered polynomial uses the Majorana transfer adjoint, including the Grassmann ordering. After the four axes each source has $M^4$ disjoint reflected copies, including across the periodic boundary. The original bound incurs, per source, $\prod_{s=1}^3(Z_{s+1}/Z_s)^{1/M^s}$.

At a fixed gauge field extract the clover modulus from each of these rows. The remaining rows have uniformly bounded norm and disjoint site supports, so their combined matrix has bounded operator norm. The full Berezin coefficient with these rows is, up to orientation and order, the Pfaffian of the skew matrix with diagonal blocks $CD$ and zero and off-diagonal blocks $R^T,-R$. Its dimension is at most $13V$ and its operator norm is uniformly bounded. The absolute integral therefore costs at most $C^V$ times the product of the clover moduli, also at Pfaffian kernels. On each marked block, $|F|\le(2\sum_{p\,\mathrm{leaves}}u_p)^{1/2}$. Spending half the Wilson action on disjoint leaves bounds the product by $(C/\sqrt\beta)^{M^4}$ times the pure weight at half coupling. The pure partition comparison on all six orientations costs $2^{9V}$; the canonical lower bound on $Z_4$ from §6 again applies. The $M^4$th root absorbs every $C^V$ since $V/M^4\le8^4$. The resulting factor is $Cg$ per original source. Finally, $0<Z_s\le Z_{s+1}$ follows from positive quantization along an existing antiperiodic axis and the parity supertrace inequality along the new axis. The two sources together therefore cost at most $(Z_4/Z_1)^{2/M}$, and $M>N/8$. This proves (14). For $8\mid N$, Schatten Hölder with the even exponent $N/4$ directly replicates the entire time period in each axis, improving $16/N$ to $8/N$. [Detailed trace and reflection check](rotation_review.md)

For the four-antiperiodic regulator all the spin ratios in this argument equal one because each directional transfer is already ordinary. A fixed local curvature–gluino polynomial strictly inside a fixed-size block can then be bounded directly by doubling in each axis and the same complementary Pfaffian estimate. Having $s$ curvature factors in each copy costs $C_s g^s$, by maximizing $z^{s/2}e^{-\beta z/2}$ for the block's plaquette sum $z$. For two sources with disjoint time strips the preceding Hilbert–Schmidt endpoint argument applies. These auxiliary estimates concern signed correlations. Equations (6), (9), (12) and (14) specify separately what is proved for the original spin structure.

[Heat and odd-cluster review](heat_review.md) · [Reflection and curvature-moment review](chessboard_review.md)

## 8. The spin free energy as a separated local correlation

The hypothesis of (14) has an exact test in positive physical time quantization, valid for either sign of the bare mass. For one additional spatial spin seam choose two parallel cuts of that axis at periodic distance $\lfloor N/2\rfloor$. Multiply the forward and reverse *fermion* hoppings across the first cut by $a\in[-1,1]$ and across the second by $b'\in[-1,1]$. Leave the gauge action and temporal hoppings fixed. Write $Z(a,b')$ for the partition with the already chosen $s$ antiperiodic axes. The modified spatial shifts have norm at most one. Consequently the spatial Wilson matrix remains bounded below by $1+m$, and the canonical antisymmetric pairing has norm at most three. The usual positive Fock density and transfer trace therefore exist along the entire interpolation. The [uniform same-slice source bound](../stage35_20261124/sources/physical_resolution_transfer_bound.md) uses these same bounds on the shifts and their adjoints. It holds for each interpolated transfer.

Let $h_x$ be the derivative of the local Majorana action on the crossing spatial bond at $x$ with respect to its scalar multiplier, including both oriented hopping terms with their original coefficients. It is a bounded-coefficient two-gluino polynomial on one physical time slice. There are exactly $N^3$ such bonds on each cut, counting all times. From the normalized same-slice source bound, $|\partial_a\log Z(a,b')|\le C N^3$ uniformly. In particular $0\le\log(Z_{s+1}/Z_s)\le 2C N^3$ for every allowed signed mass. This suffices for equality of the bulk pressure densities in the large-period limit whenever either density converges.

A vertex sign change for the gluino between the two cuts sends $(a,b')$ to $(-a,-b')$ with unit Berezin Jacobian. The four corner partitions are $Z_s$ at equal signs and $Z_{s+1}$ at opposite signs. The fermion action is affine in these strengths with zero mixed bare derivative. At each finite cutoff differentiation under the original Berezin integral thus gives
$$
 \log\frac{Z_{s+1}}{Z_s}
 =-\frac12\int_{-1}^1 da\int_{-1}^1 db'\!
 \sum_{\substack{x\,\mathrm{first\ cut}\\y\,\mathrm{second\ cut}}}
 \left[\langle h_x h_y\rangle_{a,b'}
           -\langle h_x\rangle_{a,b'}\langle h_y\rangle_{a,b'}\right]. \tag{15}
$$
For equal times the first expectation uses the joint Berezin polynomial. Every normalized expectation in (15) uses the indicated interpolated physical thermal theory. Controlling the absolute value of the integrated sum by $CN$ for each of the three flips proves the hypothesis of (14). For example, an integral over $a,b'$ of the mean absolute connected correlation per pair bounded by $CN^{-5}$ suffices since there are $N^6$ pairs. No decay estimate for these separated even bilinears at the interacting critical mass is proved here.
