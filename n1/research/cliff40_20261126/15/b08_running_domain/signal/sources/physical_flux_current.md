# The original electric supercurrent in the thermal transfer

Use the compact untwisted Wilson–Majorana theory on the unfluxed $N^4$ torus, $N\ge8$, with antiperiodic time, periodic space, one adjoint gluino, Wilson parameter one, bare mass $|m|\le1/2592$ and coupling $0<g\le1$. Write $\beta=4/g^2$. The [current and probe](../stage30_20261124/wilson/ward/current_and_ward.md) retain all electric and magnetic clover leaves and both coherent components of the Majorana field. A canonically scaled insertion in this note is the bare curvature–gluino insertion divided by $g$; conversion to a physical dimension-$7/2$ continuum field still requires lattice-spacing factors and renormalization.

**Global SUSY variation of a gauge singlet.** In the original massless compact thermal trace, a centered spatial two-clover source and its spinor variation have different transition frequencies at nonzero axial lattice momentum in the fixed-period weak-coupling limit. At momentum $\pi/2$ seven separated time samples distinguish their normalized correlations with limits zero and one. At the thermal midpoint the two physical frequency laws each assign half their weight to two frequencies in this limit. At fixed spatial Fourier label their distance has the explicit leading coefficient in (64) when the continuum limit is taken afterward. At fixed period, any conserved charge implementing the tested lattice link variation must have an energy bound growing at least as the logarithm of the inverse coupling, by the positive trace comparison (65)–(67). The two-momentum mass optimization gives the sharp error (70) and the unique finite-box minimizer (71). [Compact residue and spectral proof (59)–(71)](thermal_pole_filter.md) · [Time-vector projection (49)–(53)](time_ghost.md) · [Covariant walk (54)–(56)](walk_ghost.md) · [Wilson pole test (57)–(58)](ghost_poles.md)

**Uniform bound at signed mass.** The [charge-preserving comparison, Eqs. (24)–(30)](screening.md) bounds the left side of (1) by an absolute constant independently of period and coupling throughout the stated mass interval. It applies directly on logarithmic running. The earlier sign, spin and heat-trace criteria below give other comparisons. The box proof keeps each exterior charge sector in the original physical trace. A logarithmic cutoff in link spin controls the physical transfer in operator norm, its same-spacing Hamiltonian resolvent, and traces with a fixed number of separated marked slots, including microscopic time separations. A joint-source calculation bounds the original two-current insertion on spatially disjoint supports at equal time. The static-charge estimate is uniform in the separation of bounded integer charges.

**Real time and the global SUSY ghosts.** In the infinite-time ground state followed by a spatial-volume subsequence at fixed spacing, the physical one-step transfer is injective on the complete bounded time-zero source algebra. Its spectral logarithm generates strongly continuous real time, and high harmonics of one elementary spatial square create states escaping every fixed energy interval. The finite-box real-time ground correlations converge on that same subsequence, uniformly on compact time intervals. On logarithmic running, finite angular matrices approximate each term of the original Wilson Ward identity and the ordered two-ghost variation, including coincident gluino contacts, to any prescribed inverse power for fixed local polynomial sources. For a single spatial square, its high harmonics and the coherent insertions of their original spinor variations have spectral energy concentrated at the same leading coefficient four. The odd statement uses the positive sum for the insertion and its adjoint at fixed bare coupling. A separate calculation gives the sharp large-spin cost of a marked electric bond and an adjacent static pair. [Square and its spinor variation (48)](square_ghost.md). [Infinite-volume Hamiltonian (44)](infinite_volume_time.md) · [Global ghost insertions (35)–(39)](ward_compression.md) · [Sharp electric and static costs (31)](sharp_flux.md)

**Separated original currents.** Write $Z_1$ for the physical partition, $Z_{\rm abs}$ for the gauge integral of the absolute vacuum Pfaffian, and $Z_2$ for the partition with one extra antiperiodic spatial axis. Let
$$
 h=N^{-1}\min\!\left\{\log(Z_{\rm abs}/Z_1),\log(Z_2/Z_1)\right\}.
$$
Both logarithms are nonnegative. For bare current/probe components $S(x),O(y)$ and forward time separation $3\le d_t\le N-3$,
$$
 \frac{|\langle S(x)O(y)\rangle|}{g^2}
 +\frac{|\langle |F_{0i}(x)|^2\rangle|}{g^2}
 \le C\left[1+\frac{h}{\beta\log^2(2+h/\beta)}\right]. \tag{1}
$$
Here $F_{0i}$ is the original temporal clover in one spatial direction. Only the second term is a coincident insertion. In particular either log loss bounded by $C\beta N$ suffices. A second result gives uniform estimates on the **unmodified** current with time-analytic bounded probes on every signed-mass trajectory, including $g^2=K_0/\log N$ for fixed $K_0>0$. A third estimate for separated unmodified currents uses normalized heat traces of the original physical transfer at shorter Euclidean periods.

On the same logarithmic trajectory §6 constructs finite physical transfer and source matrices with exponentially small error for fixed separated current products, and §7 gives the simultaneous norm-resolvent error $C N^{-4}$ at each original lattice spacing. Section 5 supplies a positive local contact for the electric kinetic part of the original supercurrent.

## 1. Placing the derivative on the physical time slice

Write $T=K^{1/2}vF K^{1/2}$ for the positive kinetic-centered transfer, where $K$ is the product of the central gauge convolutions, $v$ the spatial plaquette weight and $F$ the canonical Fock density. Traces below impose Gauss projection. For one coherent annihilation row of color $j$, let $c^j$ be the canonical site operator; the one-slice insertion is $c^jT$. Creation gives $Tc^{j\dagger}$. For fixed axis $i$, put $D_i^j=L_e^j+R_b^j$ for the two skew generators of left and right translations of the outgoing and incoming bonds at the source site. They commute with $K$ and with the canonical rows. The electric clover adds the derivative on either side of the coherent insertion with the same sign. Thus the annihilation insertion equals
$$
 \beta^{-1}\left(2JT-\sum_{j\,\mathrm{colors}}c^j[D_i^j,T]\right),
 \qquad J=\sum_{j\,\mathrm{colors}}c^j D_i^j . \tag{2}
$$
For creation its kinetic term is $-2TJ^\dagger/\beta$, and its commutator term is $\sum_{j\,\mathrm{colors}}[D_i^j,T]c^{j\dagger}/\beta$. The contracted $J$ acts within the gauge-invariant Hilbert space. In the remaining term $[D_i^j,T]=K^{1/2}(D_i^j(vF))K^{1/2}$. Differentiating $v$ costs at most $C\beta$ times a finite sum of neighboring spatial plaquette imaginary parts. Their squared norms have thermal expectation $\le C/\beta$ by the [spatial pressure bound](../wilson_signed_magnetic_contact/README.md#3-the-upper-bound-at-the-same-scale). Differentiating the spatial fermion hopping changes $F$ by a matrix with $\|F^{-1/2}(D_i^j F)F^{-1/2}\|\le C$ by the finite-rank relative coherent calculation. Polar decomposition of $(vF)^{1/2}K^{1/2}$ moves the resulting slice multiplication to the kinetic Hilbert space, with half a transfer on each side. After dividing the bare insertion by $g$, this commutator and the magnetic terms have both squared thermal norms at most $C$. The squared norms of an operator $X$ refer to the expectations of $X^\dagger X$ and $XX^\dagger$. The [calculation including charge frames, both orderings and the dense domains](current_review.md) gives the finite-rank derivative and the polar map explicitly.

For the positive thermal state $\rho=T^N/Z_1$ on the physical space, a product of two such operators at relative time fraction $s$ uses $\operatorname{Tr}(\rho^{1-s}X\rho^sY)$. Integer and half-step offsets of the kinetic, commutator and magnetic pieces in (2) are kept separately. Cauchy–Schwarz on the two matrix indices and $a^{1-s}b^s\le(1-s)a+sb$ bound its modulus by the product of the larger thermal root-mean-square norms for each insertion for all $0\le s\le1$. Disjoint original time strips entail no shared plaquette contact.

## 2. A sharper physical electric moment

The thermal probability of Peter–Weyl spin $l/2$ on any one spatial bond is $Q(l)=\operatorname{Tr}(\rho P_l)$, where $P_l$ is its orthogonal projector. The Wilson gauge reference probability is $p_\beta(l)=(l+1)^2\lambda_l$, with $\lambda_l=2e^{-\beta}I_{l+1}(\beta)/\beta$ and $I_{l+1}$ the modified Bessel function. The [physical pressure estimate, Eq. (5)](../wilson_signed_electric_flux/README.md#2-removing-the-marked-plaquettes) bounds the relative entropy $D(Q\Vert p_\beta)$ by an absolute constant.

Conditionally on $l$ under $p_\beta$, choose one magnetic weight uniformly among $-l,-l+2,\ldots,l$. Its moment-generating function at $t\in\mathbb R$ is $\exp[\beta(\cosh t-1)]$: evaluate the Wilson character expansion on $\operatorname{diag}(e^t,e^{-t})$, using factorial convergence. At least a quarter of those weights exceed or equal $l/2$. Applying the exponential Markov bound and minimizing at $t=\operatorname{arsinh}(L/(2\beta))$ gives
$$
 \Pr_{p_\beta}(l\ge L)\le4\exp\left[-\int_0^{L/2}\operatorname{arsinh}(u/\beta)\,du\right].
$$
The integral is at least $(L/4)\log(1+L/(4\beta))\ge cL\log(1+L/\beta)$. Layer integration gives a uniform exponential moment of a small positive multiple of $l\log(1+l/\beta)$ under $p_\beta$. Using bounded truncations in the entropy inequality yields
$$
 \mathbb E_Q[l\log(1+l/\beta)]\le C . \tag{3}
$$
This estimate uses the physical Gibbs state at the signed mass itself.

For clarity the second input to the Casimir estimate is a bound on individual probabilities. Repeating a kinetic projection in every original time step by Schatten Hölder gives
$$
 Q(l)^N\le\operatorname{Tr}_{\rm phys}[(P_l T P_l)^N]/Z_1.
$$
In the projected trace the affected temporal plaquette on every slab has kernel $(l+1)\lambda_l\chi_{l/2}$, bounded by $p_\beta(l)$. The original Wilson factors of these $N$ plaquettes are at least $e^{-2\beta N}$ in product. The resulting bound on $Q(l)$ is $p_\beta(l)\exp[2\beta+N^{-1}\log(Z_{\rm abs}/Z_1)]$.

Independently, remove the selected bond's spatial fermion hopping and its four spatial plaquette weights, keeping its kinetic convolution. The relative density cost per slice is between $e^{-C(1+\beta)}$ and $e^{C(1+\beta)}$ from the four bounded plaquettes and the relative two-row Fock estimate. In its spin-$l/2$ sector the detached bond supplies exactly the pair of static charges $V_{l/2}\otimes V_{l/2}^*$ to the complementary transfer. Insert those charges into the original graph and use the detached bond's spin-zero sector to bound this complementary partition by the full static partition divided by $\lambda_0^N$, times the reconnection cost. Quantizing along a perpendicular spatial axis represents both static temporal Wilson lines as spatial multiplications on one slice, of norm at most $(l+1)^2$ together. Removing the parity insertion there costs $Z_2$. The [charged trace and Gauss-sector comparison](tube_review.md) gives
$$
 Q(l)\le e^{C\beta}(l+1)^2\frac{\lambda_l}{\lambda_0} e^h . \tag{4}
$$
This inequality also follows for the sign branch from the preceding bound since $\lambda_0\le1$. The static source is retained in the comparison. An explicit positive charged complement in the review explains why a bondwise order bound by itself cannot discard this sector.

The Bessel series gives $I_{l+1}(\beta)\le(\beta/2)^{l+1}e^{\beta^2/(4(l+2))}/(l+1)!$, and the trivial representation's radial integral gives $\lambda_0\ge c\beta^{-3/2}$ by restriction to angles below $1/\sqrt\beta$. Thus for $l\ge C_0\beta$, (4) is at most $\exp[h-c l\log(1+l/\beta)]$ after increasing $C_0$. Set $L=C_1[\beta+h/\log(2+h/\beta)]$ with a sufficiently large constant $C_1$. Above $L$ the remaining tail is bounded by $C e^{-cl}$: for $h/\beta$ large, $\log(1+L/\beta)\ge c'\log(2+h/\beta)$, and for bounded $h/\beta$ increase $C_1$. Below $L$ apply (3), since $(l+2)/\log(1+l/\beta)\le C[\beta+L/\log(2+L/\beta)]$ at every integer $1\le l\le L$. This gives
$$
 \mathbb E_Q[l(l+2)]\le C\left[\beta+\frac{h}{\log^2(2+h/\beta)}\right]. \tag{5}
$$
The sum of squared color generators on one link equals $l(l+2)/4$. Equation (2) and (5) bound the separated term of (1). For the coincident term the [exact clover contact, Eq. (2)](../wilson_temporal_clover_sources/README.md#1-the-exact-temporal-transfer-insertion) also contains the colored intermediate $\operatorname{Tr}(P T^{N-1}D^\dagger T D)/Z_1$ for each generator $D=D_i^j$ and Gauss projector $P$. Its difference from $\operatorname{Tr}(P T^N D^\dagger D)/Z_1$ is a thermal pairing with $[T,D]$. Its modulus is bounded by the square root of $C\beta$ times the first trace normalized as above, by the relative spatial derivative estimate. This bounds the first trace by twice the second plus $C\beta$, proving (1). The independent double-commutator derivation in the tube review gives the local spatial expression for this difference.

In particular, $\log(Z_{\rm abs}/Z_1)\le C(1+N^4\max(0,-m))$ by the [positive-mass comparison](../wilson_temporal_clover_sources/README.md#2-domination-of-the-physical-source-polynomial-by-a-displaced-mass). Thus (1) holds with a uniform constant when $N^3\max(0,-m)\le A\beta$ for fixed $A$. Also $\log(Z_2/Z_1)\le C N^3$ from the separated-seam estimate, hence (1) is uniform at every signed mass for $\beta\ge c N^2$. The critical mass on logarithmic running is still unidentified.

## 3. A bounded-probe estimate for the exact current on logarithmic running

For a single bond let $D_{\le L}$ denote its angular generator restricted to $l\le L$. In (2) replace just $J$ in the kinetic term by $J_{\le L}$, using each bond's own cutoff, and do the adjoint replacement for creation. Keep the entire commutator and every magnetic term. Take $L=\lceil A\beta\rceil$ with a fixed sufficiently large $A$. Equation (3) gives
$$
 \mathbb E_Q[l^2\mathbf1_{l\le L}]\le C_A\beta,\qquad
 \mathbb E_Q[l\mathbf1_{l>L}]\le C/\log(1+A).
$$
Thus the proxy at each of its marked times has uniformly bounded canonical thermal root-mean-square norm. The discarded part of a canonical insertion, at its own kinetic time, has symmetric thermal trace norm at most $C/[\sqrt\beta\log(1+A)]$. Here the symmetric norm of $X$ is $\|\rho^{1/2}X\rho^{1/2}\|_1$, where the subscript one denotes the sum of singular values. Indeed on each fixed link label the generator has norm at most $l/2$, and the canonical row commutes with its projection. Split the absolute value of that one generator into square roots, apply its polar decomposition and Hilbert–Schmidt Cauchy–Schwarz, then sum the finite set of colored bond terms. The color-contracted result is physical. The same argument controls the two first moments on a pair of fixed incident link labels.

The proxy is itself a nearest-plaquette observable in the original link integral. For the modified half-clover replace its Wilson kernel derivative $D w_\beta$ by $2D w_{\beta,\le L}-D w_\beta$, where $w_{\beta,\le L}$ is the character series truncated at $L$. Divide by the **original** $w_\beta$ when reading off the inserted plaquette function. The opposite half-clover keeps its original derivative. The modified side reverses between the annihilation and creation rows of the source. This placement follows from $J_{\le L}T$ versus $TJ_{\le L}^\dagger$; truncating both sides would also change the commutator. For any prescribed $b>0$ choose a fixed $A=A_b$ sufficiently large. The remainder and its fixed-order link derivatives then obey
$$
 \|\text{difference of local curvature coefficients}\|_{C^r}\le C_{b,r}e^{-b\beta}
$$
for every fixed nonnegative integer $r$. Indeed the differentiated character sum costs a fixed polynomial in $l,\beta$ times $\sum_{l>L}p_\beta(l)$ with the corresponding polynomial factors inside the sum. The factorial tail above $A\beta$ absorbs these factors and $w_\beta^{-1}\le e^{2\beta}$, also after differentiating its reciprocal. This covers the first link variation in the bare SUSY insertion. On $g^2=K_0/\log N$, $A$ can be fixed for any prescribed inverse power of $N$. A uniform scalar error alone would have to be multiplied by the total variation of the oriented measure in a path-integral argument. The thermal norm estimate above avoids that loss for the following original-current tests. [Local kernel and transfer offsets](current_review.md)

Put $H=-N\log(T/\|T\|_{\rm phys})$ on the physical Hilbert space, so $H\ge0$. For a physical contraction $B$ (an operator of norm at most one) and fixed $\delta>0$, let $B_\delta$ be its real-time average against the Gaussian of variance $\delta^2$,
$$
 B_\delta=(2\pi\delta^2)^{-1/2}\int_{\mathbb R}
 e^{-t^2/(2\delta^2)} e^{itH}B e^{-itH}\,dt .
$$
The integral is defined on vector matrix elements. The transfer eigenbasis gives $\|e^{uH}B_\delta e^{-uH}\|\le e^{u^2/(2\delta^2)}$: the complex translate of the Gaussian multiplies the energy-difference Fourier coefficient by $e^{u(E_i-E_j)}$, and its absolute integral is $e^{u^2/(2\delta^2)}$. Finite spectral compressions give the same global bounded extension.

For any canonical original component $X$ placed at its indicated times in (2), sum the corresponding time-ordered pairings with $B_\delta$. For every allowed Euclidean separation the absolute difference between the true and proxy pairing is bounded by
$$
 C_A\,g\,e^{1/(8\delta^2)}. \tag{6}
$$
Indeed $|u|=|s-1/2|\le1/2$ moves each kinetic term from its actual fractional time to the symmetric thermal sandwich, with the displacement carried by the test. The proxy pairing itself is bounded by $C_A$ using its two thermal second moments and $\|B_\delta\|\le1$. Thus the original full current has a uniform canonical bound against every such test at arbitrary signed mass. No transfer-energy restriction on the input $B$ is needed. At the symmetric time the [trace-interpolation argument](current_review.md) controls also a single centered representative with the kinetic half-step offsets.

In the ghost-linear current term of the lattice Ward identity, apply (6) separately to each current component and its coefficient given by the link difference of a local supersymmetry profile. The replacement error is bounded by $C_A g e^{1/(8\delta^2)}$ times the sum of the absolute values of these differences. This is componentwise in all four constant ghost polarizations. For a bounded profile constant on a cube of radius $R$ and cut off sharply within one thermal coordinate patch, the sum is at most $C(R+1)^3$ times the ghost norm. On $g^2=K_0/\log N$ the replacement error thus vanishes even for $R=\lfloor(\log N)^a\rfloor$, $0<a<1/6$. This estimates only the difference of the two boundary-current insertions in lattice units. The Wilson and mass variations in the same Ward identity still require renormalized cancellations.

A consequence concerns a sequence of bounded tests with a common operator norm bound. Suppose their two squared thermal norms tend to zero after the Gaussian average at fixed $\delta$. On every sequence with $g\to0$, the *original* canonically scaled full-current pairing tends to zero. Apply Cauchy–Schwarz to the proxy using those squared norms, then (6) to the remainder. This statement concerns one insertion against a bounded test, without an identification of an interacting renormalized continuum field.

## 4. A shorter-temperature condition for the true separated source hierarchy

Keep the spatial period $N$ and write $z(M)=\operatorname{Tr}_{\rm phys}\exp(-M H/N)$ for an integer temporal period $M\ge3$. This is a physical heat trace with the lowest transfer energy subtracted. The original-spin trace has $z(N)\ge1$. The entropy and spatial plaquette estimates used above apply at $M\times N^3$. In the pressure comparison the number of temporal-slabs times spatial sites is $MN^3$. The transverse independent set and its cube removal have the same positive density and bounded multiplicities. Rotation of an auxiliary pure gauge transfer permutes the unequal side lengths and still counts $MN^3$ plaquettes of each orientation. The physical canonical Fock bounds are slice bounds and apply unchanged. Thus the first and second moments used in §3 have the same constants for these normalized thermal states.

Let $M$ be no larger than the shortest gap between the actual operator times, allowing for half-step placements. For any single discarded canonical kinetic term $Y$, its short-period sandwich satisfies
$$
 \|e^{-MH/(2N)}Y e^{-MH/(2N)}\|_1\le C_A z(M)/\sqrt\beta.
$$
A retained term satisfies the same inequality with right side $C_A z(M)$ by its bounded thermal second moment. For two unmodified insertions, put the remaining nonnegative powers of $e^{-H}$ on either side of each short-period sandwich. They are contractions. Its Hilbert–Schmidt norm is at most its trace norm. After division by $\sqrt{z(N)}$, the discarded term has thermal two-point norm at separation $s$ bounded by $C_A z(M)/\sqrt{\beta z(N)}$; explicitly the norm is $\|e^{-sH/2}Y e^{-(1-s)H/2}\|_2/\sqrt{z(N)}$. The retained term has the stronger bound $C_A$ by its two squared thermal norms at period $N$. Cauchy–Schwarz therefore gives
$$
 g^{-2}|\langle S(x)O(y)\rangle|
 \le C_A\left(1+\frac{z(M)}{\sqrt{\beta z(N)}}\right)^2 . \tag{7}
$$
In particular $z(M)^2\le C\beta z(N)$ suffices for the original pair. For $k$ fixed, time-separated unmodified canonical source insertions, factor out one short-period sandwich per insertion. In each term of the difference between the full and all-retained traces at least one is discarded. Hölder for trace ideals, using the trace norm as an upper bound for the operator norm of the other sandwiches, gives the difference at most $C_{A,k}z(M)^k/(\sqrt\beta\,z(N))$. This controls the hierarchy with vanishing discrepancy if $z(M)$ stays bounded as $g\to0$. The two-point criterion can be tested without the transfer norm or a fitted vacuum energy. Put $r=N/M\ge2$ and $Z(M)=\operatorname{Tr}_{\rm phys}T^M$ in the same canonical normalization at both periods. Then
$$
 \frac{z(M)^2}{z(N)}
 \le\left(\frac{Z(M)^r}{Z(N)}\right)^{2/r}
 =\left(\operatorname{Tr}_{\rm phys}
       [(T^M/Z(M))^r]\right)^{-2/r}.
$$
This follows because $Z(M)^r/Z(N)=z(M)^r/z(N)$ and $z(N)\ge1$. Thus the right side at most $C\beta$ also suffices. At the borderline $z(M)^2/z(N)\le C\beta$, keeping the $1/\log(1+A)$ from (3) bounds the discarded two-point *norm* by $C/\log(1+A)$ uniformly. Bound the full norm once with fixed $A$, then subtract the tail to bound the retained norm for larger $A$. The pair error tends to zero as $A\to\infty$ in this order. Such a cutoff-uniform phase-space bound at an interacting tuning is open. It is distinct from the existence of a positive transfer at each finite cutoff.

## 5. A strictly positive kinetic contact on the original physical space

At site $x$ take the two bonds in direction $i$ with endpoint $x$. On their spins $j,k$ let $s$ be the total spin of the diagonal gauge action at $x$ (outgoing left, incoming inverse-right). Write $E_i^r=iD_i^r$ for the Hermitian clover generator in color direction $r$. Up to simultaneous sign of the two ordinary spin generators it is their difference, whereas the gauge generator is their sum. The eigenvalue of $\sum_{r\,\mathrm{colors}}(E_i^r)^2$ on the coupled sector is
$$
 d(j,k,s)=2j(j+1)+2k(k+1)-s(s+1).
$$
The joint physical distribution of $j,k,s$ has uniformly bounded relative entropy with respect to
$$
 p_\beta(2j)p_\beta(2k)\frac{2s+1}{(2j+1)(2k+1)},\qquad |j-k|\le s\le j+k
$$
in integer steps. To prove it, insert a bounded real exponential tilt on these joint Fourier projections. The resulting two-link kinetic kernel is positive definite and has constant diagonal: independent translations at the two remote endpoints commute with it and act transitively. Its diagonal equals the reference expectation of the tilt by Clebsch–Gordan multiplicity one. Its absolute kernel is bounded by that diagonal. Apply the spatially packed pressure estimate using disjoint incident pairs of density at least $1/9$. The other faces of each transverse cube retain at least $1/11$ of the original pure gauge action after erasing the marked faces. The upper vacuum and lower physical partition estimates then give the entropy bound. [Joint-kernel proof](coupled_review.md)

For spins between $a\sqrt\beta$ and $A_0\sqrt\beta$, $d\le\epsilon\beta$ forces $0\le j+k-s\le \epsilon\sqrt\beta/(2a)$, by expanding $d$ about $s=j+k$. Each allowed $s$ has conditional reference probability at most $(4A_0\sqrt\beta+1)/(2a\sqrt\beta+1)^2$. The one-bond reference second moment and its small-spin bound control the discarded spins. Letting first $\beta\to\infty$ and then $\epsilon\downarrow0$, the reference small-difference probability vanishes. The entropy event inequality transfers this statement to the physical law. Physical individual spins divided by $\sqrt\beta$ are also tight by (3). Thus for sufficiently large $\beta$ there exist absolute $R,\epsilon>0$ such that, with probability at least $1/2$, one specified direction has $d>\epsilon\beta$ and **all six** incident integer labels are at most $R\sqrt\beta$. Here all six label projections commute with the joint projection for the specified direction. A union bound with the six one-bond tails suffices. In particular the subtracted diagonal term in the exact electric contact is at least $\epsilon\beta/2$. The other subtraction is positive. The signed temporal plaquette bound in the scalar term of that contact gives for a fixed $\delta_0>0$ and all sufficiently large $\beta$,
$$
 \langle |F_{0i}(x)|^2\rangle\le (3-\delta_0)/\beta . \tag{8}
$$

The same event gives a nonzero contact for the *full electric kinetic part* of the time component of the bare supercurrent. In the inherited Euclidean spin frame $\gamma_0=\operatorname{diag}(I,-I)$ and the upper-right block of $\gamma_i$ is $i\sigma_i$ for the three Pauli matrices $\sigma_i$. The electric part of $\gamma(F)\gamma_0\lambda$ is $-\sum_{i\,\mathrm{spatial\ axes}}\gamma_i F_{0i}\lambda$. Its upper two components take the annihilation rows from the lower coherent spinor. Removing the common phase and using $2/(\beta g)=1/\sqrt\beta$, the kinetic operator of those components is $J_\alpha/\sqrt\beta$, where
$$
 J_\alpha=\sum_{i\,\mathrm{spatial\ axes}}\sum_{r\,\mathrm{colors}}
 (\sigma_i)_\alpha{}^\nu c_\nu^r E_i^r .
$$
Here $\alpha,\nu$ label the two spin components and the canonical rows have the usual unit anticommutator with their adjoints. Write $P_R$ for the product of the six integer-label projections through $R\sqrt\beta$. It commutes with the generators and the fermions, so $P_RJ_\alpha/\sqrt\beta$ is an explicit local gauge-invariant bounded operator with norm $\le C R$. In the sum over the two physical spin components, the anticommutator of $J_\alpha$ and its adjoint has leading term $2\sum_{i,r}(E_i^r)^2$ by $\operatorname{tr}(\sigma_i\sigma_j)=2\delta_{ij}$. Reordering the canonical rows leaves terms containing $[E_i^r,E_j^t]$ multiplied by two bounded fermion rows and fixed Pauli coefficients. Distinct directions commute. For $i=j$ the Lie brackets are linear combinations of the separate outgoing and incoming generators, bounded on $P_R$ by $CR\sqrt\beta$. The positive-probability event above consequently proves
$$
 0<c\le \frac1\beta\sum_{\alpha\,\mathrm{spin\ components}}
  \left\langle \{J_\alpha,(P_R J_\alpha)^\dagger\}\right\rangle
 \le C_R ,\qquad \beta\ge\beta_0(R). \tag{9}
$$
This tests the actual kinetic operator with a bounded probe in the original thermal trace. The magnetic and commutator pieces in (2) and their ordered contacts are separate. Equations (8) and (9) establish neither the sign of the full signed electric square nor a nonzero continuum supercharge.

The physical Wilson-regulator issue here is the restoration of the global SUSY identities. Craig's chiral measure and Witten's kernel-saturating insertions are the sources for the project's comparison with a chiral regulator. Equations (1)–(9) keep the ordinary Wilson–Majorana trace and its original oriented correlators. [Craig](https://arxiv.org/abs/2610.09093) · [Witten, §2.3](https://arxiv.org/html/2611.05051v1#S2.SS3)

## 6. Finite physical matrices on the logarithmic trajectory

Fix $K_0>0$, $g^2=K_0/\log N$ and any allowed signed mass sequence. Choose a sufficiently large constant $C_0$ and truncate every spatial gauge bond at integer representation label
$$
 L=\lceil C_0 N^2/\log N\rceil .
$$
For all sufficiently large $N$ the resulting physical transfer is finite-dimensional. Its normalized thermal traces of any fixed number of separated original canonically scaled full currents and curvature–gluino probes have **absolute error at most $C_k e^{-cN}$** for fixed source order $k$. Polynomial rescalings and a polynomial number of translates preserve an exponentially decreasing error. This gives finite matrices for checking the interacting low-energy problem; their dimension and the constants in their entries still depend on the cutoff.

Here are the estimates. The original spin ratio obeys $\log (Z_2/Z_1)\le C N^3$ by [the two-cut transfer argument, §8](../wilson_temporal_clover_sources/README.md#8-the-spin-free-energy-as-a-separated-local-correlation). Thus $h\le C N^2$. Equation (4) and its factorial estimate show that, for $l>L$,
$$
 Q(l)\le e^{-c l\log(1+l/\beta)},\qquad
 L\log(1+L/\beta)\ge c' N^2 .
$$
In particular $\sum_{l>L}(1+l)Q(l)^{1/N}\le e^{-c''N}$ after decreasing the exponent. To see this, spend half the exponent at $L$, then sum a geometric series with ratio $e^{-c\log(1+L/\beta)/(2N)}$. The numerical prefactor is polynomial in $N$. The same argument without the $N$th root gives $\sum_{l>L}Q(l)\le e^{-c N^2}$.

Let $P$ denote the product of these projections on the $3N^3$ spatial bonds, now acting inside the Gauss-invariant space, and put $Z=Z_1$. The projections commute. Thus $\epsilon=\operatorname{Tr}[\rho(I-P)]\le3N^3 e^{-cN^2}$. Write $T_L=PTP$ on its physical range and $Z_L=\operatorname{Tr}(T_L^N)$. Time replication of the **single product projection** and min–max give
$$
 (1-\epsilon)^N\le Z_L/Z\le1.
$$
The normalized thermal states are also close on the original space, extending the finite state by zero. In an eigenvector of $T_L$ with positive eigenvalue $b$, scalar convexity gives $\langle T^{N/2}\rangle\ge\langle T\rangle^{N/2}=b^{N/2}$. Hence $\operatorname{Tr}(T^{N/2}T_L^{N/2})\ge Z_L$. The squared Hilbert–Schmidt difference of these two half powers is at most $Z-Z_L$. Factor the difference of their squares as a sum of two products, preserving order, and normalize. This proves
$$
 \left\|T^N/Z-T_L^N/Z_L\right\|_1\le2\sqrt{N\epsilon}+N\epsilon .
$$
The dimension is at most $2^{6N^3}[\sum_{l=0}^{L}(l+1)^2]^{3N^3}$ before imposing Gauss projection; the sum counts the retained Peter–Weyl representations.

For separated marks one must also control the source matrices. For any gauge-invariant orthogonal projection $P'$ with $\operatorname{Tr}(\rho P')=p'$, diagonalize $P'T^2P'$ on its range. Jensen in each eigenvector with the scalar power $N/2$ gives $\|P'T\|_N\le Z^{1/N}(p')^{1/N}$. Using $T$ in place of $T^2$ likewise gives $\|P'T^{1/2}\|_{2N}\le Z^{1/(2N)}(p')^{1/(2N)}$. Here $\|\cdot\|_p$ is the Schatten norm of order $p$. Thus replacing an unmarked $T$ by $T_L$ costs at most $2Z^{1/N}\epsilon^{1/N}$ in $\|\cdot\|_N$.

For $JT/\sqrt\beta$ in a canonical marked step, take one incident bond at a time and sum its colors first, to keep the contracted operator physical. At fixed $l$ its norm before $T$ is at most $C l/\sqrt\beta$. The $\|\cdot\|_N$ of the high-label terms is therefore at most $CZ^{1/N}\sum_{l>L}l Q(l)^{1/N}/\sqrt\beta$. The retained angular generator commutes with $P$, so its compression costs at most $2CZ^{1/N}(L/\sqrt\beta)\epsilon^{1/N}$. Taking adjoints treats the other coherent row. For every spatial and commutator term in (2), the canonical marked step has form $T^{1/2}A T^{1/2}$ with $\|A\|\le C\sqrt\beta$ by the spatial staple and relative Fock bounds, including the polar unitary on the physical space. Its compression costs at most $2C\sqrt\beta Z^{1/N}\epsilon^{1/(2N)}$ in $\|\cdot\|_N$. These are estimates for the literal compression of the **original** source. A matrix element of $PWP$ for a marked step $W$ is computed from its original clover and coherent kernels; truncating intermediate color sectors in a factorization of $W$ could change that matrix element.

There are $N$ step matrices in a thermal trace of nonoverlapping marks, including the identity transfers in unmarked time intervals. Each original marked or compressed step costs at most $C(1+L/\sqrt\beta+\sqrt\beta)Z^{1/N}$ in $\|\cdot\|_N$. The unmarked ones cost at most $Z^{1/N}$. Telescope the replacement of the steps by their compressions, keeping their order, and apply Schatten Hölder with $N$ factors. The sum of the error bounds divided by $Z$ is at most a polynomial in $N$ times $e^{-cN}$ for fixed $k$. Replacing $Z$ by $Z_L$ in the compressed trace has smaller error by the partition comparison. This proves the asserted estimate for bare center times with disjoint two-step supports, also for both mass signs. Bounded gauge-invariant one-slice probes may be placed at additional time boundaries with surrounding projectors: when a probe shares no boundary with another bare probe, insert the projection from the adjacent compressed step on each side. Equal-time products should instead be compressed jointly.

The same exponential accuracy applies to the **original scalar coincident Dirac contact**, including its common-slab term. For each skew color generator $D$ use $2DTD=D^2T+TD^2-[D,[D,T]]$ in the exact two-leaf contact. The double commutator is $K^{1/2}(D^2(vF))K^{1/2}$, with relative spatial norm at most $C(1+\beta^2)$ by the two- and four-row derivative estimates. After summing over color, the remaining quadratic generator costs $C(1+l_e+l_b)^2$ on the two incident labels. Group the sum on $j=\max(l_e,l_b)$; its measurement probability is at most $2Q(j)$. The same tail sum with a fixed quadratic factor remains exponentially small. The central kernel in the contact has multiplier $1+\partial_\beta\log\lambda_l$, of magnitude at most $C(1+l/\beta)$ by the Wilson Bessel bounds, and the magnetic squares are bounded spatial multiplications. Hence the preceding argument applies to the exact joint scalar insertion, also after division by $g^2$. This does not factorize two insertions at a shared time boundary. [Original contact formula](../wilson_temporal_clover_sources/README.md#1-the-exact-temporal-transfer-insertion)

The partition estimate also holds for periods $M$ between a fixed positive fraction of $N$ and $N$, with the **same** $P$ and spatial transfer. For the rectangular spin bound, keep the $M$-step positive physical time, and interpolate across one spatial seam by scaling the forward and backward spatial gluino hops. The normalized derivative of the log partition is bounded by the single-slice relative two-row norm times the $MN^2$ crossing bonds. The modified spatial shifts remain contractions throughout. Thus one flip costs at most $CMN^2$. Applying the same original-time projection replication with $M$ steps and quantizing the static pair along a perpendicular spatial axis gives (4) with $h\le CN^2$. All other counts and the spatial Hilbert space are unchanged. In particular the finite matrices approximate $Z(M)^{N/M}/Z(N)$ with relative error at most $C e^{-cN^2}$ on this range. Neither this truncation nor positivity of the transfer establishes the needed growth bound for that ratio.

The one-bond tail in this partition argument is uniform even for arbitrary $M\ge3$ at fixed spatial period. The orientation and Fourier comparisons cost $CMN^2$ and $e^{C\beta M}$ before taking the time root. Thus the same upper bound $\epsilon_M\le e^{-cN^2}$ holds for each temporal period, after absorbing the number of spatial bonds. Taking $M$th roots of $(1-e^{-cN^2})^M Z(M)\le Z_L(M)\le Z(M)$ and letting $M\to\infty$ gives
$$
 (1-e^{-cN^2})\|T\|_{\rm phys}\le\|T_L\|\le\|T\|_{\rm phys}.
$$
This also controls the ground-energy normalization in (7). [Independent finite-compression and fidelity check](compression_review.md)

## 7. Norm-resolvent approximation to the physical Hamiltonian

A larger angular cutoff gives operator-norm control on the *whole physical space*, independent of how many low-energy states there are. Retain the logarithmic trajectory of §6. With a sufficiently large constant $A_0$ use $L_*=\lceil A_0N^3/\log N\rceil$, write $P_*$ for the corresponding Gauss-invariant projection and $T_*=P_*TP_*$ for the transfer on its finite range. Define $H_*=-N\log(T_*/\|T_*\|)$ there, in the same units as $H$. Then
$$
 \left\|(1+H)^{-1}-P_*(1+H_*)^{-1}P_*\right\|\le C N^{-4}. \tag{10}
$$
In particular the uniformly bounded-energy spectrum at each regulator can be approximated in norm with the physical vacuum energy subtracted. The comparison is between two operators at the *same* $N$. Proving a common continuum limit as $N$ changes requires additional estimates.

To see the necessary ground-norm bound, let $v^{1/2}Kv^{1/2}$ be the spatially centered pure-gauge transfer. Its strictly positive continuous integral kernel on the compact spatial link manifold has a positive top eigenfunction. For example replace a top eigenvector by its modulus in the Rayleigh quotient, then average that nonzero nonnegative eigenfunction over the site gauge group. The positive average is an invariant eigenfunction with the same eigenvalue. Thus an unrestricted Rayleigh lower bound also bounds its physical norm. Test with the normalized indicator that all spatial links lie in a group ball of radius $c/\sqrt\beta$ about the identity. On the product of two such sets each kinetic deficit and spatial plaquette deficit is bounded by $C/\beta$ by unitary telescoping, giving total weight at least $e^{-CN^3}$. The Haar volume of the set is at least $(c'\beta^{-3/2})^{3N^3}$. The one-bond kinetic norm $\lambda_0$ is at most $C\beta^{-3/2}$ from the radial Wilson integral. The kinetic-centered and spatially centered pure transfers have the same nonzero physical spectrum. The full Fock density has bounds $c_1^{N^3} I\le F\le C_1^{N^3}I$ and the invariant Fock vacuum embeds the pure physical space in the comparison transfer. Consequently
$$
 \|T\|_{\rm phys}\ge e^{-C N^3}\lambda_0^{3N^3},\qquad
 \|vF\|\le e^{C N^3},\qquad \|K\|=\lambda_0^{3N^3}.
$$
The angular projections commute with $K$. Since each bond has multiplier at most $\lambda_0$, $\|(I-P_*)K\|/\|K\|\le\sup_{l>L_*}\lambda_l/\lambda_0$ also on the full kinematic space. From $T=K^{1/2}vFK^{1/2}$,
$$
 \frac{\|T-P_*TP_*\|_{\rm phys}}{\|T\|_{\rm phys}}
 \le 2 e^{C N^3}\left(\sup_{l>L_*}\frac{\lambda_l}{\lambda_0}\right)^{1/2}
 \le e^{-cN^3}.
$$
The last step is the factorial Bessel estimate, since $L_*\log(1+L_*/\beta)\ge c'A_0N^3$ for sufficiently large $N$. Normalizing each positive contraction by its own norm costs at most another factor two. Denote the resulting operator-norm difference by $\delta\le e^{-c'N^3}$, with the finite contraction extended by zero.

If $A,B$ are these two positive contractions and $0<r<1$, order gives $A^r\le(B+\delta I)^r\le B^r+\delta^r I$ and the reverse bound. For the first inequality use the positive integral for $x^r$, namely $(\sin\pi r/\pi)\int_0^\infty t^{r-1}x/(x+t)\,dt$, and inverse order of the shifted resolvents. For $r\ge1$ telescope $\lceil r\rceil$ powers of exponent $r/\lceil r\rceil\in[1/2,1]$. This gives $\|A^r-B^r\|\le(1+r)\sqrt\delta$. In the Laplace integral of the resolvent take $r=Nt$. The integral over $0<t<1/N$ is at most $1/(N|\log\delta|)$; the remainder is at most $(1+N)\sqrt\delta$. This proves (10), including the zero extension from the finite space. The same telescoping proves exponentially small heat-operator error for any fixed positive physical time. Spectral subspaces separated by a specified nonzero resolvent gap then obey the usual contour resolvent comparison; no such gap uniform in $N$ is assumed.

### Evaluating the matrices

The finite-domain entries can also be reduced to finite Haar moments with controlled precision. For a spatial plaquette set $u_0=\operatorname{tr}_{\mathbf 2}U_p/2$. Replace $e^{-2\beta}e^{\beta(1+u_0)}$ by $e^{-2\beta}\sum_{j=0}^d[\beta(1+u_0)]^j/j!$, a sum over Taylor orders. Its relative loss is the upper tail above $d$ of a Poisson variable of mean at most $2\beta$. For $d+1>2\beta$ it is at most $(2e\beta/(d+1))^{d+1}$. There are $3N^3$ spatial plaquettes per slice. The product therefore loses at most $3N^3$ times that bound in relative weight. Along logarithmic running $d=\lceil C N/\log N\rceil$ suffices for the accuracy in §6; $d=\lceil C N^3/\log N\rceil$ yields the transfer accuracy in §7. Indeed the positive transfer error is bounded in form order by that relative loss times the exact transfer. On a compressed marked layer the angular derivatives act on the outside Fourier indices at cost at most $C L$ each; the density-relative coherent rows are bounded. For a spatial force insertion use the original polynomial $D\log v$ multiplying the approximated positive weight. These facts give the same Schatten telescoping estimate as in §6. They require no sign choice for individual spacetime Pfaffians.

With the two kinetic half steps diagonal in Peter–Weyl indices, all remaining link-dependent factors are polynomials. In $F$ the apparent inverse in $\det B\,\Gamma(B^{-1})$ gives complementary minors of the spatial Wilson matrix $B$, and the coherent pairing exponential terminates on the finite Fock space. The same follows directly for joint coherent insertions by expanding their finite Berezin integrals. Matrix elements of a spin-$l/2$ link are polynomials in the fundamental matrix entries. Gauss projection uses the same Haar integrations, or the finite invariant tensor spaces. In real unit-quaternion coordinates $q_0,\ldots,q_3$ the integral of a monomial vanishes for any odd coordinate power. For nonnegative integers $r_i$ the remaining Haar probability moments are
$$
 \int_{SU(2)}\prod_{i=0}^3 q_i^{2r_i}\,dU
 =\frac{1}{(1+\sum_{i\,\mathrm{quaternion\ coordinates}}r_i)!}
   \prod_{i=0}^3\frac{(2r_i)!}{4^{r_i} r_i!}.
$$
This follows by dividing the product of four real Gaussian even moments by the corresponding radial moment in four dimensions. The Bessel multipliers and their positive square roots remain scalar input, evaluable with the convergent positive series. The representation dimension in §6 limits the practicality of dense diagonalization.

## 8. The weak-coupling limit of inverse thermal purity

For an even fixed period $N$, the leading term of the original inverse purity $Z(N/2)^2/Z(N)$ is a strictly positive coefficient times $g^{-3}\log(1/g)$. It violates the sufficient $C\beta$ estimate of §4 even at $m=0$, where (1) already controls the current. The power and the logarithm come from the neighborhoods of the sixteen central flat connections in the compact integral. The residue has a subsequent $N\to\infty$ limit at $Nm\to z$. [Rectangular residue, momentum products and order of limits](thermal_purity.md)

## 9. A one-bond criterion for the physical current

At the thermal midpoint the remaining tail for a current on one bond is controlled by the positive joint measurement of its two high-spin labels in (15). At an arbitrary interior time fraction, (16) controls the same current from a scalar function of the physical density and that bond's spin. Equation (17) uses midpoint measurements on two rectangles instead. Its partition factor has a finite weak-coupling-first limit for every fixed positive split. The [uniform bound (27)](screening.md) proves the required local high-spin estimate for any trajectory in the allowed mass interval. [Physical-state inequalities](midpoint.md)

## 10. A separated electric-energy correlation in the original transfer

At the thermal midpoint the actual bond labels have a calculable joint law when weak coupling is taken first. In the subsequent period limit their radii approach independent Gaussian lengths, and the connected correlation of their canonically scaled quadratic Casimirs has a strictly positive coefficient at order inverse period to the eighth power. Equation (21) evaluates that coefficient with an absolute enclosure of width two billionths. Equations (22)–(23) give finite-coupling exponential tail estimates with the original signed thermal normalization. [Two-time law and Casimir correlation](joint_law.md)
