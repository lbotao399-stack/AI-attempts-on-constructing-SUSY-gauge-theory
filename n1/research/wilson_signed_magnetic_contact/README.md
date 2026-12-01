# Magnetic fluctuations in the signed Wilson theory and the supercurrent contact

Take the original four-dimensional $SU(2)$ Wilson action with $\beta=4/g^2$, one canonically normalized adjoint Majorana gluino, spatially periodic spinors and antiperiodic time. The periods are equal to $N\ge3$ and $V=N^4$. Use normalized Haar link measures, $0<g\le1$ and the **entire** real bare-mass interval $|m|\le1/2592$. All constants below are independent of $N,g,m$. For a spatial plane $ij$ the clover $F_{ij}$ is one eighth of the sum of $U_p-U_p^{-1}$ around the four oriented leaves. Its squared norm $|F_{ij}|^2$ is the sum of the squared coefficients in the generators $-i\sigma_k/2$. The action and the gluino mass are those in [the finite supercurrent identity, Eqs. (1)–(5)](../stage30_20261124/wilson/ward/current_and_ward.md).

Craig reconstructs a gauge-invariant measure for admissible overlap fermions. Witten constructs a background-field fermion integral with explicit zero-mode insertions. The project's chiral-regulator comparison uses those inputs. The calculation below instead uses the Wilson–Majorana transfer trace and signed Berezin source identities, which fix the pressure and contact at the same mass. [Craig, Appendix A](https://arxiv.org/html/2610.09093v1#A1) · [Witten, §2.3](https://arxiv.org/html/2611.05051v1#S2.SS3)

**Theorem.** The thermal distribution of the squared spatial clover norm on one slice is positive and at every site
$$
 c g^2\le \langle |F_{ij}|^2\rangle_m\le Cg^2. \tag{1}
$$
Moreover the distribution of $|F_{ij}|/g$ is tight both at zero and at infinity, uniformly in the indicated parameters. In particular for each $\epsilon>0$,
$$
 \lim_{g\downarrow0}\ \inf_{N,m}
 \Pr_{\rm slice}\{g^{1+\epsilon}<|F_{ij}|<g^{1-\epsilon}\}=1 . \tag{2}
$$
In a fixed adjoint color frame, the joint law of the three spatial clovers divided by $g$ has uniformly bounded relative entropy with respect to a nine-dimensional Gaussian (§6). Every weak limit assigns probability zero to triples with linearly dependent color vectors.

The inequality and probabilities use the normalized, oriented thermal functional; the original four-dimensional background Pfaffian may have either sign. The proofs use no lower bound on the absolute-ensemble average sign.

## 1. Comparing the physical pressure to the pure-gauge pressure

Let $Z_m(h)$ denote the physical partition with the additional term $h$ times a real bounded spatial observable on each slice, translated identically in time. A spatial observable here is gauge invariant; its finite sum over the chosen sites can grow with spatial volume. Write $Z_{\rm g}(h)$ for the pure-gauge partition with the same addition. For all real $h$, in the stated units,
$$
 [e^{-18}(1-1/2592)^6]^V Z_{\rm g}(h)
 \le Z_m(h)\le 9^{6V} Z_{\rm g}(h). \tag{3}
$$

Indeed let $V_s=N^3$ be the slice volume. The canonical Fock density at fixed spatial links is
$$
 F_m^{\rm can}=L\,\det B_m\,\Gamma(B_m^{-1}) L^\dagger,qquad
 L=\exp(-c^T A_{\rm can}c/2).
$$
Here $B_m$ is the spatial Wilson matrix and $A_{\rm can}$ its antisymmetric spatial pairing matrix in the canonical coherent variables. The operator $c$ is the column of canonical annihilation operators on $6V_s$ modes, $\Gamma$ is exterior second quantization, $B_m$ has spectrum in $[1+m,7+m]$, and $\|A_{\rm can}\|\le3$ by the three unitary spatial shifts. The middle eigenvalues are products of eigenvalues of $B_m$ over the unoccupied modes. In the unitary skew normal form of $A_{\rm can}$ there are at most $3V_s$ two-mode terms, each of norm at most three. It follows that $\|L^{-1}\|\le e^{9V_s}$. Thus the one-slice lower operator bound is the lower constant in (3) to the power $V_s$, before any gauge integration. [Canonical density and mass factors](../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)

Let $K$ be the positive temporal gauge convolution and $v$ the spatial Wilson multiplication weight. The canonical thermal trace can be taken with positive transfer $K^{1/2}v e^{-hW} F_m^{\rm can}K^{1/2}$, where $W$ is the specified slice observable. It has the same nonzero spectrum as the transfer with kinetic convolution in the middle. All factors commute with the spatial gauge projection. Insert the preceding lower operator bound and use eigenvalue min–max on the physical space. The comparison transfer has the pure-gauge invariant space tensored with the invariant Fock vacuum as a subspace, so its trace of the $N$th power includes the full pure-gauge trace. The canonical Berezin mass factor is already in $F_m^{\rm can}$. This proves the lower inequality. The upper one follows in the original path integral from $|\operatorname{Pf}(CD_W(m))/\operatorname{Pf}(C)|\le9^{6V}$ by the determinant square and $\|D_W(m)\|\le |4+m|+4<9$: each forward/backward shift pair acts unitarily on the two orthogonal eigenspaces of its directional gamma matrix. The absolute value is used only for this numerator bound. [Physical transfer and seam projection](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

The function $h\mapsto\log Z_m(h)$ is convex. In the equivalent transfer convention with kinetic convolution in the middle let $T$ be the unperturbed physical transfer. Then $Z_m(h)=\|T^{1/2} e^{-h W/2}\|_{2N}^{2N}$, with the Schatten norm on the physical Hilbert space. The three-lines inequality on Schatten classes applies to $T^{1/2}e^{-[(1-z)h_0+zh_1]W/2}$: the imaginary parts yield right unitary multipliers. This proves convexity. The first derivative at zero is $-N$ times the physical one-slice expectation. Equivalently that expectation is the trace of $W T^N/Z_m(0)$; for positive $W$ it is positive. The tilt and this positivity apply to bounded measurable functions of spatial links as well as to polynomials.

## 2. The lower tail and the lower bound

Take plane 12. In each such coordinate plane select a square array of clover centers with cyclic gaps of at least three. For $3\mid N$ its density is $1/9$; for all $N\ge3$ using $\lfloor N/3\rfloor$ centers in either direction gives density $d_N\ge1/25$. Repeat on every transverse coordinate and time. At each selected center one peripheral edge enters just one leaf, once; it enters no other selected clover. At fixed other links the squared norm is $|v+\operatorname{Im}Q|^2/4$ for a fixed real three-vector $v$ and one fundamental quaternion $Q$ (fixed left/right multiplications and possibly inversion of the private link). This follows from $F^k=\tfrac12\sum_{p\,\mathrm{leaves}}(\operatorname{Im}U_p)^k$, using the quaternion convention $U=q_0 I-i q^k\sigma_k$ with $\operatorname{Im}U$ the real vector of coefficients $q^k$.

Under the **pure Wilson law**, conditioned on all links except this edge, $Q$ has Haar density proportional to $e^{a\cdot Q}$ for a real four-vector with $|a|\le6\beta$, by the six incident plaquettes. The imaginary two-plane perpendicular to the imaginary part of $a$ is perpendicular to $a$ in four dimensions (choose any such plane when the imaginary part vanishes). The projection $y$ of the uniform unit quaternion on this plane is uniform on the unit disk. Conditional on $y$, the remaining two components are a uniform circle of radius $\sqrt{1-|y|^2}$. Writing $s=|a|$, the normalized disk density after tilting is
$$
 \frac{I_0(s\sqrt{1-|y|^2})}{\pi\,2 I_1(s)/s},
$$
where $I_j$ is the modified Bessel function and the expression at $s=0$ is its continuous value. The numerator is the integral over that circle; integrating over the disk gives the denominator by $(xI_1(x))'=xI_0(x)$. The density is at most $C(1+s)$: on $0\le s\le1$ compare to uniform Haar, and on $s\ge1$ use $I_1(s)/I_0(s)\ge I_1(1)/I_0(1)>0$. The latter ratio is the mean of $\cos\theta$ in the tilted circle law, with derivative its variance. Consequently, uniformly over every exterior configuration,
$$
 \Pr_{\rm g}\{|F_{12}|\le t/\sqrt\beta\mid\text{other links}\}\le C_0t^2. \tag{4}
$$
The two-dimensional disk containing the projected event has radius $2t/\sqrt\beta$ irrespective of its center. Equation (4) is applied only to the pure-gauge law.

For clarity put $D=\log[9^6e^{18}(1-1/2592)^{-6}]$. Use the slice count of the selected small-clover events as $W$ in §1. In the pure-gauge law conditional integration of one private link bounds its factor $e^{h\mathbf1_{\rm small}}$ by $1+(e^h-1)C_0t^2$ in conditional mean for $h>0$. The other selected *observable factors* do not depend on this edge. Induction includes all $d_N V$ centers, without an independence assumption. At zero tilt the physical expectation is invariant under translation, even for a packed perturbation. With this positive count the numerator is $Z_m(-h)$: convexity gives $hd_NV\Pr_{\rm slice}(\mathrm{small})\le\log[Z_m(-h)/Z_m(0)]$. Using (3) gives
$$
 \Pr_{\rm slice}\{|F_{12}|\le t/\sqrt\beta\}
 \le \frac{D/d_N+\log[1+(e^h-1)C_0t^2]}h . \tag{5}
$$
For $C_0t^2<1$ choose $h=\log(1/(C_0t^2))$. The bound tends uniformly to zero as $t\downarrow0$. In particular choose one fixed $t>0$ small enough to make (5) at most $1/2$. Then $\langle|F_{12}|^2\rangle_m\ge t^2/(2\beta)$, proving the lower half of (1).

## 3. The upper bound at the same scale

Now $W$ sums $|F_{12}|^2$ over all sites in one slice. The quaternion formula and Cauchy–Schwarz give
$$
 \sum_x |F_{12}(x)|^2\le 8\sum_{p\,\mathrm{plane}\ 12}(1-\operatorname{tr}_{\bf2}U_p/2)
$$
when summed over spacetime: each leaf contributes at most $2(1-\operatorname{tr}U_p/2)$ and each plaquette occurs four times. Thus $Z_{\rm g}(-\beta/16)$ is bounded above by the pure gauge partition with coupling $\beta/2$ on plane 12 and $\beta$ on all other planes. Quantize this **pure** gauge comparison in direction 1. Its spatial multiplication weights agree in the two models. Only direction-2 link convolutions in the temporal kinetic factor differ.

The normalized-Haar convolution by $\exp[-\beta(1-\operatorname{tr}U/2)]$ acts on spin $l/2$ with eigenvalue
$$
 \lambda_l(\beta)=2e^{-\beta}I_{l+1}(\beta)/\beta,\qquad l=0,1,\ldots .
$$
Indeed the $SU(2)$ class formula reduces its character integral divided by $l+1$ to $e^{-\beta}(I_l-I_{l+2})/(l+1)$. For $\nu\ge1$, $I_{\nu+1}(x)/I_\nu(x)$ is increasing: differentiate $\log[x^{-\nu}I_\nu(x)]$ using its positive integral with density proportional to $e^{xt}(1-t^2)^{\nu-1/2}$ on $[-1,1]$. The derivative is the ratio and its derivative is the tilted variance. Consequently $\lambda_l(\beta/2)/\lambda_l(\beta)$ is largest at $l=0$. At $l=0$, change variables in the Haar integral:
$$
 \lambda_0(\beta)=\frac2\pi\int_0^2 e^{-\beta s}\sqrt{s(2-s)}\,ds,\qquad
 \lambda_0(\beta/2)\le2^{3/2}\lambda_0(\beta).
$$
The inequality follows by $s=2t$ and $\sqrt{2-2t}\le\sqrt{2-t}$. Thus the mixed kinetic operator is at most $2^{3V_s/2}$ times the original one in positive operator order; the Fourier basis diagonalizes all its link factors. Congruence by the common spatial multiplication and physical min–max give the partition ratio bound $2^{3V/2}$. This rotation is made only after the Majorana theory has been compared to pure gauge in (3). The physical spin structure is the original one throughout.

Convexity at the negative tilt now yields
$$
 \langle |F_{12}(0)|^2\rangle_m
 \le\frac{16}{\beta V}\log\frac{Z_m(-\beta/16)}{Z_m(0)}
 \le\frac{16}{\beta}\bigl(D+\tfrac32\log2\bigr). \tag{6}
$$
Markov's inequality for the positive single-slice marginal gives a uniform $C/R^2$ upper bound on $\Pr_{\rm slice}(|F_{12}|>Rg)$. Together with (5) this proves (1) and (2) for every spatial plane. Neither time decompactification nor a hierarchy between $g$ and $N$ enters these bounds.

## 4. The contact in the supercurrent identity

Use the full current $S_\mu=\gamma(F^j)\gamma_\mu\lambda^j$ with the invariant color inner product and the magnetic probe $O_B=\bar\lambda^j\gamma(F_B^j)$. Here $\gamma(F_B^j)$ sums $\gamma_i\gamma_k F_{ik}^j$ over spatial planes $i<k$ only; the full curvature also includes the electric planes. With current first and probe second, finite Berezin integration gives
$$
 \left\langle \gamma(F^j)(D_W\lambda)^j(x)O_B(y)\right\rangle_m
 =\delta_{xy}\left\langle\sum_{j\,\mathrm{colors}}\gamma(F^j(x))\gamma(F_B^j(x))\right\rangle_m
 =-\delta_{xy}\langle M_B(x)\rangle_m\, I_4,
 \quad M_B=\sum_{i<k\,\mathrm{spatial\ planes}}|F_{ik}|^2 . \tag{7}
$$
The first equality is an identity of unnormalized Grassmann polynomials before division by the positive thermal partition. Spatial inversion about the insertion reverses every electric component while fixing each magnetic component and preserving the spin structure and oriented measure. The mixed expectations vanish. Distinct spatial Clifford bivectors anticommute and each squares to $-I_4$, giving the last equality. This identifies the Dirac-equation term in the divergence of the **full** supercurrent. The variation of the magnetic probe also acts on its spatial link coefficients. That additional term in $gQ_\xi O_B$ is $g^2$ times a fixed number of same-slice two-gluino insertions with bounded gauge coefficients; it is bounded in normalized expectation by $C g^2\|\xi\|_\infty$ using the [physical same-slice insertion estimate](../stage35_20261124/sources/physical_resolution_transfer_bound.md). Its sign and cancellation with other terms do not follow from (7).

For $S_\mu/g$ and $O_B/g$, the exact scalar in (7) is $-\langle M_B\rangle_m/g^2$. Its magnitude lies between $3c$ and $3C$ by (1). The normalized spin trace of the mixed electric–magnetic Clifford product actually vanishes pointwise. Consequently for **any** bounded spatial gauge spectator $J$ on the contact slice the traced coefficient is $-\langle M_B J\rangle_m/g^2$, with absolute value at most $3C\|J\|_\infty$ by the positive slice marginal. Spatial reflection symmetry of $J$ is unnecessary for this traced result.

At spacing $a=\ell/N$ on a fixed physical torus of side $\ell$, the divergence and probe have dimensions $9/2$ and $7/2$. The lattice site contact tested with smooth spin profiles $f,h$ contributes the coefficient in (7), after both canonical factors, times the unweighted site sum of $\bar f h$. Subtract the same coefficient times $a^{-4}\int\bar f h$. Smooth periodic quadrature gives absolute error at most $C_{f,h,P,\ell} a^P$ for every fixed $P>0$, uniformly in the full stated mass and coupling range. Indeed only Fourier labels in $N\mathbb Z^4\setminus\{0\}$ survive in the difference and their coefficients decay faster than every inverse power. This is a vacuum diagonal subtraction with the measure's own exact coefficient. [Finite contact normalization and test-function formula, §§2–4](../stage35_20261124/currents/positive_mass_contact.md)

## 5. Equal-time spectral weight and the energy of odd states

The coincident Grassmann product in (7) and the product of the individual Hilbert-space insertion operators have different orderings. The latter gives a separate positive statement for the magnetic gluino field $\chi_B=\gamma(F_B^j)\lambda^j$. For its exact single-insertion map, write a hat over the field. The canonical anticommutator is
$$
 \{\widehat\chi_{B,\alpha}(x),(\widehat\chi_B(x)^\dagger)^\delta\}
 =\delta_\alpha{}^\delta A_B(x)I_{\rm Fock},\qquad
 A_B(x)=\sum_{i<k\,\mathrm{spatial\ planes}}
    F_{ik}(x)^T (B_m^{-1})_{xx} F_{ik}(x).
 \tag{8}
$$
The color components in this formula are real and the displayed transpose uses the Wilson color metric. To verify (8), in the coherent representation the annihilation row uses the upper block rows of $S^{-1/2}$ and the creation row the lower block rows of $S^{1/2}$, where $S$ is the positive one-particle conjugation matrix of the canonical Fock density. The two row spaces have zero mutual Gram matrix by $S^{-1/2}S^{1/2}=I$. Their separate Gram matrices are the upper diagonal block of $S^{-1}$ and lower diagonal block of $S$. The triangular factorization in the [transfer source calculation, Eqs. (8)–(15)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md) gives both as $2\kappa B_{\rm hopping}^{-1}=B_m^{-1}$ in the original gluino normalization. The spin change of basis in the creation row is unitary. Contract with the magnetic bivectors. Off-diagonal plane terms cancel in symmetric pairs because the color block is real symmetric; identical planes give the identity in spin. The Schur complement and the bounds on $B_m$ give
$$
 (4+m)^{-1} M_B\le A_B\le(1+m)^{-1} M_B ,
$$
since $(B_m)_{xx}=(4+m)I$ for $N\ge3$. Thus the normalized positive equal-time anticommutator has a nonzero, uniformly bounded thermal expectation after division by $g^2$.

Choose one spin component in a diagonal $\gamma_0$ frame and let $X=\widehat\chi_{B,\alpha}+\widehat\chi_{B,\alpha}^\dagger$. The magnetic spin matrices commute with $\gamma_0$, so that component is entirely in one half-conjugated coherent row type and squares to zero. Hence $X$ is a self-adjoint odd physical operator with $X^2=A_B I_{\rm Fock}$ and $\|X\|^2\le12/(1+m)$. If $p_-$ is the odd thermal probability, $E_i$ the physical transfer energies and $p_i$ the corresponding normalized Gibbs probabilities at temporal length $\ell$, then for every $L\ge0$
$$
 \sum_{\substack{i,j:\ E_j-E_i\le L\\\mathrm{thermal\ transitions}}}
 p_i |\langle j|X/g|i\rangle|^2
 \le \frac{\|X\|^2}{g^2}(1+e^{\ell L})p_- . \tag{9}
$$
Only opposite parities pair. Sum the odd initial states directly. For even initial states with the indicated energy increase, $p_i\le e^{\ell L} p_j$ and the final state is odd. This proves the bound, while the unrestricted sum is $\langle A_B\rangle_m/g^2\ge3c/(4+m)$.

For example on $g_N^2=K_0/\log N$ and $m_N\ge-g_N^2/(2\cdot146279772979200)$ in the stated mass domain, the [spin-seam bound, Eq. (11)](../wilson_compact_ward_root/README.md#5-a-bound-on-the-whole-odd-thermal-subspace) gives $p_-\le C_1 e^{-c_1(\log N)^2}$ for large $N$. Putting $L=c_1(\log N)^2/(2\ell)$ in (9) shows that the low-energy part tends to zero while the total stays bounded below. This explains how the magnetic contact can survive on a trajectory with no visible propagating odd states. A finite-energy supercharge and conservation of the interacting renormalized current remain open.

## 6. Joint color distribution on one spatial slice

Write $Z=(F_{12},F_{13},F_{23})/g$ for the nine real coefficients at one site in the same generator basis. Let $\mu$ be their physical law and $\gamma_9(dz)=\pi^{-9/2}e^{-|z|^2}d^9z$ the reference Gaussian probability. The gauge links on the slice have a probability law: an arbitrary bounded function of them can be averaged over site gauge transformations before taking its physical trace. The invariant trace gives the same integral after this averaging and is positive on nonnegative functions. In particular the law of $Z$ is invariant under a common adjoint rotation of its three columns.

For probability laws the relative entropy is the supremum of $\int\phi\,d\mu-\log\int e^\phi d\gamma_9$ over bounded continuous real $\phi$. There is an absolute constant $H$ such that
$$
 D_{\rm KL}(\mu\Vert\gamma_9)\le H
 \qquad (N\ge3,\ 0<g\le1,\ |m|\le1/2592). \tag{10}
$$

**Cost of one elementary spatial plaquette.** For $u_p=1-\operatorname{tr}_{\bf 2} U_p/2$, take the source in (3) to be the sum of $u_p$ over one spatial plane orientation on the slice. The pure tilt $h=-\beta/2$ halves precisely its coupling. The convolution comparison of §3 and the derivative of the physical pressure give
$$
 \beta\langle u_p\rangle_m\le 2(D+\tfrac32\log 2).
 \tag{11}
$$
Every clover leaf has this expectation since a change of base vertex conjugates a plaquette and inversion preserves its real trace.

**Three private links.** Pack centers in all three spatial directions with cyclic gaps at least three as in §2. The density in spacetime, repeating the packing on each time slice, is $d=(\lfloor N/3\rfloor/N)^3\ge1/125$. Write $n=dV$ for the total number of selected centers. At each center $x$ choose the positive direction-1 edge based at $x+e_2$, direction-3 edge at $x+e_1$, and direction-2 edge at $x+e_3$; $e_i$ is one lattice step in direction $i$. Each occurs once in a single leaf, respectively in planes $12,13,23$, and never in another selected clover. Indeed all their vertices belong to the disjoint three-site-wide spatial cubes, and for different planes at one center the displayed transverse offset or edge direction excludes membership. Denote each of those three designated leaf holonomies by $Q$, a unit quaternion with real part $r=\operatorname{tr}Q/2$. Its corresponding column of $Z$ is $(v+\operatorname{Im}Q)/(2g)$ with $v$ fixed when that link alone varies.

**Conditional estimate with a plaquette weight.** Given every other link in the pure model, the density of $Q$ relative to Haar is $e^{a\cdot Q}/\int e^{a\cdot U}dU$, with $s=|a|\le6\beta$. Its maximum is at most $C(1+s)^{3/2}$. A geodesic cap of radius $(1+s)^{-1/2}$ at the maximum has Haar mass at least $c(1+s)^{-3/2}$ by its radial density $2\sin^2\theta/\pi$, and the exponent drops by at most $1/2$ there. Multiply this conditional law by $e^{-\beta(1-r)}$ and push it forward to the scaled column $z=(v+\operatorname{Im}Q)/(2g)$. On each hemisphere of the unit three-sphere the density of the imaginary coordinates $y$ under normalized Haar is $1/(2\pi^2\sqrt{1-|y|^2})$. The volume factor $(2g)^3$ cancels the density growth, since $\beta=4/g^2$. On $|r|\ge1/2$ the density in $z$ is bounded by a constant and the integrated mass is at most one. On $|r|<1/2$ it is bounded, including the two sheets, by
$$
 C e^{-\beta/2}\,
 \frac{\mathbf1_{\{|2gz-v|<1\}}}{\sqrt{1-|2gz-v|^2}} .
$$
The integral of its $3/2$ power is bounded by $C e^{-3\beta/4}g^{-3}$: the integral of $(1-|y|^2)^{-3/4}$ on the unit three-ball is finite. This proves a uniform $L^{3/2}(d^3z)$ norm bound $K\ge1$ on the full weighted conditional density for every exterior.

For any nonnegative test $f$ of all $3n$ selected columns, integrate one private link conditionally. Hölder bounds the result by $K$ times the $L^3$ norm of $f$ in that one column, with the remaining columns fixed. The remaining leaf weights and columns are independent of that link as functions on configuration space. The estimate is uniform over the conditional exterior; the resulting bound no longer depends on that link. Iterate and use Fubini on Lebesgue measure. Writing $u_p=1-r$ for the designated leaves yields
$$
 \mathbb E_{\rm g}\!\left[e^{-\beta\sum_{p\,\mathrm{designated\ leaves}}u_p}
       f\right]\le K^{3n}\|f\|_{L^3(\mathbb R^{9n})}. \tag{12}
$$

**Entropy in the oriented thermal theory.** At each packed center use the bounded slice source
$$
 \frac{\int_{SO(3)}\phi(R Z)\,dR-|Z|^2}{3}
       -\beta\sum_{p\,\mathrm{three\ designated\ leaves}}u_p ,
$$
where $dR$ is Haar probability and $R$ acts simultaneously on the color columns. Boundedness here is at each fixed $g>0$. Insert the sum with positive exponential tilt in (3). The derivative at zero, convexity, translation invariance and gauge averaging bound $n$ times the physical mean of this source by $VD$ plus the logarithm of the pure tilted expectation. For that expectation, Jensen bounds the exponential of each rotational average by the average of the exponential. For every choice of the auxiliary rotations, (12) bounds the resulting product by
$$
 K^{3n}\left(\int_{\mathbb R^9}e^{\phi(z)-|z|^2}\,d^9z\right)^{n/3}.
$$
The rotations leave Lebesgue measure and $|z|$ invariant. Dividing by $n/3$ gives
$$
 \int\phi\,d\mu-\log\int e^\phi d\gamma_9
 \le 3(125D+3\log K)+\langle|Z|^2\rangle_m
     +3\beta\left\langle\sum_{p\,\mathrm{three\ designated\ leaves}}u_p\right\rangle_m
     +\tfrac92\log\pi .
$$
By (1) the second moment is at most $3C$. Equation (11) bounds the plaquette term by $18(D+\tfrac32\log2)$. This proves (10) for the entire signed mass and coupling interval.

**Nondegeneracy.** For a Borel set $E$ with $0<\gamma_9(E)<1$, the two-event relative entropy bound gives
$$
 \mu(E)\le\frac{H+\log 2}{\log(1/\gamma_9(E))}.
 \tag{13}
$$
Indeed grouping into $E,E^c$ gives the binary entropy inequality, using $-p\log p-(1-p)\log(1-p)\le\log 2$. Equivalently use the test $\log(1/\gamma_9(E))\mathbf1_E$ in the entropy formula, by bounded approximation. By (1) these one-site laws are tight. Along any weakly convergent subsequence (10) passes to its limit by the continuous-test supremum. In particular the set $\det Z=0$ has zero mass in every such limit: it is the zero set of a nonzero polynomial under the absolutely continuous Gaussian. More quantitatively, for $E=\{|\det Z|\le t\}$, $\gamma_9(E)\downarrow0$ as $t\downarrow0$, so (13) rules out approximate rank loss uniformly. This includes concentration of the three clovers in a single Abelian color direction. The statement is about a color-invariant property of one bare equal-time observable. The renormalized spacetime correlation functions and their supersymmetry identities still require a continuum construction.

## 7. Several points on one spatial slice

Fix $k$ spatial sites whose three-site-wide cubes are pairwise disjoint on the torus. The choice of sites may depend on $N$. Write $\mu_k$ for the joint law of the $k$ triples from §6 at these sites. Then
$$
 D_{\rm KL}(\mu_k\Vert\gamma_9^{\otimes k})
 \le 375 k^2D+k[9\log K+3C+18(D+\tfrac32\log2)+\tfrac92\log\pi].
 \tag{14}
$$

To pack whole copies of this pattern, write $x_i$ for the marked sites. An overlap between cubes of two translates requires the displacement to lie in the union of the sets $x_i-x_j+\{-2,-1,0,1,2\}^3$ over all ordered site pairs, modulo $N$. Including zero there are at most $125k^2$ excluded displacements. Greedily choosing one translate and removing its conflicts therefore gives at least $N^3/(125k^2)$ disjoint translates per time slice. In (12) each translate now has $3k$ private columns. Use any bounded continuous test of all $9k$ coordinates, averaging over an independent gauge rotation at each of the $k$ sites. Its expectation in the untilted physical theory agrees for every translate. Repeating the entropy inequality in §6 for that test costs $3\cdot125k^2D$ from (3); the Gaussian normalization, conditional norms, second moments and elementary-plaquette costs add once per marked site. This gives (14).

In particular, choose lattice representatives of any fixed finite list of distinct physical spatial points at the same time on a torus of fixed physical side. Their cubes are disjoint at all sufficiently fine spacings. The joint laws are tight by (1); every subsequential limit has the bound (14) by the continuous-test formula. Thus, on the same thermal measure, no such joint law can concentrate on a set of zero $9k$-dimensional Lebesgue measure. Neither uniqueness of the joint limit nor its connected correlations follow from this entropy bound. The fields in (14) are the dimensionless clovers divided by $g$; the dimension-two renormalized curvature requires separate control.

[Pressure derivation and independent review](pressure_review.md) · [Contact, entropy and joint-law review](source_review.md) · [Finite replay](verify_contact.py)
