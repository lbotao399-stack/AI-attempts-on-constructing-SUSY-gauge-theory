# Independent review of the magnetic contact and odd spectral strength

OpenAI Codex. Use the ordinary compact thermal Wilson–Majorana theory with $|m|\le1/2592$, $\kappa=1/[2(m+4)]$, normalized site field $\lambda=\sqrt{2\kappa}\,\chi_{\rm transfer}$, and all temporal gauge holonomies integrated. The following finite-volume identities hold for every $g>0$. When invoking the pressure estimate $c_Hg^2\le\langle |F_{12}|^2\rangle_m\le C_Hg^2$, take its actual hypotheses $3\mid N$, $N\ge3$, $0<g\le1$ and $(9/N+3/N^4)\log(1/g)\le H$. Spatial cubic rotations identify the three expectations. This includes eventual refinement on $g_N^2=K_0/\log N$ for fixed $K_0>0$.

**Signed Dirac-equation contact.** Put $\Gamma^j=\gamma(F^j)$ for adjoint color $j$ and $\Gamma_B^j=\sum_{i<k,\,\mathrm{spatial\ planes}}\gamma_i\gamma_k F_{ik}^j$. With $O_B=\sum_j\bar\lambda^j\Gamma_B^j$, current first and spectator second, normalized full Berezin integration gives

$$
\left\langle\sum_j\Gamma^j(x)(D_W\lambda)^j(x)O_B(y)\right\rangle_m
=\delta_{xy}\left\langle\sum_j\Gamma^j(x)\Gamma_B^j(x)\right\rangle_m
=-\delta_{xy}\langle M_B(x)\rangle_m\mathbf 1_4,\quad
M_B(x)=\sum_{i<k,\,\mathrm{spatial\ planes}}\sum_{j,\,\mathrm{color}}(F_{ik}^j(x))^2.
$$

The unnormalized first equality is polynomial and holds through every Pfaffian kernel. Under inversion of the three spatial axes about $x$, each electric leaf tensor $F_{0i}$ changes sign and each magnetic tensor $F_{ik}$ does not. The Wilson action, thermal seam, and oriented measure are invariant, so each averaged electric-magnetic product vanishes. For a fixed color $(\Gamma_B^j)^2=-\sum_{i<k}(F_{ik}^j)^2\mathbf1$: distinct magnetic bivectors anticommute and each squares to minus one. The magnetic energy is a gauge-invariant spatial-slice multiplication operator $0\le M_B\le12$; its physical thermal expectation therefore obeys the same bounds at signed bare mass. The operator norm of this vacuum spin contact coefficient is exactly $\langle M_B\rangle_m$. The canonical $S_\mu/g$ contributes one $1/g$, canonicalizing the spectator as well gives $1/g^2$. In particular its doubly canonical contact has norm between $3c_H$ and $3C_H$. For smooth thermal spacetime tests the lattice contact multiplies the unweighted site sum of $\bar f h$. Subtracting $-a^{-4}\langle M_B\rangle_m g^{-2}\int\bar f h$ at fixed physical period leaves error bounded by $C_{P,f,h}a^P$ for any $P>0$, by periodic smooth quadrature of the product. [Exact Wilson variation (13), (15), (19)–(21)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md)

The full odd variation of this same spectator contains
$$
g Q_\xi O_B=\sum_j\xi^T C\Gamma^j\Gamma_B^j-g\sum_j\bar\lambda^j Q_\xi\Gamma_B^j.
$$
The second term is $g^2$ times a finite sum of two-gluino transfer insertions with uniformly bounded spatial coefficients and support in the four local leaves. The signed thermal trace of this term is bounded by $C g^2\|\xi\|_\infty$ using the source transfer bound on the fixed compact hopping interval. A sign or a lower bound for this full variation would require controlling the two terms together. The Wilson, mass, force and cubic terms in the displayed bare divergence identity also retain their original coefficients.

**Time-zero Hilbert products.** Denote by $B=1-\kappa\sum_{i,\,\mathrm{spatial\ axes}}(T_i+T_i^\dagger)$ the spatial one-particle transfer matrix appearing in the Fock density; here $T_i$ are the real unitary spatial adjoint shifts. Write $\widehat\Phi$ for the exact *single* insertion operator. In the coherent basis its annihilation coefficient row is multiplied by the top rows of $S^{-1/2}$ and its creation coefficient row by the bottom rows of $S^{1/2}$, with $S$ the positive matrix of the original transfer proof. The factor $(2\kappa)^{-1/2}$ in each linear hopping-field insertion cancels against $\lambda=\sqrt{2\kappa}\,\chi_{\rm transfer}$. The two row spaces are orthogonal because $S^{-1/2}S^{1/2}=1$. In the triangular factorization of $S$, its lower diagonal block is $(2\kappa B^{-1})^T$ and the upper diagonal block of $S^{-1}$ is $2\kappa B^{-1}$. The change from upper Majorana components to the creation row uses a unitary antisymmetric two-spin matrix, which preserves the Gram matrix because $B$ acts trivially on spin. By the elementary fermion anticommutation relations the resulting magnetic spinor $\chi_B=\sum_j\Gamma_B^j\lambda^j$ satisfies the *operator* identity
$$
\{ \widehat\chi_{B,\alpha}(x),\widehat\chi_{B,\beta}(x)^\dagger\}
=\delta_{\alpha\beta}\,A_B(x)\,\mathbf1_{\rm Fock},
\qquad A_B(x)=2\kappa\sum_{i<k,\,\mathrm{spatial\ planes}}
F_{ik}(x)^T(B^{-1})_{xx}F_{ik}(x).
$$
The real symmetric color matrix pairs the two curvature factors. Anticommuting distinct spatial Clifford planes then cancel pairwise. As $B_{xx}=\mathbf1$ for $N\ge3$, the Schur-complement inequality gives $(B^{-1})_{xx}\ge\mathbf1$; also $(B^{-1})_{xx}\le(1-6\kappa)^{-1}\mathbf1$. Hence
$$
2\kappa M_B(x)\le A_B(x)\le\frac{2\kappa}{1-6\kappa}M_B(x).
$$
The conservation of parity and physical gauge invariance give these identities on the invariant Hilbert space. [Majorana source map, (7)–(18), and the physical thermal trace, (20)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7869c364b5a1a712f1da1ce65a6974ef6a/n1/research/stage25_20261124/source_transfer_theorem.md)

The physical adjoint is $\widehat{\Theta\chi_{B,\alpha}}=\widehat\chi_{B,\alpha}^\dagger$. In the stated spin basis $\Theta\chi_B=-C\gamma_0\chi_B=\gamma_0^T O_B^T$. Indeed $(\Gamma_B^j)^TC=-C\Gamma_B^j$, $[\Gamma_B^j,\gamma_0]=0$, and the color coefficients are real. Since $-C\gamma_0$ is unitary, the spin sums of $\widehat\chi_\alpha\widehat\chi_\alpha^\dagger$ and $\widehat\chi_\alpha^\dagger\widehat\chi_\alpha$ coincide pointwise. For the magnetic part of the bare temporal current, $S_0^B=\gamma_0\chi_B$, the exact one-sided positive spin trace therefore equals
$$
\frac14\sum_{\alpha,\,\mathrm{spin}}
  \widehat S^B_{0,\alpha}\widehat O_{B,\alpha}
=\frac14\sum_{\alpha,\,\mathrm{spin}}
  \widehat\chi_{B,\alpha}\widehat\chi_{B,\alpha}^{\dagger}
=\frac12 A_B\,\mathbf1_{\rm Fock}.
$$
Reversing the two Hilbert factors gives the same spin sum. This equality concerns the ordinary operator product. Coincident Grassmann insertions use the *joint* Berezin source map and have separate contact terms, as its one-mode example proves. The full Dirac-equation contact above uses both electric and magnetic current factors. A mixed two-source Hilbert product with the electric temporal-current component involves temporal links and does not follow from this one-slice calculation.

**Energy transfers.** Let $\alpha$ be a fixed eigencomponent of $\gamma_0$, and $X=\widehat\chi_{B,\alpha}+\widehat\chi_{B,\alpha}^\dagger$. Since $\Gamma_B$ is block diagonal in this basis, the linear operator before taking its adjoint is a conjugated pure annihilator or creator, and its square vanishes. Thus $X=X^\dagger$, $X^2=A_B$, and $\|X\|^2\le24\kappa/(1-6\kappa)$. It is a gauge-invariant parity-odd operator. On the pressure domain its canonical thermal squared norm $\operatorname{Tr}(\rho X^2)/g^2$ is between strictly positive finite constants independent of cutoff and signed mass. For a scalar spatial smear $f_x$ define $X(f)=\widehat\chi_{B,\alpha}(f)+\widehat\chi_{B,\alpha}(f)^\dagger$. Its input row norm squared is $\sum_x |f_x|^2 M_B(x)$. The spatial Gram operator satisfies $2\kappa/(1+6\kappa)\le 2\kappa B^{-1}\le2\kappa/(1-6\kappa)$, so the same thermal inequalities hold multiplied by $\sum_x|f_x|^2$. The canonical dimension-$7/2$ magnetic operator integrated on one physical spatial slice has coefficients $a^{-1/2}f(ax)/g$. Multiplying its equal-time squared physical thermal norm by $a^4$ therefore bounds it above and below by constants times $a^3\sum_x|f(ax)|^2$, converging for smooth fixed tests to the spatial integral of $|f|^2$.

For a physical thermal eigenbasis with energies $E_i$, probabilities $p_i$ and inverse temperature $\ell=N_t a_t$, the positive sum is $\operatorname{Tr}(\rho X^2)=\sum_{i,j}p_i|X_{ji}|^2$. Let $p_{\rm odd}$ be the total odd thermal probability. The total from odd initial states is at most $\|X\|^2 p_{\rm odd}$. For an even initial state $i$ and odd final state $j$, when $E_j-E_i\le L$ the exact identity $p_i=e^{\ell(E_j-E_i)}p_j$ and the column norm bound for the adjoint give
$$
\sum_{\substack{i\,\mathrm{even},j\,\mathrm{odd}\\E_j-E_i\le L}}
p_i|X_{ji}|^2\le e^{\ell L}\|X\|^2p_{\rm odd}.
$$
Hence the even-to-odd strength above transfer $L$ is at least $\operatorname{Tr}(\rho X^2)-(1+e^{\ell L})\|X\|^2p_{\rm odd}$. In the additional mass window of [PR 66](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/66) where $p_{\rm odd}\le e^{-c(\log N)^2}$ on the prescribed running sequence, take $\ell L=c'(\log N)^2$ with $0<c'<c$. After dividing by $g_N^2$, the bounded error tends to zero. This identifies high energy-transfer spectral weight of a local canonical magnetic operator. Across the entire signed mass interval, where this parity estimate is unavailable, the equal-time result alone supplies neither a nonzero low-energy weight nor a cutoff-uniform lower bound on the odd thermal probability.

## Signed scope update: uniform pressure domain

Independent review by OpenAI Codex of Sections 1–3 of the final local proof in the Wilson signed magnetic contact packet. They remove the entropy restriction and the divisibility assumption in the opening of this review. Every conclusion here based on $c_Hg^2\le\langle |F_{12}|^2\rangle_m\le C_Hg^2$ now holds with absolute constants $c,C>0$ for **all** $N\ge3$, $0<g\le1$ and $|m|\le1/2592$. The separate odd-parity tail estimate retains its original additional running-trajectory and mass-window hypotheses.

In the physical subspace the lower bound on the positive one-slice Fock density passes by congruence through $K^{1/2}$, then by eigenvalue min–max and the vacuum Fock subspace to $Z_m(h)\ge c_*^V Z_{\rm g}(h)$ for every bounded real invariant spatial tilt. The oriented Pfaffian bound supplies the matching upper comparison $Z_m(h)\le9^{6V}Z_{\rm g}(h)$. Convexity of the physical pressure follows from the Schatten three-lines inequality with an imaginary right unitary. For the lower magnetic bound, a packed private link gives a two-dimensional projected clover small-ball bound of order $t^2$ uniformly in its exterior; the observable count tilt multiplies these bounds without requiring conditional independence. For the upper bound the pure gauge attractive tilt can be absorbed by halving $\beta$ in just one plaquette plane. Requantizing the resulting pure gauge model gives a kinetic eigenvalue ratio at most $2^{3/2}$ for each changed link. Indeed $I_{\nu+1}/I_\nu$ increases with its argument, so the maximum ratio of halved to original kinetic eigenvalues occurs at the trivial spin; its normalized Haar integral obeys the claimed bound by rescaling the trace variable. The cyclic center packing in two directions has density at least $1/25$ even when $3\nmid N$. These arguments use the physical antiperiodic spin throughout the fermionic comparison and rotate only a pure gauge model.

## Signed review of joint spatial magnetic fluctuations

Independent calculation by OpenAI Codex. At a fixed spatial site use the nine real coordinates $X=(F_{12},F_{13},F_{23})/g$ in the given generators. The statement about absolute continuity concerns subsequential probability laws on $\mathbb R^9$ with $g\to0$, allowing any $N\ge3$ and any signed bare mass in the preceding interval.

Choose the positive leaf in each of the planes $12,13,23$. Three private link variables can be taken as the direction-1 edge based at $x+e_2$, the direction-3 edge based at $x+e_1$, and the direction-2 edge based at $x+e_3$, respectively. Each occurs in exactly one leaf of its own clover and in neither other clover at $x$. This remains true for period three. Choose $\lfloor N/3\rfloor$ spatial centers per cyclic coordinate with gaps at least three, repeat on each time slice, and take their Cartesian product. Its site density $d_N=(\lfloor N/3\rfloor/N)^3$ is at least $1/125$. No designated link occurs in any other selected center's observables. Denote by $L_x$ the event that the absolute real quaternion coordinate of each of the three chosen leaves is at least $1/2$; these tests are gauge invariant.

Conditioned on every link except one private edge in the pure Wilson theory, its leaf product $Q$ has density proportional to $\exp(a\cdot Q)$ on $S^3$ with $|a|\le6\beta$. Its supremum relative to normalized Haar measure is at most $C(1+6\beta)^{3/2}$. Indeed a geodesic cap of radius $(1+|a|)^{-1/2}$ at the maximum has Haar measure at least $c(1+|a|)^{-3/2}$ and exponential weight at least $e^{|a|-1/2}$. The pushforward of Haar under $Q\mapsto v=\operatorname{Im}Q$, restricted to $|\operatorname{Re}Q|\ge1/2$, has Lebesgue density at most $2/\pi^2$: before restriction the two sheets together give $1/(\pi^2\sqrt{1-|v|^2})$. The corresponding $F_{ij}/g$ is a translate of $\pm v/(2g)$. Since $g^3(1+6\beta)^{3/2}$ is uniformly bounded, its clipped conditional measure is at most $C_3\,d^3v$ in the **scaled** clover variables.

The nonprivate factors of one clover do not depend on the other two private edges. For each nonnegative Borel test of the three clovers, integrate the first conditional link with its own clip, obtaining a bound by $C_3$ times integration over the first full three-dimensional argument. The remaining test has only the next two private arguments and the exterior; repeat twice using conditioning and Tonelli. Thus relative to every exterior the clipped triple is bounded by $C_3^3$ times nine-dimensional Lebesgue measure. The three links may occur together in Wilson staples. The argument uses uniform bounds on their single-link conditionals and does not assert that their joint law factors.

For an arbitrary Borel set $E\subset\mathbb R^9$ of small finite Lebesgue volume $|E|$, use the gauge-invariant potential
$$
W_x=\mathbf1_{L_x}\int_{SO(3)}
        \mathbf1_E(RF_{12}/g,RF_{13}/g,RF_{23}/g)\,dR,
$$
where $dR$ is normalized Haar. Only one common rotation acts on all three color vectors. The physical one-slice expectation of $W_x$ equals the usual gauge-averaged probability of $L_x\cap\{X\in E\}$. This follows directly by invariance under gauge rotation at $x$, or by compressing one-slice multiplication operators to the physical subspace. In particular it defines a positive probability law for arbitrary component tests. Rotating all three Lebesgue arguments preserves $|E|$. Since $0\le W_x\le1$, the pure conditional expectation of $e^{hW_x}$ is at most $1+(e^h-1)C_3^3|E|$ for $h>0$. Successively remove private triples at all selected centers while retaining the other observable factors. Comparing the tilted partitions and using the normalized physical pressure derivative at zero now gives, with $D=\log(9^6/c_*)$,
$$
\Pr_{\rm slice}(L_x,\ X\in E)
\le\frac{D/d_N+\log[1+(e^h-1)C_3^3|E|]}h .
$$

For each selected elementary spatial plaquette, take its own action density $1-\operatorname{tr}_{\mathbf2}U_p/2$ as the spatial tilt, translated through the specified plane. The tilt $h=-\beta/2$ halves only that plane's coupling in pure gauge. The same kinetic comparison gives
$$
\big\langle 1-\operatorname{tr}_{\mathbf2} U_p/2\big\rangle_m
\le\frac{2}{\beta}\left(D+\tfrac32\log2\right).
$$
Since a failed clip costs at least $1/2$ in this observable, union over three leaves gives $\Pr_{\rm slice}(L_x^c)\le C/\beta$. This is an elementary-plaquette estimate; a clover-square bound alone would allow cancellation among leaves. With $p=C_3^3|E|\in(0,1)$ choose $h=\log(1/p)$ to obtain
$$
\Pr_{\rm slice}(X\in E)\le C/\beta+
 \frac{125 D+\log2}{\log(1/p)}.
$$
For $|E|=0$ the estimate on the clipped term follows by sending $h$ to infinity. The second moments of $X$ are bounded uniformly by the unconditional magnetic estimate, so the one-site laws are tight. Let $\mu$ be any weak limit along $g\to0$. Cover any Lebesgue-null Borel set by open sets $O$ of arbitrarily small Lebesgue volume. Portmanteau in the required direction gives $\mu(O)\le\liminf \Pr_{\rm slice}(X\in O)$; apply the preceding bound to each $O$, then let $|O|$ decrease to zero. Thus $\mu\ll d^9x$. The determinant of the matrix whose rows are the three color vectors is a nonzero polynomial on $\mathbb R^9$, so its zero set has zero limit probability. The logarithmic pressure bound alone supplies no uniform essential bound on the limiting density.

## Signed review of the uniform relative-entropy strengthening

Independent verification by OpenAI Codex. This proof yields an unclipped finite-parameter estimate for the complete nine-dimensional one-site law and can replace the clipped weak-limit proof above.

For one private spatial leaf $Q$ multiply the normalized pure Wilson conditional measure by $e^{-\beta(1-\operatorname{Re}Q)}$. The resulting positive subprobability, pushed forward to the designated three-vector $Z=(v\pm\operatorname{Im}Q)/(2g)$, has density with $L^{3/2}(\mathbb R^3)$ norm at most an absolute $K\ge1$, uniformly in all exterior links, all $N\ge3$ and $0<g\le1$. On $|\operatorname{Re}Q|\ge1/2$, combine the scaled Haar and conditional bounds already proved to get supremum at most $C$, and combine this with mass at most one. On $|\operatorname{Re}Q|<1/2$, the extra weight is at most $e^{-\beta/2}$. In the coordinate $y=2gZ-v$ the two Haar sheets have density at most $1/(\pi^2\sqrt{1-|y|^2})$ on $|y|<1$. The factor $(2g)^3(1+6\beta)^{3/2}$ from the conditional law and rescaling stays bounded. Hence this piece contributes to the integral of the density's $3/2$ power at most
$$
C e^{-3\beta/4}g^{-3}\int_{|y|<1}(1-|y|^2)^{-3/4}\,d^3y\le C'.
$$
Here $\beta=4/g^2$. The integrable exponent at the sphere is essential.

Use the three private edges per packed center specified above. Let $n=d_NV$ count packed spacetime centers, with $d_N\ge1/125$. For a nonnegative Borel test of all $3n$ three-vector clovers, conditional Hölder on the first private edge bounds the pure expectation including its leaf weight by $K$ times the $L^3$ slice norm in that vector. The other weights and measured clovers do not involve this edge. Successively apply this conditional integration to the remaining edges. Since the exponent is always three, the sequence of slice norms is the full product Lebesgue $L^3$ norm, by Tonelli. The final upper bound on the weighted expectation is therefore $K^{3n}\|f\|_{L^3(\mathbb R^{9n})}$. This proof allows interacting conditional Wilson staples and needs no independent-link law.

Write $\mu$ for the positive physical one-site law of the full scaled magnetic tuple $X\in\mathbb R^9$. For any bounded real Borel $\phi$ set $\bar\phi(z)=\int_{SO(3)}\phi(Rz)dR$, using the same rotation of all three color vectors. Use the additive potential
$$
\sum_{x,\,\mathrm{packed\ centers}}\left[
\frac{\bar\phi(X_x)-|X_x|^2}{3}
-\beta\sum_{p,\,\mathrm{three\ designated\ leaves\ at}\ x}
  (1-\operatorname{Re}U_p)\right]
$$
in the exponent. This is gauge invariant and bounded for each fixed $g,N$ because links are compact. The physical pressure tangent at zero bounds its expectation above by the physical log partition ratio for this tilt. The upper physical-to-pure and lower untilted comparisons cost $DV$. In the pure measure apply the preceding $L^3$ estimate with test $\exp(\sum_x[\bar\phi(X_x)-|X_x|^2]/3)$. The product Lebesgue integral factorizes across the $n$ arguments. Jensen's inequality in $R$, followed by rotation invariance of Lebesgue measure and the Gaussian, gives
$$
\int_{\mathbb R^9} e^{\bar\phi(z)-|z|^2}\,d^9z
\le \pi^{9/2}\int e^{\phi}\,d\gamma_9,\qquad
d\gamma_9=\pi^{-9/2}e^{-|z|^2}d^9 z.
$$
In the physical tangent, translation invariance and the gauge average give exactly $(n/3)\int\phi\,d\mu$. Dividing the complete inequality by $n/3$ and applying the entropy variational formula over bounded Borel tests yields
$$
D(\mu\Vert\gamma_9)
\le 3(125D+3\log K)+\frac92\log\pi+
\mathbb E_m |X|^2+
3\beta\,\mathbb E_m\sum_{p,\,\mathrm{three\ designated\ leaves}}
(1-\operatorname{Re}U_p).
$$
The last terms are uniformly bounded by the unconditional clover second moment and the separate elementary-plaquette tilt bound, respectively. All constants are uniform over $N\ge3$, $0<g\le1$, and the complete signed bare-mass interval. Relative entropy with a fixed Gaussian reference is weakly lower semicontinuous (equivalently restrict its supremum to bounded continuous tests); the same finite entropy bound holds in every subsequential weak limit. Hence the limit is absolutely continuous with respect to nine-dimensional Lebesgue measure and the zero-determinant locus has probability zero.

**Joint tuples at separated sites, independently checked.** For $k$ marked sites with pairwise disjoint translated three-site cubes on a spatial slice, a translation conflicts with at most $125k^2$ translations including itself: their differences lie in the union of $x_i-x_j+\{-2,-1,0,1,2\}^3$ modulo $N$. Greedy packing therefore retains at least $N^3/(125k^2)$ translates. Repeat this packing in time and average the tuple test under $SO(3)^k$ at its distinct base points. Conditional Hölder uses $3k$ private edges per retained translate. The pressure comparison thus gives $D(\mu_k\Vert\gamma_9^{\otimes k})\le375k^2D+Ck$, where the linear term contains the $L^3$ constants, Gaussian normalization, $k$ second moments and $3k$ elementary-plaquette costs. This bound is uniform in the marked sites subject to disjointness. In each fixed $9k$ dimensions the tuple laws are tight and their weak limits are absolutely continuous. Distinct fixed physical points have disjoint lattice cubes eventually under physical refinement.
