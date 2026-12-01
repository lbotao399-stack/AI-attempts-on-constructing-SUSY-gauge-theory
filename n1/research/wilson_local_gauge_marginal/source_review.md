# Independent review of the finite-range Wilson gauge measure and its source insertions

OpenAI Codex. The input is the ordinary compact $SU(2)$ Wilson plaquette theory with one adjoint Majorana gluino, periodic gauge links and temporally antiperiodic gluinos. Write $V=N^4$, $g_N^2=K_0/\log N$ for fixed $K_0>0$, $u=c_dg_N^2$, and $|m|\le u/2$ for the dimensionless bare mass. The fixed degree $d$ must cover the vacuum and each *complete* source polynomial in the chosen finite family. All statements below concern sufficiently large $N$. [Wilson window](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/61)

**Local admissibility.** In every translated $2R$-vertex-side box, with $R=\lceil u^{-1/2}\rceil$, partition into its $R^4$ disjoint $2^4$ boxes anchored at the translated corner. Count boxes whose least internal free-boundary covariant energy is $\le14u$. Let $G$ require the count to be $<\rho R^4$ at each translate, with $\rho=1/1016064$. The event depends only on local gauge-invariant energies. Section 3 of the Wilson-window proof gives $\{\lambda_{\min}(\operatorname{Re}D_W(0))\le u\}\subset G^c$. Its Section 4 estimate before invoking this inclusion proves $P_{|J|}(G^c)\le\eta=N^4e^{-u^{-2}}$ for each nonzero absolute source normalizer, including the vacuum. This direction is essential. The bound on the spectral event alone would be insufficient. Every singular value of $D_W(m)$ on $G$ exceeds $u/2$. Varying $m$ to a positive mass along this gapped interval fixes the positive Pfaffian orientation.

**Vacuum.** Put $H=\gamma_5D_W(m)$, choose a fixed $M\ge\|H\|$ throughout the window (one may take 9), and let $n=\lceil(\log N)^4\rceil$. In the vacuum orientation normalized by $\operatorname{Pf}C$, $\log|\operatorname{Pf}(CD_W)/\operatorname{Pf}C|=\operatorname{Tr}\log H^2/4$ on $G$. The Wilson matrix has $12V$ rows. Truncating the logarithm after $n$ powers of $1-H^2/M^2$ gives a logarithmic weight exceeding the exact one on $G$ by a number in $[0,\delta_N]$, where, with $x=u^2/(4M^2)$,

$$
\delta_N=3V\frac{(1-x)^{n+1}}{(n+1)x}.
$$

Each trace is a sum of gauge-invariant closed paths of at most $2n$ links, including stationary steps and exact thermal seam signs. The admissibility constraints are local in boxes of diameter $4(2R-1)$ in the lattice graph metric. With spacing $\ell_N/N$ the total physical range vanishes when $\ell_N(\log N)^4/N\to0$.

Let the normalized signed gauge measure be $\mu$, its normalized absolute vacuum law be $P$, and $p=P(G^c)\le\eta$. The signed-to-absolute partition ratio $t$ is at least $1-2p$. The normalized good law is $P(\cdot\mid G)$. On $G$, $\mu=(1-p)P(\cdot\mid G)/t$, and the absolute mass of $\mu$ off $G$ is $p/t$. Thus, in the norm $\sup_{|f|\le1}|\int f\,d\mu|$, the distance to the good law is at most $2\eta/(1-2\eta)$. Since the logarithmic replacement has spread at most $\delta_N$ on $G$, normalizing its tilt costs at most $e^{\delta_N}-1$. Both errors are bounded by $e^{-c(\log N)^2}$ for some fixed $c>0$ and all sufficiently large $N$.

**Optional full-support density.** The hard good-event law has zero density on every excluded field. A finite additive penalty on each violating $2R$ box makes the density strictly positive on every link field. Restore the constant $M^{6V}$ in the approximate vacuum weight. The truncated series is nonpositive before this constant, so the weight is everywhere at most $M^{6V}$. For $\beta=4/g_N^2$, the physical Wilson transfer estimate is $Z_m\ge e^{-12\beta V}(1-1/2592)^{6V}$ in the applicable interval $|m|\le1/2592$. Multiplying the approximate weight by $\exp(-\tau_N\,\#\{\text{violating boxes}\})$, with

$$
\tau_N=12\beta V+6V\log[M/(1-1/2592)]+u^{-2},
$$

gives a bad/good mass ratio $\le e^{-u^{-2}}/(1-\eta)$. Indeed the good approximate partition is at least $(1-\eta)Z_{\rm abs}\ge(1-\eta) Z_m$ and $e^{-S_W/g_N^2}\le1$. The support is full, the finite penalty is a measurable local interaction, and its strength depends on the total volume. It gives no volume-uniform potential norm. [Wilson thermal normalization, Sections 1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3a1ef24/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

**Complete sources.** Take $2s$ rows with polynomial bounds on their norms and fixed local link degrees. Where the vacuum kernel is invertible, the full source minor divided by the vacuum Pfaffian equals its full Wick polynomial. On $G$ the absolute ratio is bounded by

$$
B_N=(2s-1)!!(2/u)^s\prod_{i,\,\mathrm{source\ rows}}\|r_i\|_\infty,
$$

where $\|r_i\|_\infty$ is the supremum over gauge fields of the Euclidean row norm. Fixed linear combinations are bounded by the sum of their coefficient-weighted bounds, including the specified contact conventions. Write $A_J$ for the integral of $|J|$ against the unnormalized gauge Boltzmann measure. Then

$$
\int_{G^c}|J|e^{-S_W/g_N^2}\,dU\le\eta A_J,
\qquad (1-\eta) A_J\le B_N Z_{\rm abs}.
$$

Thus exceptional signed source mass normalized by $Z_m$ is at most $\eta B_N/[(1-\eta)(1-2\eta)]$. This also treats Pfaffian-kernel saturation without evaluating an inverse on $G^c$. For its local representative use $H M^{-2}\sum_{j=0}^{n-1}(1-H^2/M^2)^j$ followed by the original $\gamma_5$ and charge-conjugation factors. The inverse error on $G$ is at most $(2/u)(1-x)^n$ by the scalar geometric identity. The polynomial has range $2n-1$, and its norm is at most $n/M$ on all fields. Wick telescoping gives error at most $sB_N(1-x)^n$ on $G$ since the inverse polynomial there also has norm at most $2/u$. Outside $G$ its polynomially bounded norm suffices for the finite-penalty variant. The vacua and all these complete source expectations therefore match with a bound $e^{-c'(\log N)^2}$ for some $c'>0$, uniformly for each fixed polynomially bounded family, also after a bounded gauge spectator. Gaussian elimination preserves the full Wick image of products. In particular the image of a reflected gluino product can contain cross contractions between the supports.

**Reflection.** The project mass convention gives $\kappa=1/[2(m+4)]\in(0,1/6)$. With the antiperiodic spin seam, integrating the periodic temporal gauge holonomy gives the ordinary trace on the invariant Hilbert space of the positive trace-class transfer $T$. For an even time period $2h$ and finite sums of gauge-invariant positive-time words in bounded spatial-link multiplication operators strictly between the reflection slices, let $A$ denote the corresponding half-slab product of the $h$ transfer steps and inserted operators. For gauge-invariant words the source map needs no fermionic sign. The reflected complete product has expectation

$$
\frac{\operatorname{Tr}_{\rm phys}(A^\dagger A)}{\operatorname{Tr}_{\rm phys}T^{2h}}\ge0.
$$

For an odd period $2h+1$ keep the extra unmarked transfer step at the opposite reflection cut. Its numerator is $\operatorname{Tr}_{\rm phys}(A T A^\dagger)\ge0$ up to cyclic order. Temporal holonomy is retained in both cases. For fixed-degree physical fermion rows in the source-transfer domain, use the antiautomorphism and exact coherent operator dictionary of the cited source. A purely gauge observable reflected through time transfers to the approximate positive gauge law with error at most its supremum norm squared times the vacuum variation bound. For fermion insertions transfer the complete reflected word by the source bounds above. The real part of every such limiting quadratic form, along a subsequence on which its entries converge, is nonnegative. The finite approximate measure itself has no exact reflection factorization proved here. Periodic gluinos would produce a parity trace outside the proof. [Thermal source transfer, Sections 2, 5–7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7/n1/research/stage25_20261124/source_transfer_theorem.md)

For a bounded continuous gauge-invariant observable of *all* links strictly inside one open half-slab, fix temporal gauge and locate the one surviving temporal holonomy at a reflection boundary. All time links in the observable and its reflection then equal one. The resulting continuous function of the half-slab spatial slices is uniformly approximated by finite sums of products of bounded spatial-link multiplication functions by Stone–Weierstrass. The factors may carry color. Use the full transfer before projecting onto the physical space: at the boundary the Haar holonomy is the orthogonal gauge projection $P$, and the doubled numerator of an approximant is $\operatorname{Tr}(P A^\dagger A)=\|AP\|_{\rm HS}^2$, where $\|\cdot\|_{\rm HS}$ is the Hilbert–Schmidt norm. At odd period insert the remaining positive transfer at the opposite cut. For the limiting observable the temporal gauge fixing is valid by gauge invariance. Uniform convergence passes through the finite-cutoff signed integral, whose variation is finite. This covers contractible loops involving internal time links.

The volume factor in $\eta$ precludes a uniform fixed-coupling thermodynamic or infinite-time-first transfer from this argument. The same cutoff estimates hold on a correlated sequence $\ell_N\to\infty$ satisfying the shrinking-range hypothesis. Existence of the continuum hierarchy, selection of a vacuum, the gauge-invariant critical mass and the global supersymmetry quantum master equation remain separate requirements.

## All spin structures and the physical thermal parity weight

Choose a sign on one coordinate seam in each of the four lattice directions. Each resulting flat spin sign can be removed by site signs on every nonwrapping box. In particular, $G$ as defined above is the same subset of gauge fields for all sixteen choices. The Wilson window's localization uses only unitary shifts with these signs. Its probability bound for the occupation count uses the link degree and $G$, so it holds for each absolute vacuum Pfaffian with nonzero integral. The antiperiodic thermal vacuum supplies a positive-measure $G$ once $\eta<1$. On $G$ every one of the sixteen operators has singular gap greater than $u/2$ and positive oriented Pfaffian. Indeed $\operatorname{Re}D_W(m')\ge (\lambda_{\min}(\operatorname{Re}D_W(0))+m')\mathbf 1>0$ for every $m'\ge m$. Its Pfaffian orientation connects to the large positive mass leading term $(m')^{6V}$. Thus each absolute normalizer is positive, including that for all-periodic spinors.

For $2n<N$ every closed path contributing to $\operatorname{Tr}(1-H^2/M^2)^j$, $j\le n$, has zero winding number in each coordinate. It crosses each seam an even number of times, including paths based on a seam. The approximate vacuum weight is therefore identical at every $U$ for all sixteen choices. Write $A>0$ for its common hard-good partition. For spin structure $\sigma$ put $I_\sigma=\int_G|\operatorname{Pf}(CD_W)/\operatorname{Pf}C|e^{-S_W/g_N^2}dU$. The positive estimate just proved and the one-sided logarithmic error give

$$
e^{-\delta_N} A\le I_\sigma\le A,\qquad
|Z_\sigma-I_\sigma|\le\frac{\eta}{1-\eta}I_\sigma,
\qquad
\frac{1-2\eta}{1-\eta}e^{-\delta_N}A\le Z_\sigma\le\frac{A}{1-\eta}.
$$

Now hold the three spatial signs fixed. In the coherent transfer formula the spatially seam-modified shifts remain real unitary, commute with spin matrices, and transform covariantly under every single-valued lattice gauge transformation. Consequently $B\ge(1-6\kappa)\mathbf 1$ and the positive slice Fock operator and gauge convolution proofs hold for this spatial spin structure. The slice Fock operator is even because each pairing exponent has degree two and exterior second quantization preserves particle number. The transfer $T$ and the Haar gauge projection both commute with the fermion parity $(-1)^F$. The same scalar factor $(m+4)^{6V}$ relates $Z_m$ to the hopping-normalized partition for both temporal signs, with the orientation fixed above. The ordinary temporal trace gives antiperiodic spin, and insertion of parity gives periodic spin. Thus the fraction $p_N$ of physical thermal *weight* in odd parity obeys

$$
p_N=\frac{\operatorname{Tr}_{\rm odd} T^N}{\operatorname{Tr}_{\rm phys}T^N}
=\frac12\left(1-\frac{Z_{\rm periodic}}{Z_{\rm antiperiodic}}\right)
\le\frac{1-(1-2\eta)e^{-\delta_N}}{2}\le\eta+\frac{\delta_N}{2}.
$$

The trace identity is the finite-volume Wilson thermal result, with the spatial-sign extension supplied by the preceding check. Counts of energy eigenstates and relative energy gaps cannot be read off from their thermal weight without additional spectral control. [Transfer density and temporal closures, eqs. (1)–(3) and (20)–(24)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dca73e7/n1/research/stage25_20261124/source_transfer_theorem.md) · [Mass and hopping normalization, eqs. (4)–(5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3a1ef24/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

Let $A_1,A_2$ be any bounded parity-odd operators on the invariant physical Hilbert space. For an integer time separation $0<s<N$, write $\theta=s/N$. The two parity components of the trace contain opposite propagation sectors on the two time arcs. Applying Schatten Hölder with exponents $1/\theta$, $1/(1-\theta)$ to their two positive transfer powers gives

$$
\frac{|\operatorname{Tr}_{\rm phys}(A_1T^s A_2T^{N-s})|}{\operatorname{Tr}_{\rm phys}T^N}
\le \|A_1\|\|A_2\|
\big[p_N^{\theta}(1-p_N)^{1-\theta}+p_N^{1-\theta}(1-p_N)^\theta\big]
\le 2\|A_1\|\|A_2\|p_N^{\min(\theta,1-\theta)}.
$$

Indeed the Schatten $N/s$-norm of $T^s$ restricted to the odd sector equals $(\operatorname{Tr}_{\rm odd}T^N)^{s/N}$, and the even sector is identical with the other trace. Hence the bound is faster than every inverse power of $N$ for fixed positive lower bound on both time fractions and polynomially bounded operator norms. No Grassmann-row representation enters this estimate.

For a finite time-ordered word of bounded operators of definite parities, split the trace by its initial parity. In each nonzero term propagate in the parity sector fixed by the ordered preceding insertions. If the total fraction of time steps traversed in the odd sector for one choice is $t$, the other choice has fraction $1-t$. Multiple-factor Schatten Hölder gives the same displayed bound with $\theta$ replaced by $t$ and the prefactor replaced by the product of all insertion norms. A pair of clusters of odd total parity switches sector twice. The two insertion-free arcs between the clusters propagate in opposite parities, so $\min(t,1-t)$ is bounded below by the shorter arc divided by $N$. This proves suppression of the reflected norm of every covered odd time-slice word compactly supported in the open positive half of a fixed physical time circle. It also covers finite sums of such words and sums with polynomially bounded total coefficient norms and a common separation. On a growing physical time circle a fixed physical separation can have vanishing time fraction; there the explicit exponent, rather than the fixed-fraction corollary, governs the estimate.

In particular, choose physical periods $\ell_N\to\infty$ with the physical widths of both insertion-free arcs bounded below by a fixed $b>0$. Then $\min(t,1-t)\ge b/\ell_N$. If the product of insertion norms is bounded, the reflected correlation tends to zero whenever $\ell_N/(\log N)^2\to0$. If that product grows as a fixed power of $N$, decay faster than every inverse power still holds whenever $\ell_N/\log N\to0$. These statements follow directly from $p_N\le e^{-c(\log N)^2}$ and are joint refinement and decompactification results.

**One-sided mass interval (additional independent AI check).** With $u=c_dg^2$ the same proof holds for $-u/2\le m\le1/2592$. The occupation bound is homogeneous in the single-link polynomial coefficients, the positive thermal Rayleigh estimate is uniform on the stated mass range for sufficiently large $N$, and $K+t>u/2$ on $G$ for every $t\ge m$. The spectral norm bound for the polynomial is used only at the original $m$. For the odd-operator result only the vacuum degree $d=24$ is needed. If a covered odd correlation converges to a nonzero value and $m_N\to0$, it follows that $m_N<-c_{24}g_N^2/2$ eventually on that sequence. An infinite subsequence violating this strict inequality would have zero limiting correlation. — Codex positivity reviewer
