# A four-space scaling limit for every compact group and paired SQCD

This result is at **zero renormalized interaction**. It is useful to distinguish that limit from either the [non-Gaussian law of constant curvatures at finite volume](localization.md#4-a-finite-volume-observable) or an interacting continuum theory. All compact Haar links, including the global form of $G$, all four spin cuts, the massless adjoint and matter Majoranas, the original auxiliaries and the prescribed nonzero Yukawa coupling are present at each cutoff. We prove that there is one sufficiently fast weak trajectory giving the invariant free supermultiplets, their local currents and four charges. We make no assumption on the November interacting construction in this theorem.

## 1. Trajectory and observable domain

Fix a compact Lie group $G$ and an orthogonal representation $W$, allowing $W=0$. Paired SQCD means $W$ is the underlying real space of $N_f$ copies of a unitary representation, including the defining $SU(N_c)$ example. Use [the regulator](regulator.md) with $\mathcal W=0$ and
$$
            a=\ell/\sqrt N,\quad L=\ell\sqrt N,\quad
             t=N^{-2},\qquad 0<g_N<e^{-N}                                    \tag{1}
$$
for a fixed length $\ell>0$ and even $N\to\infty$. An additional **selection** on $g_N$ below is essential. No assertion is made for every coupling below $e^{-N}$. Use the physical columns in local frames
$$
       F=F_{g_N}/a^2,\quad \chi=\lambda/(\sqrt2 a^{3/2}),\qquad
       u_+=\phi/a,\quad u_-=\bar\phi/a,\quad \xi=\psi/(\sqrt2 a^{3/2}) .
$$
Use the projected oriented plaquette of [localization](localization.md), based at its first corner, so that no logarithm extension is needed. Use the corresponding free forward face at zero coupling. For a clover average use the same average in the reference. Take smooth joint smears of elementary fields, with parallel transports inside a fixed contractible patch, all color indices contracted invariantly after transport. Choose paths of length at most $N^2$ so that in every fixed patch all ordinary rectilinear choices eventually qualify. The seam is placed outside the patch. Use arbitrary compositions of a fixed finite number of the differences of [holonomy](holonomy.md). A second family consists of separated invariant Wick polynomial labels, using the infinite-lattice subtraction of [holonomy section 3](holonomy.md#3-wick-labels-and-the-resulting-uniform-comparison). It includes the local current and its enclosing surfaces. In a label with different stencil sites transport each component to its base before the invariant contraction. The same separated statement holds for covariant Wick tensors joined invariantly by such paths. Ordered odd slots and ordinary complex linear combinations are understood.

**Theorem.** There is a common sequence (1), with nonzero full denominators, for which these correlations tend to the $G$-singlet correlations of the following independent massless Gaussian multiplets on $\mathbb R^4$:
$$
 \begin{aligned}
  \langle F F\rangle(p)&=p\wedge\iota_p/|p|^2,\qquad
       \langle\chi\chi^T\rangle(p)=i\gamma\cdot p\, C^{-1}/|p|^2,\\
  \langle u_+u_-^T\rangle(p)&=I/|p|^2,\qquad
       \langle\xi\xi^T\rangle(p)=i\gamma\cdot p\, C^{-1}/|p|^2 .
 \end{aligned}                                                              \tag{2}
$$
The color identities are the adjoint and the real matter identity respectively. Equal-charge scalar covariances vanish. Use $d^4p/(2\pi)^4$ and the positive Grassmann exponent convention. The ordered limiting Wick labels have the corresponding Wick correlations. The physical singlet space, local action, translations, positivity, supercharges and vacuum are [given here](free_matter.md).

The finite theories with an additional fixed invariant cubic $\mathcal W=g\,\mathcal W_3$ have the same conclusion, including the corresponding choices of adjoint matter. At fixed $N,t>0$ its potential has nonnegative sign and its Hessian term tends to zero with polynomial domination, precisely the use in [localization](localization.md). This does not fix a nonzero extended-supersymmetry interaction.

## 2. One selection for all source coefficients

A diagonal argument based on the **complete finite array** suffices. In fact one need not evaluate a noncompact matrix integral to specify the tests for the diagonal. Fix a spanning tree in the box with no seam edges, and take all fields into the root frame by tree transport. Write
$$
       K_N=N^2\bar F_{g},\qquad
       X_N(x)=F_g(x)-N^{-2}K_N
$$
in this frame, using the same projected plaquette. At fixed $N$, [localization (2)](localization.md) says that $K_N$ tends in moments to $K_*$ independently of $X_N$, the tree-frame links and the matter-spin integral. $X_N$ tends to $G_P$. This follows because the average of $G_P$ is zero. All limits here use the normalized functional, including the flat empty weights. The statement includes non-invariant components in a chosen frame by the same formula with continuous link coefficients.

Let $M_N$ be the target functional on the remaining columns: the exact finite Gaussian $G_P$, independent of the common normalized integral over the flat tuples and the original free matter and spin columns at those tuples. No high-rank matrix-model constant occurs in $M_N$. Use the tree-frame entries of the link representations $L,\mathrm{Ad},W$ and their inverses, $X_N$, and all unscaled original spin and scalar components as the remaining columns. For every ordered monomial $B$ of degree at most $N^3$ in these entries and every coordinate monomial $K^\alpha$ of degree at most $N$ impose
$$
 \begin{aligned}
 \left|\langle K_N^\alpha B\rangle_g-
                 \langle K_N^\alpha\rangle_g M_N(B)\right|&<e^{-N^3},\\
             |\langle K_N^\alpha\rangle_g|&<
              2+\mathbb E(1+\|K_*\|^{2|\alpha|}).
 \end{aligned}                                                               \tag{3}
$$
Include the empty monomials. The second bound is explicit by [matrix (8)](matrix.md), with the zeroth power interpreted as one. Also require positive real part of the full empty integral. At each fixed $N$ these are finitely many strict inequalities, and every sufficiently small positive $g$ satisfies all of them by (2) of [localization](localization.md). One can for example take $g_N=2^{-m}$ with the least positive $m$ satisfying (1) and these conditions, or any successful dyadic choice. This specifies an existence trajectory with a very expensive finite test, not an efficient computation of a running coupling.

To see why it suffices, expand a fixed requested moment in those entries, first replacing each $F_g$ by $X_N+N^{-2}K_N$. Each transported path contributes finitely many matrix products of length at most $N^2$. The number of terms and the sum of their absolute prefactors, including the site sums, are at most $\exp(C_O N^2)$ times a fixed power of $N$. Indeed all representation dimensions are fixed, the number of paths per term is fixed, and the unscaled reference covariances and their unscaled stencils are bounded by the integrable symbols. Fixed powers of $a^{-1}$ just give powers of $N$. The degree restrictions in (3) eventually hold. In the tree frame a path is the product of the corresponding frame links with the tree factors telescoped. Thus the total replacement error tends to zero. One could use substantially fewer entries for any prescribed support list. The large array makes the selection independent of the individual smooth tests or paths.

In $M_N$ all contractible transports within the patch are trivial in its parallel frame. Indeed the seam-free tree trivializes the entire cut open box on any flat connection there. The centered curvature and spin contractions and the flat matter integral now obey [holonomy (2)–(5)](holonomy.md), including the uniform empty lower bound and self-pair subtractions. Every surviving power of $K_N$ in the comparison has a bounded coefficient moment by (3) and appears with a factor $L^{-2}$. This is used **after** doing the Wick subtractions for the other slots. A constant curvature has zero flat differences. Thus the same proof as [holonomy section 3](holonomy.md#3-wick-labels-and-the-resulting-uniform-comparison) applies with these bounded numbers in place of the actual moments of $K_*$. The error from finite volume in the comparison is $O_O(L^{-2})$. No uniformity in $N$ of the fixed-box saddle expansion was used.


## 3. Infinite-lattice reference and four-space limit

For the three types of unscaled reference covariance let $m=2,1,0$ for scalar, spin and curvature, respectively. Before a fixed total of $j$ differences the physical factors in position space are $a^{m-4}$ including $1/2$ for spin. The shifted color variables have disappeared. Change the infinite-lattice Fourier integral to physical momentum $p$ with $ap$ in the Brillouin torus. The scalar multiplier is
$$
       \frac{a^2}{4\sum_\mu\sin^2(ap_\mu/2)+a^2/L^2}.
$$
It tends to $|p|^{-2}$ away from zero and is bounded by $C|p|^{-2}$. The spin multiplier is $-a D(ap)^{-1} C^{-1}/2$, converging to the one in (2) and bounded by $C/|p|$, since $D(ap)=ia\gamma\cdot p/2+O(|ap|^2)$ at zero and has no other zero. The exact discrete curvature projection has norm at most one and tends to (2). Every difference costs at most $C|p|$ and has the corresponding derivative limit. Smooth compact smears sampled on the lattice have uniformly rapidly decreasing Fourier transforms in this zone by discrete summation by parts. For instance use a coordinate with largest $|p_\mu|$ and $|e^{iap_\mu}-1|\ge2a|p_\mu|/\pi$. Riemann convergence and dominated convergence apply. A joint test on several slots uses the same estimates in each slot. For the ordered Wick pairings the momentum variables of distinct pairs are independent, so the integrable majorants multiply.

At nonzero physical separation bounded below by $\delta$, derivatives of these kernels converge uniformly on compact sets of displacement. On an annulus of physical radius $R$ above a fixed scale the symbol with $j$ derivatives has momentum derivatives through any order $q$ bounded by $C_q R^{j-m-q}$. This follows from the respective orders at the origin and smoothness at the rest of the lattice torus. Use a smooth dyadic partition, with the outer part periodic at scale $1/a$. Integrating by parts $q$ times in a coordinate of separation at least $\delta/2$ gives a bound $C_q \delta^{-q} R^{4+j-m-q}$. At the extreme zone faces there are no boundary terms because the displacement is a lattice displacement. Choose $q>4+j-m$. This gives a summable upper tail uniformly in $a$. The bounded momentum region was already controlled. Moving a site by a bounded stencil changes its physical location by $O(a)$, which preserves this conclusion away from coincident centers. Wick expansion then proves the separated-label limit. This supplies the reference estimates used in [holonomy](holonomy.md) without any assumption on flat-background division.

## 4. What distinguishes this limit

The finite compact theory has an observable non-Gaussian constant mode. In physical units its size is $K_*/L^2$ in the comparison, which goes to zero on the fixed local tests here. A test of the full box retaining the normalization of [localization section 4](localization.md#4-a-finite-volume-observable) is outside that conclusion. At the other extreme, a product of two already composite labels at the *same* point requires a specified subtraction there. We give single Wick labels and separated products, plus all joint elementary smears. The path-independent singlet answer at infinite volume is special to this weak trajectory. In particular (1)–(3) do not retain the interaction-sensitive running required of the repository's interacting milestone, treat SQCD moduli at fixed nonzero coupling, or prove convergence at a prescribed beta-function scale.
