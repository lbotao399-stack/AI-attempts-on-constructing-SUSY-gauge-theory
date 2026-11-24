# A physical site mass in the complete mixed fermion generating functional

Use the two native fundamental-admissible regulators with periodic spinors, trivial center background, zero component angles and the existing positive-mass orientation. Use fine-cell units, periods at least four, and the original radially transported site row $B_i$ of a fixed site $i$. Its real weight $\rho_i$ satisfies $B_iB_i^\dagger=\|\rho_i\|_2^2\mathbf1$ because its support fits within each period. The physical mass $m$ in the following formulas is the original scalar mass in cell units. The bare perturbation is exactly $m\mathbf1$ on the fine continuum spinors.

In the physical contact-removed generating polynomial invert the Berezin Fourier transform in the twelve spin and adjoint color sources of site $i$ only. Keep the other physical gluino sources as independent Grassmann variables, including any other fixed continuum tests. Denote the resulting polynomial by $R_i(\chi_i,\eta)$. Here $\chi_i$ consists only of the restored site fields; $\eta$ denotes all remaining sources. Fourier transformation back in $\chi_i$ recovers every coefficient of the original hierarchy. This operation can be performed on the original compact gauge integral or on an exact coarse-link fiber carrying the original physical rows as external sources. [Original physical source polynomial](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/gluino_source_mass_endpoint.md#1-a-bordered-site-integral-for-arbitrary-continuum-tests) · [Block transport with original sources](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/physical_gluino_block.md#5-iterating-the-sector-ward-identity-at-arbitrary-physical-resolutions)

## Positive body and the local quadratic term

At a fine link configuration and $m\ne0$, put $G_i=B_i(\not D+m)^{-1}B_i^\dagger$, with $\not D$ the massless anti-Hermitian reconstructed Dirac operator. Write $\operatorname{Re} G_i=(G_i+G_i^\dagger)/2$. Then
$$
\frac{\operatorname{Re} G_i}{m}
 = B_i(\not D^\dagger\not D+m^2)^{-1}B_i^\dagger>0 .
$$
Indeed $B_i^\dagger$ is injective and the positive resolvent is injective. Hence $G_i$ is invertible for either sign of $m$. The site inverse transform at zero spectator sources has Gaussian precision $CG_i^{-1}$, where $C$ is charge conjugation. Relative to a fixed orientation factor its constant term is the original vacuum weight times $\operatorname{Pf}(G_iC^{-1})/\operatorname{Pf}(C^{-1})$. This ratio is positive. Its square is $\det G_i$, which is real positive by adjoint quaternionic conjugation and invertibility. The segment from $m^{-1}\mathbf1$ to $G_i$ stays strictly accretive for $m>0$ and strictly dissipative in its real part for $m<0$. The segment preserves the transpose and quaternionic relations. The Pfaffian ratio starts at $m^{-6}>0$. The oriented vacuum weight also stays positive through the signed-mass continuation since the integral adjoint index is $4q$ and each chiral zero space is quaternionic. [Majorana orientation and mass parity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/center_axial_response.md)

Let $K_i$ be the matrix multiplying $\chi_i^T C/2$ and $\chi_i$ in the quadratic term of the full normalized action $-\log[R_i(\chi_i,\eta)/R_i(0,0)]$ at zero spectator sources. Expansion to degree two gives the exact formula
$$
 K_i=\frac{\int G_i^{-1}\,[\operatorname{Pf}(G_iC^{-1})/\operatorname{Pf}(C^{-1})]\,
 e^{-S_g/g^2}\mathcal W(\not D+m)\,dH}
 {\int [\operatorname{Pf}(G_iC^{-1})/\operatorname{Pf}(C^{-1})]\,
 e^{-S_g/g^2}\mathcal W(\not D+m)\,dH}.
$$
Here $S_g$ is the chosen unit-coupling gauge action and $dH$ the corresponding admissible Haar integral, optionally restricted to a fixed coarse fiber. This quadratic coefficient includes the effects of the integration of all other fermions. Its scalar component is $\operatorname{ReTr}K_i/12$. For real $0<|m|\le1$, the exact form bound is
$$
 G_i^\dagger G_i\le \|\rho_i\|_2^2\,\frac{\operatorname{Re}G_i}{m}
 \quad\Longrightarrow\quad
 \frac{\operatorname{Re}G_i^{-1}}{m}\ge\|\rho_i\|_2^{-2}\mathbf1
 \quad\Longrightarrow\quad
 \frac{\operatorname{ReTr}K_i}{12m}\ge\|\rho_i\|_2^{-2}.
$$
The first step inserts $B_i^\dagger B_i\le\|\rho_i\|_2^2$ between the two fine resolvents. The second is congruence by $G_i^{-1}$, using $G_i^{-\dagger}(\operatorname{Re}G_i)G_i^{-1}=\operatorname{Re}G_i^{-1}$. The last step uses the positive weights above. The lower bound is independent of coupling and volume.

At $m=0$ use the bordered Pfaffians rather than the displayed quotients on individual configurations. The body, a physical twelve-field source coefficient, and the other finitely many site/ordered-source coefficients are bounded, continuous in the links near the vacuum and analytic in $m$ at fixed cutoff after Haar integration. The body remains nonnegative with the mass orientation already fixed. At flat identity links the twelve constant Dirac zero modes are all saturated by these twelve fields. More explicitly, for fine volume $V$ in cell units one has $mG_i\to V^{-1}\mathbf1$ since the normalized constant modes take value $1/\sqrt V$ and $\int\rho_i=1$. The unshifted fine Majorana weight divided by $m^6$ tends to a strictly positive primed weight. Their product with the site Pfaffian therefore retains exactly $V^{-6}$ times that primed weight. By continuity the integrated body is strictly positive in the full compact integral and on the identity coarse-link fiber. This is valid at every $g>0$. [Massive analytic continuation and saturated source coefficients](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/gluino_source_mass_endpoint.md#2-one-complex-mass-disk-independent-of-the-spacing)

The massless discrete axial rotation acts on the exact physical source polynomial by its linear source action. The one-site split is chirality invariant and the one-site rotation has determinant one; the inverse Fourier transform thus intertwines that action with the contragredient linear rotation on the restored fields. Its logarithm inherits the symmetry on the entire mixed algebra, including all higher fermion coefficients. Since $\chi_i^TC\chi_i$ is odd under this rotation, $\operatorname{ReTr}K_i=0$ at $m=0$. The form bound proves uniqueness of this zero and a nonzero derivative there. This result uses no inversion of the full massless two-point function. [Exact axial rule, including zero modes](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/supercurrent_channels.md#1-the-axial-symmetry-on-the-actual-gluino-integrals)

## Volume dependence and local action matching

Fix a cubic fine torus of side at least six divisible by three, and coarse links equal to identity. As $g\downarrow0$ the gauge-only conditional probability concentrates on the flat gauge orbit. In the root-preserving tree coordinates the minimum is the origin, the gauge action is coercive, and a ball around zero gives the conditional normalization lower bound. This holds also for the four-corner action, which dominates one quarter of the original action. Apply concentration to the trace coefficient, the body and their first mass derivatives at zero; their unnormalized fixed-link expressions are bordered coefficients and have uniform finite bounds on this fixed box. The displayed strictly positive flat body permits division. Gauge covariance leaves the traced combinations invariant. Since $G_i^{-1}/m\to V\mathbf1$ at the flat orbit, this gives
$$
 \lim_{g\downarrow0}\left.\frac{d}{dm}\frac{\operatorname{ReTr}K_i}{12}\right|_{m=0}=V .
$$
Thus this scalar coordinate cannot have a common upper slope over all fine volumes and all weak couplings. The limit fixes the box before sending $g$ to zero. Its behavior on the physical running trajectory remains undetermined. [Conditional coercivity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/vacuum_gauge_integral.md) · [Four-corner gauge action, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/plaquette_rotations.md#2-an-exactly-invariant-four-corner-action)

The mixed functional keeps every external source, but its independent field coordinates consist of a single site. Even on an invertible Gaussian with bare matrix $D+m$, $(B_i(D+m)^{-1}B_i^\dagger)^{-1}$ is a Schur complement. Equality with the diagonal block of the all-site quadratic action requires a further identity or estimate for the eliminated fields. In particular this calculation fixes the zero of a gauge-invariant local mass condition on the complete source hierarchy and the exact quadratic coefficient of that one-site action; matching this coordinate to the mass in the common quasilocal all-site effective action along the physical trajectory remains open.

## Two distinct sites already obstruct a uniform extension

On the same fine torus, invert the physical source transform at two distinct sites $i,j$; keep all other sources. Let $J$ select their 24 site coordinates from the full original one-cell site spinor. Use the real orthogonal sum and difference of the two site rows. At flat identity links the twelve fine constant zero modes have image in the sum rows, with full rank twelve, and have zero image in the difference rows. The covariance on the difference rows from the orthogonal complement of the constants vanishes exactly. Indeed, in the continuum Fourier sum each nonzero periodic momentum $k$ is weighted by
$$
 \tfrac12 |\widehat\rho(k)|^2 |e^{ik\cdot i}-e^{ik\cdot j}|^2 .
$$
This is even in $k$ whereas $(i\gamma\cdot k)^{-1}$ is odd. Smoothness of the actual site weight gives absolute convergence. This cancellation works also at odd periods.

To count the vanishing order, use the original one-cell raw matrix $D$ and lift $L=\not D+2B^\dagger B$. Apart from a fixed orientation, the 24-source top coefficient is $\mathcal W(L)/\operatorname{Pf}(2C)$ times the Pfaffian of
$$
 \begin{pmatrix}
    -CD & -J^T\\ J & JC^{-1}J^T/2
 \end{pmatrix}.
$$
This follows by collecting the original site Gaussian, the source coupling $\eta^TJ\chi$, and $\eta^T JC^{-1}J^T\eta/4$ in one skew form. At flat links eliminate the nonconstant site modes, where $D$ is invertible. In the order constant modes, sum-source modes, difference-source modes, the remaining skew matrix has the form
$$
 \begin{pmatrix}
 0&-A^T&0\\ A& X&Y\\ 0&-Y^T&0
 \end{pmatrix}.
$$
Here $A$ is the restriction of the sum rows to constant spinors and is invertible. The last diagonal block is the difference covariance just computed with its charge factor. The first two block rows and columns form an invertible block whose inverse has zero sum–sum block, so its Schur complement on the differences is zero. Thus the bordered matrix has corank exactly twelve. It follows that its Pfaffian vanishes at least to sixth order in small fine-link logarithms; in its exterior-power expansion at least six two-forms must come from perturbing the flat matrix. The gapped one-cell formula for $D$ bounds that perturbation by $C\|u\|_2$ on the fixed tree chart. [Smooth one-cell factorization](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7c62ba71c9e4894236129c370281db5d34cac63b/n1/fermion_refinement.md#3-exact-factorization-with-the-coarse-gluino)

Normalize all coefficients by the same lifted Haar integral on the identity coarse-link fiber. Its expectation of $\|u\|_2^6$ near zero is bounded by $C g^6$ by the Gaussian integral in the coercivity estimate, and the exterior has exponentially small probability at fixed volume. Therefore the two-site body has absolute value at most $C g^6$. The coefficient of all twelve fields at $j$ and no fields at $i$ equals, up to a fixed sign, the physical top source coefficient at $i$ alone. It tends to a nonzero flat value by the one-site saturation computation. If the two-site body is nonzero, let $M$ be the maximum absolute coefficient in the positive degrees through twelve of its normalized Grassmann logarithm. Exponentiation bounds the degree-twelve coefficient by $C'(1+M)^6$. The estimates give $M\ge c/g-1$ for sufficiently small $g>0$. Zero body precludes a normalized logarithm. This finite interacting obstruction uses two local sites at any fixed separation allowed by the torus. It prevents a uniformly bounded two-site extension of the one-site mass chart on this fiber.
