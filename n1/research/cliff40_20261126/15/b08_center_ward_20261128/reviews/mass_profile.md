# Unrestricted local mass profiles and complementary Pfaffians

OpenAI Codex, independent scientific review, 29 November 2026. Issue 149.

**A one-site defect.** Let $a=1/2592$, $D_a=D_0+aI$ and $V=(D_0-aI)D_a^{-1}$ as in [the mass-profile theorem](../physical_period/mass_profile.md). Write $H=4I-D_0$ for the sum of the four directional hops. Each is unitary, since its complementary spin projections commute with the spatial-colour shift and its adjoint. Thus $HH^\dagger\le16I$, which upon expansion gives $D_0D_0^\dagger\le8\operatorname{Re}D_0$. For a unit spin-colour vector $w$ supported at a single site, its eight neighbours are distinct. The two spin projections for each axis have squared norms summing to one, so $\|D_0^\dagger w\|^2=16+4=20$. The thermal seam signs are unitary and do not change either assertion.

Multiplying the Cayley defect on opposite sides by $D_a$ and $D_a^\dagger$ gives
$$
I-VV^\dagger=4aD_a^{-1}(\operatorname{Re}D_0)D_a^{-\dagger},\qquad
1-\|V^\dagger w\|^2\ge\frac a2\|D_a^{-\dagger}D_0^\dagger w\|^2
\ge\frac{10a}{(8+a)^2}.
$$
The commutation used here is that of $D_a^\dagger$ with $D_0^\dagger$. Diagonal multiplication by the site interpolation parameter stays on the left of $V$.

The admitted physical periods give a stronger local constant. For $N\ge4$, $(HH^\dagger-4I)w$ is supported at distance two, has squared norm at most $64-16=48$, and $Hw,H^\dagger w$ are supported on the first neighbours. Their squared norms are four each; their inner product vanishes because a returning two-hop path in $(H^\dagger)^2$ meets complementary projectors. The onsite part of $D_aD_0^\dagger w$ is $(20+4a)w$. Adding the three disjoint support energies gives
$$
\|D_aD_0^\dagger w\|^2
\le (20+4a)^2+64+4(4+a)^2+48
=576+192a+20a^2.
$$
For $u=D_0^\dagger w$, $|\langle D_a^{-\dagger}u,D_a u\rangle|=\|u\|^2=20$. Therefore the defect on the left in the preceding display for $V$ is at least $200a/(576+192a+20a^2)$. This strengthens all the row estimates below. I checked the norm identities independently on the pinned Wilson stencil using arbitrary complex one-site vectors at four sites on cold and hot period-four fields.

**Deleting source coordinates.** At real site mass $m_x\in[-a,a]$, write $t_x=(a-m_x)/(2a)$ and $q_x=1-t_x(1-\sqrt{1-10a/(8+a)^2})$. The triangle inequality for a one-site vector gives the row bound $q_x$ for $(D_0+M)D_a^{-1}$, with $M$ the diagonal site mass matrix. Conjugation by the original on-site unitary charge matrix preserves this bound. For $2k$ distinct coordinates $I$, pair them by a skew matrix with a single unit entry and its negative at each pair. Add $z$ times this matrix to $C(D_0+M)$. The coefficient of $z^k$ in its Pfaffian is, up to the orientation of the pairs, the complementary Pfaffian with $I$ deleted. After right division by $CD_a$, each changed row has norm at most $q_x+|z|/a$; the unchanged row bounds stay $q_x$. Hadamard, the Pfaffian square identity and the leading coefficient give
$$
\frac{|\operatorname{Pf}([C(D_0+M)]_{I^c,I^c})|}{|\operatorname{Pf}(CD_a)|}
\le a^{-k}\prod_{i\notin I}q_{x(i)}^{1/2}.
$$
Only $CD_a$ is inverted. Thus zeros of the target Pfaffian require no exceptional treatment. For sign flips on a set $S$ of sites, the bound is at most $a^{-k}q^{\max(0,6|S|-k)}$, where $q$ is the common $q_x$ of a flipped site.

Each colour vector of the original clover plane has Euclidean norm at most two, hence coordinate $\ell^1$ norm at most $2\sqrt3$. The spin gamma matrices, their plane products and the original charge matrix are signed phase permutations. A point source spin column and a full one-site sink spin row each have coordinate $\ell^1$ norm at most $12\sqrt3$. The source spatial average retains this bound; the sink sum costs $N^3$ and its centered time weights have total absolute value one. The sum of absolute ordered two-source coefficients is bounded by the product of the two row norms. For four traced spin columns, either projection of a full Ward row divided by the fieldwise positive reference Pfaffian has bound
$$
1728\,N^3 a^{-1}q^{\max(0,6|S|-1)} .
$$
The electric mixing sink has three planes and admits the prefactor 864. This estimate works for the original point source as well as its normalized spatial average.

**Vacuum coefficients and parity.** The oriented vacuum polynomial $P(M)=\operatorname{Pf}(C(D_0+M))/\operatorname{Pf}(C)$ has a monic highest monomial $\prod_x m_x^6$. Its square is real for real profiles by $\gamma_5$-Hermiticity. As a polynomial identity this forces its coefficientwise conjugate to equal $P$ or $-P$; the monic term fixes the positive sign. When every $\operatorname{Re}m_x>0$, strict accretivity rules out zeros. Continuation from a large common positive mass gives positivity for positive real profiles.

A nonzero mixed derivative retains the right-half-plane zero-free property. Indeed, the leading coefficient in one variable is obtained as the locally uniform limit of the polynomial at a positive argument $R$ divided by $R$ to that variable's degree. By Hurwitz this nonzero polynomial does not vanish on the remaining open half-planes. Hence the univariate degree stays fixed there; Gauss–Lucas keeps the derivative roots in the closed left half-plane. At positive real values of the other variables a positive real univariate slice factors into nonnegative-coefficient real linear terms and conjugate quadratics with nonnegative coefficients, times a positive leading coefficient. Its derivative is consequently positive there whenever the degree is nonzero. Iterate and take limits to the origin to obtain every coefficient of $P$ nonnegative.

At a fixed field, weighting each coefficient by $a$ to its total degree and dividing by $P(aI)$ defines a probability for counts $0,\ldots,6$ at every site. Flipping the masses on $S$ multiplies a monomial by the parity of its total count on $S$. Thus its parity moment equals $P(M)/P(aI)$ and has absolute value at most $q^{6|S|}$. For $K$ disjoint prescribed site sets of sizes at least $b$, elementary Fourier inversion on $K$ bits gives $|2^K\Pr(w)-1|\le(1+q^{6b})^K-1$ for every word $w$.

A positive mixture over the original gauge fields preserves the nonnegative coefficient weights, the parity identities and these pointwise bounds. In particular this applies to the positive reference sea conditioned on any prescribed full October output with a positive normalized likelihood. This last argument uses no zero-free property of the integrated polynomial. No positivity of the signed Ward coefficients follows. Prior work gives root-location proofs for a different two-variable kinetic/source polynomial and a stronger spectral estimate in the spatially homogeneous mass case. The local site-count and complementary-coordinate bounds here apply on arbitrary subsets. [Earlier kinetic coefficient proof](../../b08_kinetic_normalization/normalization/complete_kinetic_coefficient_normalization.md) · [Homogeneous comparison](../physical_sampling.md)
