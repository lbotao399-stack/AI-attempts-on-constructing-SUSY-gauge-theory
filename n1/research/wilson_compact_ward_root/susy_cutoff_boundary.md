# The cutoff boundary term with a four-component supersymmetry ghost

Wilson–Majorana B08/E07. Li Botao with OpenAI Codex. Use the original odd derivation $Q_\xi$ acting on both the gauge links and the gluino, with the four-component commuting spinor $\xi$ of [the finite Ward identity, Eqs. (15)–(21)][ward]. The physical torus has side one, spacing $a=1/N$, periodic spatial gluinos and an antiperiodic temporal seam. A constant spinor on the fundamental interval is continued through the seam with its prescribed minus sign. All four values on that interval are free parameters. This prescription retains the temporal seam term in the original Ward identity.

Let $q_p$ be the fundamental half-trace of plaquette $p$, and $\Phi$ the product over all plaquettes of a cutoff $h(q_p)$. Take $h=0$ up to $1/512$ and $h=1$ from $1/256$. Between these values put $v=512q_p-1$ and $h=10v^3-15v^4+6v^5$. Thus $0\le h\le1$, $h$ is twice continuously differentiable, and $|h'|\le960$. Write $\langle\cdot\rangle_m$ for the expectation in units of the original signed thermal partition at bare mass $m$, and $\langle\cdot\rangle_{m,\Phi}=\langle\Phi\,\cdot\rangle_m/\langle\Phi\rangle_m$. This cutoff admits the [adjoint integral][adjoint] with the smaller threshold $1/512$ and the extra factors $h(|q_p|)$.

Fix $0<b<77/100$ and take the supremum over $|m|\le1/2592$, $m\ge-b/\beta$, with $\beta=4\log N$. For $O$ take one dimensionally normalized bare gluino–glue or canonical supercurrent smeared against a fixed smooth spinor test over the physical four-volume. Then
$$
 \limsup_{\substack{N\to\infty\\3\mid N}}
 \frac{\log\sup_m
 |\langle Q_\xi O\rangle_{m,\Phi}
       -\langle(Q_\xi S_{\rm total})O\rangle_{m,\Phi}|}{\log N}
 \le -2-\frac5{192}.                                                \tag{1}
$$
Here $S_{\rm total}$ is the full original action. Its variation includes the lattice breaking, cubic term and the seam. Equation (1) measures precisely the extra boundary contribution of $\Phi$. The source has its canonical cutoff power; no multiplicative or additive composite renormalization is inferred.

## The single-face bound needed at physical normalization

If $q_p\le1/256$, put $\theta=\arccos(1/256)$. In each of the four [incident cubes][floor] shrink the other five angles to nonnegative $x_0,\ldots,x_4$ of total $\theta$, where $x_0$ belongs to the face opposite $p$. The two trial axis families both contain that opposite face and each lateral face belongs to one family. Their mean cost from the five faces is at least
$$
 1-\cos x_0+\tfrac12\sum_{\substack{i=1,\ldots,4\\\mathrm{lateral\ faces}}}
                   (1-\cos x_i).
$$
For $0\le y\le1/3$, the maximum of $yx-(1-\cos x)$ on $0\le x\le\pi/2$ is $\int_0^y\arcsin u\,du\le17y^2/32$. Indeed the derivative of $\arcsin u$ is at most $3/\sqrt8<17/16$. Use $y=1/6$ for the opposite face and $y=1/3$ for the lateral faces. The mean additional cost in each cube is at least $\theta/6-17/128$. From $\pi>157/50$ and $\arcsin(1/256)\le17/4096$ one has $\theta>25/16$. Hence one of the two thirteen-face families has total deficit strictly greater than
$$
 1-1/256+4(25/96-17/128)=1157/768 .                              \tag{2}
$$
For each fixed $0<\lambda<1$, tilt the coupling of those thirteen plaquettes from $\beta$ to $\lambda\beta$. The [reduced-coupling cofactor bound][tilt] gives, for fixed $j$ and all sufficiently large $N$ on the mass window above,
$$
 \frac1{Z_m}\int_{q_p\le1/256}F_j(m)e^{-\beta E}\,dU
 \le 16(\beta/c_b)^j\lambda^{-39/2}
       e^{-(1-\lambda)\beta(1157/768)} .                          \tag{3}
$$
$Z_m$ is the signed physical partition, $E$ is the original sum of plaquette deficits, and $F_j$ is the positive norm of the complementary $2j$-row cofactor on orthonormal rows. The constant $c_b>0$ is from the cited clipped estimate. The two trial axes give the factor two in (3). Taking the limit first at fixed $\lambda$, then sending $\lambda$ to zero, gives a single-face logarithmic exponent at most $-1157/192$. Summing (3) for $j=0$ over $6N^4$ faces shows $\langle\Phi\rangle_m\to1$ uniformly, and in particular it is positive for large $N$.

## The physical spinor and the contact

On the fixed physical box $\|\xi\|_\infty\le C N^{1/2}$ in lattice units by the normalization in Eq. (15) of the [original variation][ward]. Differentiating a plaquette half-trace changes one of four unitary matrices. Each change contains the two endpoint gluinos and a coefficient of norm at most a constant times $g\|\xi\|_\infty$ (the adjoint transport is orthogonal). Thus $Q_\xi q_p$ is a single fermion row with Euclidean coefficient norm at most $C g N^{1/2}$, uniformly on all gauge fields.

The source clover is dimensionless, with physical curvature power $a^{-2}$, and the canonical site gluino has physical power $a^{-3/2}$. The physical four-volume measure contributes $a^4$. Consequently the smeared gluino–glue is $a^{1/2}$ times the sum of the lattice rows over the $N^4$ sites with bounded test coefficients. In the Euclidean coefficient norm the site slots are orthogonal, so the complete row norm is at most $C a^{1/2}N^2=C N^{3/2}$. The canonical supercurrent $S_\mu/g$ obeys the same estimate times $1/g$. No background inverse or bound on an inverse enters this calculation.

The derivative of the cutoff is the sum of $h'(q_p)(Q_\xi q_p)\prod_{r\ne p}h(q_r)$. At each face the two-row insertion with $O$ has absolute undivided cofactor at most $C(1+g)N^2 F_1$ on $q_p\le1/256$. Here $g^2=1/\log N$. The factor $N^2$ includes both the physical spinor parameter and the physical volume smearing. The six orientations and the $N^4$ sites give the exponent $6-1157/192=-5/192$ in original signed-vacuum units. Finally, the exact vanishing of the integral of $Q_\xi(e^{-S_{\rm total}}\Phi O)$ in Haar/Berezin measure gives
$$
 \langle Q_\xi O\rangle_{m,\Phi}
 -\langle(Q_\xi S_{\rm total})O\rangle_{m,\Phi}
 =-\frac{\langle(Q_\xi\Phi)O\rangle_m}{\langle\Phi\rangle_m}.
$$
This first estimate already gives a vanishing contact. To obtain (1), keep the separation between the endpoints of the varied link and each site in the smeared test.

The [physical cofactor locality bound, Eq. (2)][locality] bounds a pair of onsite rows by their two coefficient norms times
$$
 C\beta H_{c_b/\beta}\exp[-\theta_0\alpha\,d(x,y)],\qquad
 \theta_0=\log(5/4)/\log(5/2),\quad
 \alpha=\log(1+c_b/(128\beta)).
$$
Here $d$ is the fine periodic graph distance and $H_{c_b/\beta}$ the product of paired singular values clipped from below at $c_b/\beta$. The two per-site factors are bounded by $Cg N^{1/2}$ for the link variation and $CN^{-1/2}$ for the test ($CN^{-1/2}/g$ for the canonical current). Their powers of $N$ cancel. For a fixed endpoint the sum over the test site is at most $[(1+e^{-\theta_0\alpha})/(1-e^{-\theta_0\alpha})]^4$, by four geometric series. This costs only a fixed power of $\log N$. The tilted proof preceding [Eq. (2)][tilt] already bounds the reduced-coupling integral of $H_{c_b/\beta}$ in units of $Z_m$ by $8\lambda^{-39/2}$ on each thirteen-face family. Restoring the coupling on the event therefore gives the exponent in (3) also for this clipped weight. Only the $6N^4$ possible faces cost a power of $N$. The resulting exponent is $4-1157/192=-2-5/192$, proving (1), including coincident site contractions. The estimate holds for bounded physical spinor profiles with the stated seam and uniformly bounded smearing tests.

For a product of a fixed odd number of at least three such smeared spinors whose supports have pairwise positive physical separation, the same boundary insertion decays faster than every inverse power of $N$. In each pairing in the all-degree version of the [cofactor bound][locality], the extra gluino from $Q_\xi q_p$ pairs with one spectator. At least two other spectators pair with one another across a fixed physical separation. This costs $e^{-\theta_0\alpha d}$ with $d$ bounded below by a positive constant times $N$. All site sums, row normalizations and the finite pairing count grow at most polynomially for fixed degree, and the untilted clipped weight in signed-vacuum units is bounded. This conclusion requires the separated supports as stated. A nonzero continuum norm for an odd excitation is a separate requirement.

For two independently chosen physical spinors $\xi,\eta$ with this scaling, the anticommutator $Q_\xi Q_\eta+Q_\eta Q_\xi$ is an even derivation. On $\Phi$ the second derivatives of the cutoff and the products of two single-face derivatives cancel by the graded product rule. Only $h'(q_p)\{Q_\xi,Q_\eta\}q_p$ times the other cutoff factors survives. Varying a gluino in the first link variation produces a bounded bosonic clover coefficient of size at most $C N$. Varying any link or adjoint transport produces a bounded number of two-row terms with coefficient products at most $C g^2 N$. These are all terms by the two lines of Eq. (15). With any uniformly bounded bosonic gauge spectator multiplying this insertion, (3) for $j=0,1$ bounds the resulting absolute integrated reading in original signed-vacuum units with logarithmic exponent at most $5-1157/192=-197/192$. This bound concerns the cutoff differentiated twice in the graded commutator. Identification of that commutator with translations and gauge transformations on the fields, and the global-supersymmetry quantum master equation, remain open.

[ward]: ../stage30_20261124/wilson/ward/current_and_ward.md
[floor]: clover_trace_floor.md
[adjoint]: adjoint_trace_measure.md
[tilt]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/separated_center_ward_covariance.md

[locality]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_clipped_source_locality.md
