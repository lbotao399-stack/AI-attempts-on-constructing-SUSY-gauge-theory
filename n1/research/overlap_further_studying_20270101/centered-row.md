# The centered equation row against a current in a signed sector

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the same tree and hypothesis set as [the contact limit](contact-limit.md).
Independent review pending.

The link derivative on a centered current has an extra term containing
the derivative of the overlap matrix. It has enough slots to saturate
the kernel. Here we estimate it and identify the sum of the original
equation terms in a microscopic coincidence experiment.

## 1. Choice of rows and scale

Use $a,b=e_1,e_2$ in that order as spinors, and write $\varepsilon_a$
for the lattice spacing in this note. Let $m=2j\ge2$, $f=f_1$ and
$f_2,\ldots,f_m$ be the disjoint squared profiles of
[the higher contact result](higher-contacts.md). Put
$P=\prod_{i=2}^m M(f_i)$ in centered field order. Use the four-axis
AP massless measure, $k=-j$ and the full denominator throughout.
With the actual $S,T$ of
[Supercurrent §3](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
write
\[
 J_{a,y}^{u,v}=-\sum_{x,\mu}(\partial_\mu^c(a\delta_y))_x^TC
                       (u S_\mu(x)+v T_\mu(x)),\qquad
 T_\mu=\sum_\nu F_{\mu\nu}\cdot\gamma_\nu X .
\]
Define the row
\[
 R^q_{b,y}=h t\, b^TC(\mathcal E_1-q\mathcal E_2)(y)
\]
with the charge $-1$ components of (9),(9a) there. $ht$ cancels **exactly**
their field convention $1/(ht)$, so this is a formula in original fine
units. The gauge force always differentiates the weighted polynomial.
The numbers $u,v,q$ may depend on the cutoff but are held fixed in
the variations. Let
\[
 \mathcal A_N=-\frac{z_N^{m}}{6g^2}
 \sum_y f_y\,\omega_{-j}\left(
       [R^q_{b,y}J^{u,v}_{a,y}-R^q_{a,y}J^{u,v}_{b,y}]P\right).       \tag{1}
\]
Here $g$ is the bare coupling. The brackets only group the terms.

**Theorem.** Uniformly for bounded coefficients,
\[
 \mathcal A_N=q(u-v)\,F_{\varepsilon_a}(\mathbf f)
                      + O_{d,\mathbf f,j}(t_N+\varepsilon_a^2).        \tag{2}
\]
In particular with the common-schedule modified row and
$(u,v)=(\hat u_1,\hat u_2)/k_1$,
[Breaking (8)–(9)](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md)
give $q=q_N\to1$ and $(u,v)\to(1,0)$. These are bare numbers on the
same fine links. Use the original schedule to estimate the fine integral
and its mass calibrations, with the common choice of cutoff and coupling
of [Common (1)](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md).
Thus the difference between (1) and the mass moment tends to zero.
The prescription tests a Kronecker incidence. The smooth flux
normalizations and the completed product subtraction of
[Pair contact, Theorem 4](../overlap_adjoint_20261205/overlap_schedule_pair_contact_dec27.md)
are different measurements.

## 2. Which terms survive the index test?

Apply [Composite contacts (1),(4)](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md)
in the signed sector. The proof is unchanged since the indicator is
locally constant near the gauge support. The spectator $W=J_{a,y}^{u,v}P$
has exactly $4j-1$ negative letters of total charge $1\bmod4$. Thus
the charge projection on the full row in those identities is valid.
Converting to field order multiplies a word of length $d'$ by
$\mathrm i^{d'}$ in the occupied representation. We retain relative
signs between terms with the same length.

The fermionic equation is a sum of deletions leaving $4j-2$ letters.
Its expectation vanishes even with gauge-dependent link coefficients.
In the gauge equation the last two terms on the right of (4) there
also leave just $4j-2$ letters. But the first two terms leave $4j$.
With $\dot D=\mathcal X_\nu^c D$, where $\mathcal X$ adds the
two specified link derivatives at $y$, they give the exact formula
\[
 \omega_{-j}(R_{b,y}^q W)
 =\frac{qg^2}{2}\sum_{\nu,i=(y,\alpha,c)}
 (b^TC\gamma_\nu)_\alpha\,
 \omega_{-j}\!\left[X_i\,\mathcal X_\nu^c W
             -X_i(\dot D X)_l\,\partial_l W\right].                  \tag{3}
\]
Repeated $l$ is summed. The positive sign comes from the minus in
$-q\mathcal E_2$ and the minus in the gauge integration by parts.
The two terms have the same length as the force word. In particular
one cannot obtain (3) by treating the cubic variation in the centered
equation as an ordinary product of uncentered variables.

The mass marks are gauge independent. Since $C\gamma_\nu$ is symmetric,
the first term in (3) is precisely the link action $qV_{b,y}$ on the
current of [the finite calculation](index-contact.md). For $x$ displaced
by $\pm\mu$ from $y$ only a clover plane containing $\mu$ can meet the
variation at $y$. In each such plane the spin row of $S_\mu$ has
$\gamma^{\mu\sigma}\gamma_\mu=-\gamma_\sigma$, whereas that of $T_\mu$
has $+\gamma_\sigma$. Thus the $T$ contribution is **exactly the
negative** of the $S$ contribution, also on curved links. This is a
statement about the first term only. Substitution in (1) gives
$q(u-v)T_{\varepsilon_a}^{\{1\}}(\mathbf f)$.

## 3. A bound on the remaining overlap deletion

The derivative obeys, in lattice distances,
\[
             |\dot D_{lz}|\le C e^{-c(\mathrm{dist}(l,y)+
                                                \mathrm{dist}(z,y))}.
\]
For instance differentiate the convergent polynomial series for the
inverse square root with the same gap as in
[the buffered estimate §1](local-contact.md). Each term with one
derivative has one fixed-range incidence at $y$, so it is zero below
the summed distance up to fixed range factors. The polynomial factor
from differentiating the powers is absorbed by a smaller exponent.

If $\partial_l$ hits a mass, $l$ is at fixed physical distance from
$y$. The exponential wins against all site counts and calibrations.
For an explicit absolute estimate at fixed links, project the $4j$
remaining letters to the negative kernel. Their alternating coefficient
in an orthonormal kernel frame is bounded by a constant times the reduced
Pfaffian by the determinant bound on unit rows. That Pfaffian integrated
in this sector in units of $Z_0$, times $z_N^m$, equals
$F_{\varepsilon_a}(1,\ldots,1)/m!$. Indeed all uniform marks compress
to identity. Use the polynomial bound of
[Higher contacts §1](higher-contacts.md). Extra kernels give zero.
The same estimate disposes of all endpoints $z$ a fixed physical
distance from $y$.

It remains to delete the current letter at a neighbor $x$ and replace
it by a negative slot at $z$. Only negative chirality contributes at
minimal nullity. A factor of the clover **remains** at $x$.
Fix the gauge configuration and the other marks. The mixed determinant
with those marks defines a positive real linear functional $\ell$
on Hermitian quaternionic matrices on the negative kernel. Include
the positive reduced Pfaffian and the common weight. Let $E_y$ denote
the compressed site projection. The absolute coefficient of the two
specific rows at $y,z$ is at most
\[
                          C\sqrt{\ell(E_y)\ell(E_z)} .               \tag{4}
\]
To see this, diagonalize the positive trace representative of $\ell$
in a quaternionic orthonormal basis. The alternating form of the two
rows is a complex skew matrix. Multiplication by $C_-^{-1}$ in the
symplectic frame gives a complex self-dual matrix, hence a sum of a
Hermitian quaternionic matrix and $\mathrm i$ times another such
matrix, by taking its Hermitian and anti-Hermitian parts. The complex
extension of $\ell$ therefore evaluates it by the same trace. On
each quaternionic line, the alternating two-row value is a two by two
determinant bounded by the product of the two row norms there. Each
squared row norm is bounded by the trace of the site projection on
that line. Sum with the positive trace weights and use Cauchy–Schwarz.
This proves (4), with an absolute constant accounting for complex
versus quaternionic trace.

Take a fixed buffer $h$ equal to one near the first support, disjoint
from all others. Sum (4) against $f_y e^{-c\mathrm{dist}(z,y)}|F(x)|$
and over the links by Cauchy–Schwarz. In the first squared factor
the clover norm squared is bounded by a fixed sum of fundamental
plaquette squares at bounded offsets from $y$. Sum the exponential
over $z$. The bound for one multiplier in
[Higher contacts §1](higher-contacts.md) makes this factor
$O(t_N^2)$ before the square root. In the second squared factor
keep $z$ in the buffer and sum the exponential over $y$. The
ordinary separated bound makes it $O(1)$. The clover and endpoint
sums involve only a fixed number of spin and color choices.
Thus the second term of (3) contributes $O(t_N)$ in (1). Together
with the first term and the contact limit this proves (2).

For $j=1$ this computes the sum of a differentiated gauge density,
the overlap cubic, the two one-slot corrections and the fermionic
equation, paired with the current and the remaining mass mark.
Neither separate convergence of the action and measure terms nor
a value for the remaining mass moment is implied. The antisymmetric
ordered incidence does not determine a square of a physical supercharge.
