# The two neutral vacuum differences from separated bilinears

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Work on the AP selection, under the
hypotheses of [Signed Gram](signed-gram.md) and the common field
and pure mass comparison of [Mass ratio](mass-ratio.md).
We give two measurements for the entire neutral dependence
through order $M^{-6}$, including the contributions which can
be of the same size as a first lowering. We use no data about
the value of that lowering.

## 1. Measurements and conclusion

Fix disjoint smooth unit-integral shapes $f,g$ at scale
$1/M$ as in Low words. For example take two small balls at
a fixed positive distance in scaled coordinates. Use normalized
interior-level fields of weight three in the following two
separated words:
\[
 \begin{split}
    P_{1,l}&=S_+(f) S_-(g),\\
    P_{2,l}&=\epsilon^{\alpha\beta}\epsilon^{ij}
                          R_{\alpha i}(f)R_{\beta j}(g).             \tag{1}
 \end{split}
\]
Here $S_+,S_-$ are the pure mass directions of opposite
chirality, and $R$ is the axial vector, with a dotted index
written as $i$ or $j$. Use bounded moving coordinates tending
to the specified free bilinears. Such units for $S_\pm$ follow
from [Square source](square-source.md) and its mirror, and for
$R$ from the single vector multiplicity and the comparison
of [Axial inversion §2](axial-inversion.md). A nonzero fixed
factor on a limiting tensor is immaterial. These are two
ordinary products, with no short-distance differentiation
of a saturated measure.

Write $\delta_a X=w_a(X)-w_a(1)\omega(X)$ for any sector
density with $|a|\le1$. For the two fixed local fields
$T_1,T_2$ of Signed Gram (2) there are invertible two by
two matrices $B_l$ at all late levels with
\[
 \begin{split}
    &\|B_l\|\le M^{-6+o(1)},\qquad \|B_l^{-1}\|\le M^{6+o(1)},\\
    &\begin{pmatrix}\delta_a P_{1,l}\\\delta_a P_{2,l}\end{pmatrix}
            =B_l\begin{pmatrix}w_a(T_1)\\w_a(T_2)\end{pmatrix}
                            +O_\epsilon(M^{-8+\epsilon}).           \tag{2}
 \end{split}
\]
Thus the error after inversion is $O_\epsilon(M^{-2+\epsilon})$.
For any neutral cluster $X_l$ as in that note there are row
vectors $b_l(X)$ of subpower size, independent of the weight
$a$, giving
\[
 \boxed{\quad \delta_a X_l=b_l(X)
      \begin{pmatrix}\delta_a P_{1,l}\\\delta_a P_{2,l}\end{pmatrix}
                            +O_\epsilon(M^{-8+\epsilon}).\quad}     \tag{3}
\]
In particular an error $O(M^{-6-\eta})$ in the two differences
with any $\eta>0$ still gives $o(M^{-6})$ after the substitution
in (3). The coefficients use the local expansions of the AP
theory. There is no assumption on the rank of the pair of
vacuum functions or on how many sectors occur.

## 2. Why these two columns

Use the quotient of centered neutral scalar fields through six
by total derivatives and contractions of all four supercharges,
as in [Scalar flux](scalar-flux.md). It is two dimensional and
all lower fields of these symmetries vanish in it. The four
top divergence columns and the four remaining top variation
columns there, the latter with the two small columns divided by
their own coefficients, converge to a basis of the directions
other than the mixed quartics. Indeed the divergence limits
span the two curvature gradient squares and the two
two-gluino curvature derivatives. Modulo these the variation
limits span $AAA,BBB,p^4,m^4$ in the notation of that note.
Thus the top quotient has uniformly bounded coordinates in
which its limiting projection reads the mixed quartics.

To see the two limiting directions of (1), use the
two-component letters $p^c_\alpha,m^c_i$ in an orthonormal
color basis and set
\[
       P^{cd}=\epsilon^{\alpha\beta}p^c_\alpha p^d_\beta,\qquad
       M^{cd}=\epsilon^{ij}m^c_i m^d_j .
\]
Both matrices are symmetric. Up to the chosen units the
four-letter parts at the assigned dimension are
\[
              \operatorname{tr}P\,\operatorname{tr}M,
                       \qquad -\sum_{c,d}P^{cd}M^{cd}.              \tag{4}
\]
In the second expression the sign moves $m^c$ through $p^d$.
The coefficient with the two $p$ letters of color one and the
two $m$ letters of color two detects the first alone. The
coefficient with one letter of each color in each chirality
and opposite spin indices within each chirality detects the
second. No moment of a coordinate difference is required.
Single contractions in the supplied free comparison can have
a Taylor contribution through six, but have at most two
remaining letters. Their scalar projections at six lie in the
divergence directions or vanish. The zero-letter part is
subtracted. The exterior characters in (1) and the fixed
finite quotient therefore give two independent limiting
columns.

For the normalization of this argument, choose the output
profile with integral one and vanishing positive moments
through a fixed order larger than ten. Apply
[Expansion Theorem 2](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
through six and project along the moving equations as in
[Low words §2](low-words.md). This gives the limits just
described in the thin coordinates, after scalar projection
on the **output**. Equivalently take the expansion used in
Signed Gram through seven. On fixed separating exteriors its
difference through six from the former expansion is
$O(M^{-7+\epsilon})$, allowing an arbitrarily small change
of slack or the fixed small slack of Low words. Indeed the
dimension-seven term itself obeys this bound, and replacing
the output profile by its center uses the moment conditions,
Taylor expansion of the fixed exterior readings and the
component estimates of Charge scales (2). The mean is removed
in both expansions. Conversion to thin coordinates on the
top six costs $M^{6+o(1)}$, so this difference is $o(1)$
there. In particular the reflected error in (2) may be
taken from Signed Gram without imposing a new reflected
version of the thin comparison.

The top field change from the moving quotient to the fixed
one is $M^{-6}$ times a map of subpower norm and inverse norm.
Indeed the ordinary top change has these bounds by Charge
scales (2). It carries the derivative and contracted-charge
subspaces to the corresponding physical ones, since the
normalized translations and charges are transported by scalar
factors and the compact actions are intertwined. Passing to
quotient norms preserves both estimates. Apply this change
to the independent columns above and take coordinates on
$T_1,T_2$. With the measurements as rows this gives the
matrix $B_l$ of (2). The error is precisely the remainder
of Signed Gram (2). Compose its coefficient row for $X_l$
with $B_l^{-1}$ to obtain (3).

## 3. Microscopic index and choice of preparation

On the ordinary AP measure (1) uses only index zero. In the
first product take the centered bare marks of opposite
integer charges with the scalar normalizations of the pure
mass comparison. The vector is the unique neutral weight-three
bilinear, proportional to $X^T C\gamma_\mu\gamma_5 X$ by
[Algebra Theorem 2](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
Its letters have opposite chiralities, and each vector has
integer charge zero already in centered letters. These
birth stencils have no derivative and there is no lower
vector available. The two profiles in each reading are
disjoint at every fixed $l$ for sufficiently fine spacing.
Thus the crossed deletion of [Signed charge (2)](signed-charge.md)
is absent. Apply its (1) to the entire word, with no
inverse of the gluino matrix. The same integer support
applies for any ordinary spin choice with the same pure
representatives and the gapped overlap projections. Any
scalar centering uses the index-zero denominator as well.

For a sector density specified abstractly in the continuum,
(2)–(3) make no identification of that weighting with a
microscopic index projector. For a changed spin preparation
of Spin sectors the integer support statement is about the
ordinary overlap reading after a valid change-of-start and
preparation comparison for the indicated pair. The heat
preparation at finite time is not assigned an index by this
argument. Nor does index zero of the controls imply index
zero of the shell whose ordinary calibration they correct.

[Checks](test_np_two_neutral.py) verify the two exterior
coordinates, the contracted vector sign and the calibration
identities under independent changes of the two quotient bases.

## 4. Transfer to ordinary spin choices

Here are sufficient construction inputs for that last comparison.
Take precisely [Moving pair §§1–3](moving-pair.md) at each
fixed selected side, with the ordinary lifted bounds of
[Functional §§2–3](../mass_gap_20261227/gap_periodic_functional_dec27.md)
for the two singleton types used in (1). Take the same side for
both geometries, changing just the spin signs, and assume the
fixed-side positive compensated AP vacuum limit. For the
unmarked comparison use [Paired density (5)](paired-density.md)
with those signs. For these inputs the real characters at
any subset of seams work exactly as in the all-periodic
calculation: they are removed by site signs on common lifts
and have unit modulus on every remaining path. The axial
singletons need the same absolute bounds on the full marked
array as in Functional, without a hypothesis of small
**individual** numerical terms.

In fact the following proof works for any fixed separated
word with the corresponding marked bounds. At fixed side
let $t$ be the retained start and $N$ the depth, $N>t$,
with the physical AP lifts and centering on both geometries.
Let $M_s=M_{0,s}$ and put $\lambda=M_{t-1}^{-1/20}$.
On the ordinary AP integration the difference of the two
starts on each singleton below $t$ has bound
$C\lambda M_s^{w-4+\epsilon+1/20}$ by
[Products (6)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
At and above $t-1$ the separate ordinary bounds are already
bounded by this envelope since $\lambda M_s^{1/20}\ge1$.
The difference on the changed geometry therefore has a
terminal bound $O(\lambda)$ by Functional (3)–(4) applied
to the difference below $t-1$, with the initial error at
$t-1$ estimated by the individual seam errors there.

For the scalar, first remove the AP emitted terms on each
start separately. The difference of the remaining emissions
on the two starts is bounded by
\[
                C\lambda\sum_s n_s^4 M_s^p e^{-c u_s},
\]
with some fixed $p$ and $u_s$ of Functional (2). This follows
from the same recurrence with the last scalar emission kept,
as in Functional §3. In particular at high levels the spare
$M_s^{1/20}$ pays for the difference of the two start
intervals. The series is finite. Finally passing to the AP
centerings subtracts the respective AP means after this
removal. Their difference is $O(\lambda)$ at the fixed side
by the AP terminal bound and its positive vacuum limit.
This argument takes care of the neutral axial mark even
if its individual rooted scalar does not vanish.

For several marks take the difference in Functional (5).
Each partition difference is the sum over a single changed
factor, with the other factors in the two appropriate
starts. Divide by $\lambda$ before the induction. At and
above $t-1$ the additional factor is bounded by $M_s^{1/20}$.
Below $t-1$ the singleton differences divided by $\lambda$
cost fixed powers, and every mixed difference has the
exponential separation gain by induction in the label
number and down the levels. The same estimate with the
root count sums the scalar differences. At fixed separation
no mixed counterterm at birth occurs. The partition expansion
at level zero now gives a total $O(\lambda)$ error on the
ordinary undivided readings. Constants may depend on the
side, profiles and interior level $l$.

On the retained word change the preparation using Paired
density (5) at fixed $t$, with error
$C_{t,L,\gamma}2^{-\gamma(N-t)}$ for $0<\gamma<1$, keeping
the compensators on the same AP lifts. Apply the unmarked
comparison also to the AP denominator. Take $N$ to infinity
first, then $t$, then the selected sides, at fixed $l$.
Consequently (2)–(3) apply to these ordinary changed-spin
readings in AP units under the indicated assumptions. No
division by a changed-spin empty integral and no rate in
$L$ were used. The same argument transfers the separated
shell rows of Signed Gram when the marked estimates include
their fixed lists.
