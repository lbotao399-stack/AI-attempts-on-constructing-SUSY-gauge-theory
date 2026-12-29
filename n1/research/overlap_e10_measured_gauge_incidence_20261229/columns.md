# Separating the measured coefficient before transposition

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E10.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/6929abb4da4672ed88fa1f91d3b05a13fc100805).

Use [Setting §§1–3](setting.md) at fixed resolutions.
In this note an index on a letter includes its site,
spin and color in the chosen basis.

## 1. What is the measured coefficient at a fixed assignment?

Use operator order throughout, with the ordered
centered letters $X$ of
[Words (1)–(3)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md).
In particular the $X_i$ anticommute. Convert the
**whole** ordered coefficient once to field order
as in [Equations §2](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md).
Keep the signs also on a term with two letters
removed. Give every position its own source and
keep the physical and measured order fixed.

Use the identities at fixed links in
[Near (1)–(2)](../overlap_adjoint_20261205/overlap_local_ward_incidence_dec28.md).
Write $\xi,\eta,\zeta$ for the odd sources of
elementary equations, elementary ordinary slots
and output. Take $F$ before $D$, $r=\sqrt a V^T\eta$
and $z=B_t^T\zeta$ with $a=a_N$. The letter
indices of the polarized microscopic physical word
have independent source $\theta$. A coefficient
in front of a letter, such as an entry of
$\dot D$ in a cubic, stays outside this
polarization. In particular it is not part of
the measured factor. Write $N_b$ for the original
common birth matrix and $C$ for the charge matrix.
In source order the generating polynomial is
$$
 \begin{aligned}
 &\exp\{\xi^T F C^{-1}r+\tfrac12\eta^T N_b\eta+
                              \tfrac12r^TC^{-1}r\}\\
 &\quad\cdot\exp\{\theta^TC^{-1}(F^T\xi+r)
                 +\xi^T F C^{-1}z+r^TC^{-1}z\}\,
                 \Phi(\Psi;\theta+r+z).                           \tag{1}
 \end{aligned}
$$
The corrected equation square has canceled
on the **combined** list. Equation (1) applies
by polarization to any fixed number of
microscopic rows and either order of all the
other positions, using their respective shuffles.
It includes all centerings and is a coefficient
identity at every rank.

Expand the first exponential first, then the
remaining expression. A label taken from the
second line counts in the unpaired set $A$,
also for a direct contraction. At fixed sites,
paths, column indices and contractions, put
in $B(U)$ the following factors.

* Take the single graph test and all the gauge
  arguments and scalar coefficients of the
  measured positions, also the clovers,
  frames, shrinking stencils and every
  transporter in these positions.
* Take all entries of $F,V,N_b$ used in this
  expansion, including on mixed entries and
  output hits. One may put the numerical
  parts outside $B$. The position masks
  and differentiated profiles are fixed on
  the link motions here.
* Strip the odd source monomials with their
  signs. The resulting $B$ is scalar in the
  chosen indices. Retain the exact original
  shuffles. Remainders of contractions, for
  example a coefficient of $z$ at a specified
  index, belong to the other factor.

All differentiated words below use the **same**
rule for forming $B$ on their lists. At fixed
assignment $B$ is bounded Borel, with a polynomial
bound in $M$ on unit input rows. Indeed group
entries are bounded, each stencil with no
derivative taken here has its stated bound, and
unit rows in the two square norms have at most
the reciprocal square root of a counting weight
in one coordinate, by
[Schedule §5](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
Individual weights are powers of the mesh and
sides up to constants. For the unvaried local
columns use their bounded normalization. Work
on one fixed positive-width graph first.
Any additional scalar coefficients of a
finite Borel expansion are included in $B$.
For the occurrence and square summations use
the original norms as in [Limit](limit.md).

The remaining factor is a coefficient of a
product of ordinary centered words with the
original weights. In particular each letter
from $r$ in $\Phi$ has its fixed unpaired
index, with the corresponding row entry already
in $B$. For a letter extracted by a direct
contraction with $\theta$, delete the letter
from the word in the corresponding position.
The factor $C^{-1}$ in that contraction is
diagonal in the **site**. An output contraction
uses the same actual $z$ at the selected index.
There is no link variation of a numerical
contraction tensor in this expansion.

## 2. Dependence on the draw law

At fixed assignments, the elementary dependence
just listed uses only the original links.
Integrate the conditional kernels of the
physical list with all shared substitutions
before transposing a derivative. By
[Distance §2](../overlap_adjoint_20261205/overlap_physical_current_deletions_dec26.md)
the resulting physical factor is an exterior
polynomial in original centered slots with
coefficients independent of the bonds near
any final separated microscopic gauge root.
Here and below take the retained start $t$
sufficiently fine for the gaps, since the
support budget per read at level $l$ is
$8b_l a_l$ there. When two buffers meet one
uses their union. The unused probability
kernels integrate to one including the
repair choices. This argument concerns the
retained physical factor and its actual
columns. Other microscopic rows at $N$ keep
their own kernel tails separately.

In more detail, use the reductions in Distance
on each retained monomial **before** extracting
an output contact. The output enters through
the finitely many actual columns used by that
monomial. Evaluation at an original index,
multiplication of column entries for several
hits, or omission of a slot leaves the same
support budget. The gap from the distinguished
root holds for the remaining letter indices
as well. The coupling of $z$ to an elementary
coefficient was expanded linearly in §1.
Any link dependence of that elementary
coefficient stays in $B$. In particular one
must not use the support argument on the product
including $B$. A path of any length through the
root is allowed into the test.

For each fixed word the sum of the absolute
counting costs at this step is bounded by
$C M^b$ for some $b$. Use the counting one-norm
of the auxiliary columns in Distance §2,
including each of the finitely many deletions.
Earlier operations at $t$ have fixed constants.
The finite degree truncation of each exponential
uses only boundedly many slots per term.
The assignment counts of sites and indices
are polynomial in $M$, since the word length
is fixed, the finite-volume lattice has
$(d/a)^4$ sites and the available widths have
at most logarithmic count. Do not sum absolutely
over all configurations of a stochastic history.
Its **joint** probability kernels were integrated
as above, with the uniform column bounds.
The argument applies to the measured grid
paths of Setting. In particular a transport
is one bounded matrix, not an expansion into
a number of color assignments exponential
in its length.

## 3. Direct hits on a separated gauge component

We record exactly when the distinguished
microscopic factor after this procedure is
still an entire $\mathcal R_2$ of Equations (4).
Fix one summand with a gauge root, fixed
transported difference stencil and color
summation. Its $\mathsf P$ uses a bounded
stencil at the root, as do all slots of its
ordinary derivatives. Thus a direct elementary
hit on a letter of $\mathsf P$ or its derivatives
is zero for large $N$. Any letter of the rest
of this gauge component at a distance
$\ge\delta/(2a)$ from that root either belongs
to $X^TC\dot D X$ or to $\dot D X$. Consequently
a direct hit there carries an entry of $\dot D$
with a distant end. The identity of the
measured and letter sites used here is the
one in $\theta^TC^{-1}(F^T\xi+r)$ in (1).
The force term itself has no further letter.

This yields a decomposition, for **each**
selected gauge slot, into a no-direct-hit part
using the entire ordered gauge row, and terms
with a long link derivative kernel. The latter
are estimated in [Separation](separation.md),
also in the presence of the other transposed
incidences. For the no-direct-hit part the
elementary labels use the same expansion on
the complement independently of the choice
of summand in the row. Thus one may apply its
gauge identity **before** summing the
complementary assignments. In the replacement
slot $\mathsf P$ alone no direct hit survives.
This is the reason to keep the unpaired-site
mask even for a direct contraction with an
equation of a new weight.
