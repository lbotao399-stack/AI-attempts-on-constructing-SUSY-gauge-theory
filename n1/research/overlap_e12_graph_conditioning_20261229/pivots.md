# Paying for high graph frequencies without differentiating a jump twice

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

## 1. The estimate on a private subinterval

Use [Space](space.md) and [Kernels](kernels.md).
Fix a long coordinate and a derivative order $k$.
First assume the singular factor of Space §2 is
absent or truncated at a bound $T\ge1$. We prove
that for every ordered string $X_1,\ldots,X_k$
of invariant unit directions on that coordinate
and a test $Y$ of sup norm at most one,
$$
       \left\|\int X_k\cdots X_1 Y\,d\mu_N\right\|
                  \le C_k T \exp(C_k y^{9/8}).                    \tag{1}
$$
The test can include all the other graph variables,
a bounded dual evaluation on the output and the whole
retained history. Initially take smooth dependence on
the chosen coordinate with bounded derivatives. The
bound may be used on each matrix entry times any
bounded Borel test of the remaining variables. It
controls the variation of the resulting coefficient
measure in those variables. All constants are for the
fixed data, with no dependence on the frequency of $Y$.
For the next step one only needs invariant derivatives
taken on the same side.

Choose $k$ distinct bonds in traversal order on the
private subinterval in [Passage §1](passage.md), with
gaps and exclusions as there, using no segments or
reserves in (1). Shorten to an interval on which
all traversals of the other adjoint paths are whole.
The first-step windows and affected choices for the
selected bonds are disjoint. None of $I$, the fixed
coefficient windows, the earlier explicit faces or the
other graph coordinates uses a selected bond. Separate
the oriented product into fixed stretches and these
$k$ letters. For a reversed use take the inverse
letter. Its left infinitesimal action is the negative
of a right action on the original bond. Both are
allowed in [Pivot §§2–3](../overlap_e12_weak_graph_derivative_20261229/pivot.md).

Use multiplication on the left of the observed
product. For a derivative with direction $X_j$
choose a left action on the $j$th oriented letter in
the direction transported by the inverse of its
prefix. The prefix does not contain that bond or
any later selected one. Resolve this action into a
sum of three fixed basis directions, with matrix
coefficients of modulus at most one. For the
composition, assign $X_1$ to the first letter,
$X_2$ to the second, and so forth. The later
derivatives miss all preceding prefix coefficients.
This gives an exact sum of at most $3^k$ terms,
each a product of prefix entries times one derivative
on each selected bond applied to the pullback test.
For a right action use suffixes and reverse order.
Alternatively use the sum of squares on the left
in §3, for which this one construction suffices.
Mixed choices of sides can be converted on the
group to left actions by the adjoint matrix and
the product rule, using orders at most $k$ and
smooth bounded coefficients. For this last argument
one can move a smooth multiplier inside an ordered
test derivative by the product rule and induction
on its order.

After transposition the prefix factors **are**
differentiated wherever appropriate. They and their
mixed derivatives on distinct selected letters are
bounded in terms of $k$, since each letter occurs
once in the chosen product. This proof uses neither
an estimate for two derivatives of a single
likelihood nor smoothness across a change of branch.

## 2. Simultaneous restoration of the local choices

Follow Pivot §2. For each selected letter freeze the
remaining fine variables, first output, tree choices,
repair of the output and later data. Keep the affected
choice variables $\alpha_j$ out of the frozen list.
Use the full collections from that proof including
all incident noise factors. Their disjoint windows
give product reference probabilities and the
likelihood product
$$
                   \prod_{j=1}^k L_{j,\alpha_j}(\theta_j).
$$
A link and its inverse use the **same** choice. No
factor in the unexposed likelihood depends on a
selected angle or any of these local tags. Each
$L_{j,\alpha_j}$ depends on no other selected
angle or selected tag. This follows by expanding
each window to all its potential choices before
selection. At fixed output and fixed trees the ket
is independent of these local tags by Pivot §2.
Allowed bounded multipliers on the remaining data
may depend on the selected tags. Separate or bound
them in norm before restoring the probabilities.
The smooth factors to be estimated in absolute
value below have majorants independent of those
tags.

In each summand of §1 insert $k$ independent uniform
circle angles by Haar invariance, with the fixed basis
directions of that summand. The mixed derivatives on
these different bonds are the mixed ordinary first
derivatives in the angles. Use probability Lebesgue
measure on each circle. The coefficient of the
differentiated test, apart from the likelihoods
and unchanged weights, is a smooth function $F$
of these angles. It contains the affected bare faces,
the ket, the prefix factors, any smooth kernel entries
and the additional adjoint passages. Other bounded
multipliers are fixed on these motions. For derivatives
on the additional paths only their bounded multiplicity
on the interval matters. Thus we can use
[Kernels (2)](kernels.md) and its multiplier bounds.

For fixed tags transpose the mixed derivatives on
the torus. The distributional derivative of
$F\prod_j L_{j,\alpha_j}$ with one derivative per
variable is a finite sum indexed by $S\subseteq[k]$.
In its $S$ term one integrates $\partial_S F$,
$L_j$ with Lebesgue measure on $S$, and the
signed periodic derivative $dL_j$ off $S$,
with the normalizing constants for the angles.
In particular it includes any jump at the seam.
The formula follows successively on smooth tests
by one-dimensional integration by parts and
Fubini, since the likelihoods have separate
variables. There is no product of distributions
in the same angular variable.

For $j\notin S$ use the variation bound of Pivot (1)
and take the supremum of $\|\partial_S F\|$ in
that angle. For $j\in S$ use the value bound there.
For each angle the supremum of a smooth normed
function is at most its mean norm plus $2\pi$
times its mean derivative norm. Iterating on the
coordinates outside $S$, or applying this inequality
to the smooth function for every choice of the other
angles and using $\sup\int\le\int\sup$, gives
$$
 \sup_{\theta_{S^c}}\|\partial_S F\|
   \le \sum_{D\subseteq S^c}(2\pi)^{|D|}
              \int\|\partial_{S\cup D}F\|\,d\theta_{S^c}.          \tag{2}
$$
The derivatives on the right still use every selected
bond **at most once**. For each angle an integral
of a positive majorant independent of the tags
can now be compared to its integral with the
original likelihood and tag probabilities. Indeed
at that same angle the averaged likelihood is
at least $\exp(-C_j y)$ by Pivot (1), where here
$j=J_N$ inside the constant. Multiplying these
lower bounds is allowed by the disjoint windows.
There is no positive lower bound needed for any
individual branch.

Combining the value and variation bounds and this
restoration costs at most $C_k\exp(C_k C_j y)$,
including the number of terms in (2). Undo the
angle insertion by Haar invariance on the restored
law. For the smooth product rule, use the uniform
bounds on prefix, path and kernel entries, then
Kernels §§2–3 and the original estimates of
[Microscopic passage (2)](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md).
All numerical terms together cost at most a fixed
power of $1/a$ times $T$. For the collar residual
use Kernels §3 even with this restoration cost.
Since $C_j\le y^{1/8}$ eventually by the specified
delay of Pivot, the result is (1). This use of
$C_j$ does not replace it by a fixed constant or
treat $\exp(C_j y)$ as a fixed power of $1/a$.

## 3. A large-dimension bound

Use the fundamental Pauli normalization on SU(2).
Let $n\ge2$ be the largest dimension among a list
of representations on the long coordinates. If
$\lambda$ is a matrix coefficient of an irreducible
of that dimension, the positive invariant Casimir
sends it to $(n^2-1)\lambda$. In this normalization
one can see the factor by applying minus the sum of
the three squares to a highest vector in the
symmetric power of degree $n-1$. The diagonal
direction contributes $(n-1)^2$, and the two
off-diagonal directions together contribute
$2(n-1)$. The sum commutes with all rotations by
orthogonality of the adjoint, so Schur's lemma gives
the same factor throughout.

Write $\widehat\mu$ for one joint entry of the
coefficient measure against the products of
normalized unitary matrix entries (without dimension
factors), keeping **all** short coordinates and $A$.
For each fixed integer $L>0$ we claim
$$
                 \|\widehat\mu\|_{\rm TV}
              \le C_L e^{C_L y^{9/8}} n^{-L}.                       \tag{3}
$$
For a bounded multiplier of cost $T$, use the Casimir
$p$ times in just one maximal coordinate. Its expansion
into $3^p$ strings is covered by (1) at $k=2p$.
The result is at most
$C_p T e^{C_p y^{9/8}} n^{-2p}$, since
$n^2-1\ge3n^2/4$. If the singular term of Space §2
is present, truncate at $T=n^{6L}$. The omitted
coefficient costs at most $C a^{-B}n^{-L}$ by its
variation bound. Take $2p\ge7L$ in the retained part.
This proves (3). In particular the cutoff of the
singular factor used to prove the separate estimate
[Passage (3)](passage.md) need not be used for (3).
Both estimates hold for the same **untruncated**
coefficient. No estimate of a pointwise derivative
at rank loss is required.
