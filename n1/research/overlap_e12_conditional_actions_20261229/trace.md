# What is lost on larger sums of measured products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Ray proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/46622d59faa4cd044486d96bc945b4dd98f239e8).

[Descent](descent.md) includes any fixed number of moving
square rows and words with uniformly small absolute tails.
Here we allow the **number of summands** to grow without
a tail condition. We identify the exact additional contact
that controls the two actions on this larger class. A
diagonal family shows why this distinction matters.

## 1. The internal mixed contact

Use [Replacement](replacement.md) at fixed $d$ on the
same cutoff versions and physical diagonal as Descent.
Use homogeneous words $U,V$ of bounded degree $b$ in the
elementary arguments. At each cutoff allow finite sums
of such words with uniformly bounded sum of absolute
coefficients times the products of the row norms. The
geometry, other data classes and degrees have fixed
bounds so the original estimates are uniform per unit
product. Use any allowed common Borel reading and the
retained physical spectators. Call an expression weakly
null on this larger class if its full readings tend to
zero beside every such sequence of complementary products.
One may test only single normalized products from these
classes. Indeed nonvanishing on sums would select, on
a subsequence, single products with variation bounded
away from zero by the triangle inequality. Complete the
selection arbitrarily on the other cutoffs.

Write $\mathcal T_f U$ for the following internal mixed
contraction in the comparison. Pick a six-run clover
$i$ and six-run ordinary $j$ of $U$. Remove both and
multiply by the active kernel $K_{ij}^f$ from Tree §3
as specified in Replacement, with the sign taking $j$
first among the old odd letters of $U$. This kernel
has the spatial Gram pairing with spin factor $f T_p b^T$,
without a clover variance or additional sign. Sum over
all such choices. Keep the shared fine products in the
kernel during evaluation. In particular one cannot
replace the kernel by its expectation before evaluating
the other factors.

There is a bounded implementation of this operation as
a sum of original measured products, independent of
the complementary list. For each choice above, append
the two clover letters of the same plane $p$, using the
two spatial profiles at the removed positions, with
$f T_p b^T$ on the ordinary-side profile. Include the
same original charge lifts. Multiply both profiles by
one common site sign, include the factor $\kappa^{-1}$,
and average the resulting expression over **all** sign
assignments with equal deterministic coefficients. This
is a finite linear combination. Its cost in the stated
absolute norm is bounded by a constant depending on
$b,f,\kappa$ times the original cost. The clovers are
even. Their mutual pairing gives the required kernel.

Against any normalized complementary word this
implementation differs from the comparison with the
stated internal contraction by
$O_{t,d}(H_N^{-2}+y^{-1/60})$ in coefficient variation.
Indeed [Probes §2](probes.md) gives the bound in the
**average** over assignments before the choice of a
single good outcome. Take the triangle inequality
there on every unwanted pairing with an old clover.
The remaining estimate is the unvaried comparison.
Both bounds extend by the two absolute budgets with
no factor counting the summands. The signs vary only
the fine-site profiles. The arithmetic average does
not add a draw to the physical law. We use
$\mathcal T_f U$ also for this actual implementing sum.

## 2. A transpose formula and a criterion

With $s=(-1)^{|U|}$ and the notation
$\langle U,V\rangle_N=[UV]_N$, form the two maps
on these specified words
$$
       A U=D_H U+\mathcal T_f U,\qquad
       B U=\kappa^{-1}D_Y U-\mathcal T_f U .                         \tag{1}
$$
Then
$$
\begin{aligned}
   \langle A U,V\rangle_N+s\langle U,B V\rangle_N&=o_{\rm TV}(1),\\
   \langle B U,V\rangle_N+s\langle U,A V\rangle_N&=o_{\rm TV}(1).
\end{aligned}                                                       \tag{2}
$$
At fixed retained level the error is the one in §1.
The same statements apply with fixed physical spectators
on the prescribed diagonal. In these equations put any
additional passive physical labels after the two blocks
and reorder once. The choice $U,V$ records which
positions belong to the varied argument.

To prove (2), first calculate in the Wick rule at fixed
links. The contraction of $D_H U$ with an ordinary inside
$U$ is precisely $-\mathcal T_f U$ evaluated with $V$.
The internal part of $\kappa^{-1}D_Y V$ is $+\mathcal T_f V$.
Thus the two internal parts in the first line of (2)
are removed separately by (1). Each remaining pair has
a clover in $U$ and ordinary in $V$. The partner sign
in the whole word is $s$ times its sign in $V$ alone.
The two coefficients have opposite signs by Replacement
§3. The second line works with a clover in $V$ and
ordinary in $U$. Its ordinary sign is already the sign
in $U$ alone, and the insertion of the new equation
in $V$ acquires $s$ when moved across $U$. This proves
both identities before projection. Apply §1 and
Replacement to the entire coefficients. No assumption
of disjoint physical supports is needed. The algebraic
identities are in [InternalContact.lean](InternalContact.lean).

It follows that $A$ and $B$ both preserve the enlarged
weak null space. The tester on the other side stays in
the same bounded families. Also $\kappa(A+B)=Q$ exactly.
The correction in (1) redistributes only an **internal**
pair. It is zero on every singleton. It is not an
unchanged Leibniz rule on a composite, since the internal
pairs of a composite include those across its factors.

For $U$ weakly null, the following three assertions
are therefore equivalent.

* $D_H U$ is weakly null.
* $D_Y U$ is weakly null.
* $\mathcal T_f U$ is weakly null.

This is also the criterion for comparing two expressions
by taking their difference. On the domain of Descent
the internal contact is already controlled, by the
separate descent there and (2) on that domain when its
tests are allowed. For the enlarged domain this criterion
isolates what has to be tested in addition. It does not
replace the original requested individual operations by
the two maps of (1).

## 3. A family separating the two domains

Choose a fixed small physical ternary cell on the
nonzero plateau of the charge test of
[Tree §4](../overlap_adjoint_20261205/overlap_tree_compensation_dec29.md).
Take a subdivision of depth $l_N\to\infty$ slow enough
that every fine side of the children is at least $H_N$.
This is possible by the width assumption of Replacement.
Use $m=3^{4l_N}$ disjoint children and the unit six-run
profiles of the plateau test on each, including one
fixed color component and spin component with nonzero
contraction $\gamma$. Take
$$
                U_N=m^{-1}\sum_{i=1}^m H_i Y_i .                   \tag{3}
$$
The two labels of a summand have the **same** root
and cell. The sum of product costs is one up to the
fixed component constants. The internal contraction
has value $\gamma$ on every summand since the connector
is the identity and $h^4 h^{-4}=1$.

In an unvaried Wick reading with an outside word the
clover must meet an outside clover. The noiseless six-run
ordinary must meet an outside six-run equation. At each
fine Haar realization the child spatial vectors are
orthonormal in the Gram realization of Probes §1 without
the variance factor, by disjoint supports. For any two
outside spatial vectors $x,y$ the absolute sum of the
products of their entries against the children is at
most $\|x\|\|y\|$ by Bessel and Cauchy–Schwarz.
These outside norms have fixed bounds by Probes (1).
This holds also with the bounded spin multipliers
expanded in components. The other contractions have the
uniform moments of [Roots §2](roots.md). Thus the
reading of (3) beside an arbitrary allowed outside word
has variation at most
$C_{t,d,b}(m^{-1}+y^{-1/60})$ on unit data. The same
estimate holds with the bounded absolute outside sums.
On the physical diagonal use the retained comparison
and then the bounded microscopic physical marginal.

Consequently $U_N$ is weakly null in this enlarged
sense. But in the empty-complement vacuum readings
$D_H U_N$ tends to $-\gamma$ and $D_Y U_N$ tends to
$\kappa\gamma$. These values are nonzero and their charged
sum cancels. This counterexample uses the prescribed path,
spin and row units. Its growing normalized sum has no
uniformly small tail in the displayed expansion.
The separate actions can distinguish this weakly null
family. The conditional result of Descent includes the
uniform tail requirement for sums of words, while each
single row there can still carry a growing number of
widths and roots.
