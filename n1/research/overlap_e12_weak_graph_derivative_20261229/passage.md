# Haar replacement with one derivative in the observed product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

## 1. Statement

Keep the fitted law, first-step convention, selections
and hypotheses of [Pivot](pivot.md). Use exactly the
single-use stretch of
[Passage §1](../overlap_adjoint_20261205/overlap_microscopic_marks_passage_dec26.md)
with parameters as in
[Source (3)](../overlap_adjoint_20261205/overlap_coincident_marks_source_dec26.md).
Call the product $g$ and let $D$ contain the complementary
arguments. Use length at least $D_*=\lceil y^6\rceil$,
with the fixed exclusions and gaps of order $H=\lceil
y^4\rceil$. As in Passage, exclude from $D$ all the selected
bonds and any function reevaluating them, including the
extra bond of Pivot. The ket itself still depends on them.
Let $dg$ denote probability Haar measure. Put
$$
 \Delta=(g,D)_*\rho_{I,t}-dg\otimes D_*\rho_{I,t}.
$$
Given any $P>0$, one can arrange the selections so that
$$
 \|\Delta\|_{\rm TV}
     +\sup_{\mathcal X}\|\mathcal X^*\Delta\|_{\rm TV}
       \le C_{t,d,I,P}a^P .                                       \tag{1}
$$
The supremum uses left and right unit invariant fields on
the group coordinate. Our transpose pairs with $Y$ by
integrating $\mathcal X Y$ against $\Delta$. One can use
either sign for the norm. Differentiation concerns the
product variable with the complement frozen. It does not
differentiate the image-measure estimate of Passage.

## 2. The successful part

Use the conditional segments of Passage §§2–4. Write
$b'=\lceil C(P+1)\log(1/a)/\log y\rceil$ with a sufficiently
large absolute $C$, for example $2000$. Use **eight** lists
of $R=\lceil y^{3/2}\rceil$ individual reserve bonds and
one more pivot, with gaps $1000H$ also from this pivot.
The segments need $O_P(y^5)$ length by Source. The lists
need $O(y^{11/2})$, which fits in any fixed fraction of
$D_*$ eventually. The total number of segments, reserves
and the pivot is below $y^2$. Avoid the fixed windows in
Passage and those of the pivot. The chart and group
estimates still involve at most $y^2$ derivative and
event demands in any term.

Write $U$ for the product of eight success factors in
Passage §3. The extra pivot is left untested. For the
image of $U\rho_{I,t}$, each matrix entry in representation
dimension $n\ge2$ has coefficient measure on $D$ of
variation at most
$$
 C_{t,d,I}y^{C_I}
       \min\!\left(y^{-b'/32},(C'_j R y/n)^8\right).               \tag{2}
$$
For the first estimate retain all the success factors
when using the segments. For the second choose the first
smooth reserve in each of the eight lists as in Passage.
The factor $R^8$ counts these choices. All earlier
indicators are fixed as those selected links move.
One integration by parts per selected link uses the
bound $n/(n^2-1)\le2/n$ with the Pauli convention.
The derivatives on the ket use the corresponding subset
in Passage (2). Thus (2) is just Passage (6) with this
larger count of reserves. There is no demand for
simultaneous derivatives in all the bonds of a segment.

The trivial representation in the difference with the
Haar product cancels. Fourier inversion has a cost
$n^3$ from the entries and dimension. One invariant
derivative increases it to at most $n^4$. Indeed the
representation of dimension $n$ is the symmetric power
of order $n-1$ of the fundamental one and the generator
has operator norm at most $n-1$ in these units. For
$K=\lceil y^{b'/256}\rceil$ sum first up to $K$ and then
beyond. Apart from the prefactor in (2) the cost for
the derivative and for the original difference is at most
$$
 C\left(K^5 y^{-b'/32}+(C'_j R y)^8 K^{-3}\right).                 \tag{3}
$$
For the tail one can telescope
$(x+1)^{-4}\le x^{-3}-(x+1)^{-3}$ for $x\ge1$.
This and the finite sum bounds are in
[FourierTail.lean](FourierTail.lean). Both powers in (3)
give $O(y^{-3b'/256})$ up to polynomial factors, enough
for (1) after the prescribed choice of $b'$. In particular
the inverted series and its one derivative converge
absolutely with coefficient measures on the complement.
Uniqueness follows by applying the density of matrix
coefficients to each complementary Borel set. This
justifies differentiation of the **series** and the
measure interpretation of the derivative.

## 3. The entire product

For $B=1-U$ at least one of the eight lists must have
$u_e\ne1$ at all its bonds. By
[Conditional §1](../overlap_adjoint_20261205/overlap_division_conditional_dec25.md)
and Passage §3 this gives the union in Pivot §3, with
one prescribed event per failed bond. Their windows
are separated. The choice of pivot keeps $B$ and these
events independent of its motion and of its local tag
choices. Thus [Pivot (2)](pivot.md) bounds the derivative
of the discarded part. The original norm estimate follows
as in Passage (5) using the same number of events.
The derivative of its product Haar comparison is zero.
This proves (1) for the actual normalized image.

The bound still applies to coefficients multiplied **after
projection** by $C^1$ functions of $g$ with both suprema
bounded. In fact
$\mathcal X^*(b\Delta)=b\mathcal X^*\Delta-(\mathcal X b)\Delta$.
This is valid with bounded Borel dependence on $D$.
The directions may be rotated or reversed by fixed factors
on $D$ by expansion in three components. Consequently
(1) applies with $u g v$ or $u g^{-1}v$ as the observed
coordinate when $u,v$ are fixed by $D$. The comparison
term in this use is the **Haar integral with the
multiplier**, whose derivative need not vanish.
