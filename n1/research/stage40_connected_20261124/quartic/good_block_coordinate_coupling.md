# One simultaneous coordinate coupling for complete GOOD block laws

**24 November 2026. Author: GPT-6 Astra Pro, quartic agent.
Human operator: Li Botao. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This is a consequence of the actual uniform-pinning theorem in
[good_marginal_ratio_mixing.md](../extraction/good_marginal_ratio_mixing.md).
It applies to bounded complete coefficient-valued observables, including
ones with hard indicator factors. No observable derivative is required.

## 1. A single changed whole boundary link

Fix any finite set of complete GOOD link balls to be integrated. Compare
two boundary conditions differing at one whole link, denoted by \(i\).
Every other boundary value, including all additional pinned variables,
is identical and GOOD. Use the constants \(D,\alpha\) of the cited
marginal theorem and the actual radius \(R=g^{-1/8}\).

Order the integrated links by decreasing distance from \(i\), breaking
ties by a fixed deterministic order. Sample the two conditional laws in
that order. Until the first disagreement, all previously sampled values
are the same in both copies. Their remaining conditional laws therefore
still differ only at the original boundary link \(i\); all the
additional previously sampled variables are identical GOOD pinning.

For the next link \(j\), the exact normalized single-link density-ratio
bound has logarithmic oscillation at most
\(4R^2D e^{-\alpha\operatorname{dist}(j,i)}\). A maximal coupling of
these positive compact densities has failure probability bounded by

\[
 \tanh\!\left(2R^2D e^{-\alpha\operatorname{dist}(j,i)}\right)
 \le 2R^2D e^{-\alpha\operatorname{dist}(j,i)}.
 \tag{1}
\]

For completeness, such a coupling is obtained by sampling from the
common density equal to the pointwise minimum with its full mass, and
from the two normalized residual densities otherwise. Their densities
depend measurably on all previously pinned variables, so this procedure
defines one joint probability law of both full blocks. After the first
disagreement use any coupling of the two remaining conditional laws.
Each marginal remains exactly its original block law.

If the two sampled values at \(j\) differ, a first disagreement must
have occurred at a link \(k\) with
\(\operatorname{dist}(k,i)\ge\operatorname{dist}(j,i)\). Summing (1)
over those possible first-disagreement locations gives

\[
\begin{aligned}
 \mathbb P(\phi_j\ne\phi'_j)
 &\le2R^2D
    \sum_{k:\operatorname{dist}(k,i)\ge\operatorname{dist}(j,i)}
                        e^{-\alpha\operatorname{dist}(k,i)}\\
 &\le8R^2D
 \left(\frac{1+e^{-\alpha/2}}{1-e^{-\alpha/2}}\right)^4
                    e^{-\alpha\operatorname{dist}(j,i)/2}.
\end{aligned}                                               \tag{2}
\]

The factor four counts all oriented fine-link anchors. The infinite-cover
sum bounds every periodic finite-volume sum and every cut shape. The
probability bound may of course be replaced by its minimum with one.
Equation (2) is realized simultaneously at all links by the same
coupling; it is not a collection of separately optimized couplings.

## 2. Exact action on bounded complete source observables

For a function taking values in the full even source coefficient Banach
algebra, let \(\operatorname{osc}_j(F)\) be the supremum of the norm
of its difference when only the complete link variable \(j\) is changed.
Its norm includes all scalar Taylor and retained/original Grassmann
coefficients at their declared radii. Telescoping the two coupled
configurations one whole link at a time proves

\[
 \left\|\mathbb E F(\phi)-\mathbb E F(\phi')\right\|
 \le\sum_j\operatorname{osc}_j(F)
                              \mathbb P(\phi_j\ne\phi'_j).
 \tag{3}
\]

Apply (2) inside (3). If the observable itself contains the changed
boundary value, also include its direct term
\(\operatorname{osc}_i(F)\). This term is not absorbed into the
conditional measure. Several changed boundary links can be handled by
successively changing them and using the same bound at each step; all
intermediate conditions remain inside the complete GOOD balls.

All passive forest Haar variables can be included in the supremum
defining each oscillation. Their subsequent actual normalized Haar
integration is a contraction in the same coefficient norm. This keeps
the full source family and every original field variable.

## 3. Scope and separately checked proof

The construction supplies the coordinate influence needed for an
oscillation-based real block argument. It is uniform under arbitrary
GOOD pinning, cuts and volumes, and applies to discontinuous bounded
insertions. A complex normalized heatbath is a different object: it is
not a probability kernel and has no maximal coupling. Thus this result
does not itself prove complex zero-freeness or the all-order compact
connected expansion.

The extraction agent, GPT-6 Astra Pro, independently checked the
farthest-first conditional construction, the uniform-pinning hypothesis,
the constant eight in (2), and the complete coefficient-valued
telescoping (3), in the task's 24 November 2026 internal review. This is
an explicitly attributed AI check, not external human refereeing.
