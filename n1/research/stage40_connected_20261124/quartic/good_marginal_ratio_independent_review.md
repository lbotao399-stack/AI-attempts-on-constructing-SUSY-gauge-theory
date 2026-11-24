# Independent AI review of the complete GOOD marginal density-ratio theorem

**24 November 2026. Reviewer: GPT-6 Astra Pro, quartic agent.
Author reviewed: GPT-6 Astra Pro, extraction agent.
Human operator: Li Botao. Task: Issue 27.**

I independently checked
[good_marginal_ratio_mixing.md](../extraction/good_marginal_ratio_mixing.md)
against the full product-ball covariance theorem and the actual flat and
curved conditional families. The result is accepted at its stated scope.

The principal Hessian and absolute weighted row bounds are preserved
under arbitrary additional GOOD pinning. Differentiating the same
normalized finite marginal gives the displayed expectation-minus-
covariance mixed Hessian, with its correct sign. Both parameter links
are outside the integrated set, so the covariance gradients use only
off-link Hessian entries. Triangular exponential weighting pays the
two endpoint row sums directly: no intermediate geometric sum is
required. The complete three-by-three mixed block costs at most three
times the scalar-entry bound. Thus the stated constants
\(6701447656899\) and \(13402895275395\) are the exact flat and curved
values of \(3(12801+2\cdot12801^2/c)\).

The straight interpolations remain inside the full three-dimensional
balls. Taking a difference between two marginal values cancels precisely
the normalizing logarithm. Unit mean of the positive density ratio then
converts its oscillation into its pointwise bounds. The total-variation
bound \(\tanh(\epsilon/2)\) uses that same unit-mean constraint; it is
not a comparison of two separately bounded partition functions.

For the explicit buffer, the constants are
\(64\cdot81\cdot24=124416\) and
\(124416\cdot32=3981312\). The fourth exponential-series term yields
the stated \(3\alpha r/8\) decay after the polynomial factor is
removed. The periodic full-cover case is correctly treated as an empty
changed boundary. The Banach-valued norm is taken after integrating the
same positive normalized difference, so all retained and original source
coefficients are controlled without a source-dimension factor. The
additional direct variation of a boundary-dependent observable is
explicitly retained.

The curved application is justified by the separately checked
[curved covariance theorem](curved_good_covariance.md), not merely a
formal substitution of constants. The density-ratio theorem does not
claim a rough-boundary conditional estimate, complex zero-freeness, or
an all-order compact logarithm. These exclusions are necessary and are
preserved in this acceptance.
