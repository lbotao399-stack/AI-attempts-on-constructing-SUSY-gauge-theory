# Independent review of the exact retained-history test

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent.
Author reviewed: the separately tasked compact agent.
This is an AI algebraic and scope review, not external human refereeing.

Reviewed [retained_history_reference_scope.md](retained_history_reference_scope.md)
in full. The reviewer suggested testing this reformulation; the author's
actual Fourier calculation and quantitative obstruction are reviewed here.

## Complete history and the actual connector

The product of the original normalized gauge kernels preserves every
physical source coefficient when its auxiliary outputs are integrated in
reverse order. This statement requires no nonzero physical Pfaffian and
no logarithm. The count of nonforest real coordinates per terminal cell is
exactly
\[
3\cdot244\sum_{s=0}^{N-1}81^s
=\frac{732}{80}(81^N-1)
=\frac{183}{20}(b^4-1),\qquad b=3^N.
\]
All forest orbits remain Haar variables.

For the stated transverse Fourier test, the two-dimensional amplitude
matrix in equation (5) of the note includes the actual connector.
Its second diagonal entry follows from the exact polynomial identity
\[
(1+z+z^2)^2+(1-z^3)(2+z)
=3+3z+3z^2.
\]
At the last blocking step both modes have a nontrivial cube root of
unity. Thus the entire amplitude matrix is zero: both
\(1+z+z^2\) and \(1-z^3\) vanish. Every earlier level is the actual
conditional mean image, so every mismatch in the full quadratic
history action vanishes. The other directions and colors are still
coordinates of that full action.

The fine wave has zero divergence. Its periodic inner product with
every exact gradient therefore vanishes. After the complete nested
forest gauge change, its fine squared norm cannot be smaller than
the original squared norm. The gauge-fixed forest edges are zero,
so using the nonforest coordinate list preserves that conclusion.
The numerator of the full history Rayleigh quotient is precisely
the original Wilson quadratic energy. Hence
\[
\inf_{u\ne0}
 \frac{(u,H_{\rm history}u)}{\|u\|^2}
\le4\sin^2(\pi/b)\le\frac{4\pi^2}{b^2}.
\]
This is a test vector for the full matrix, not a restriction of the
integrated physical field.

## Corrections and the finite-coupling law

During review, the initial statement about vanishing directional
periods was corrected to vanishing full-volume mean. For example,
the direction-zero line period at fixed \(x_1\) is
\(2b\sin(2\pi x_1/b)\xi\), and is not identically zero.
No vanishing line period is needed for the Fourier cancellation,
periodic integration by parts, or the claimed precision bound.
Holonomies have not been discarded.

The author also made the limiting argument explicit. The tested
classical precision is the limit of the exact normalized
finite-coupling precision at each fixed finite history depth.
Every logarithmic kernel normalizer remains in the finite-coupling
action. The pinned normalization lemma makes its additional
dimensionless Hessian contribution tend to zero as the equal
couplings decrease to zero. A depth-independent positive bound
for all sufficiently small equal couplings would therefore pass
to that fixed-depth limit and contradict the displayed bound as
the depth increases.

This order of limits is essential. A classical expression alone
would not justify silently replacing the exact normalized law.
The equal-coupling history is a permitted test of the proposed
uniform inheritance claim; it is not identified with an
already constructed interacting running-coupling trajectory.

## Verdict

Accept the exact failure of a depth-independent precision gap in
the stated unrescaled history norm, and the exact growing
coordinate count. They prevent direct inheritance of the current
fixed-step constants by merely leaving the history unintegrated.

Neither result rules out a different scale-dependent norm, a
better normalized cut estimate, or a construction that controls
the actual marginal without that gap. Primitive positivity and
kernel normalization do not establish those new estimates.
The theorem supplies no C15 completion and no score change.
