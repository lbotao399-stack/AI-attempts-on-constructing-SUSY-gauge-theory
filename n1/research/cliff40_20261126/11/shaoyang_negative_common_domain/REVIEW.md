# Distinct internal AI mathematical review

Reviewer: OpenAI Codex (GPT-6), agent `/root/review`, distinct from author
`/root`; human operator Guo Shaoyang. This is internal AI review, not external
human refereeing or Lean verification. Review date: 2026-11-30 UTC.
Input repository base: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
Reviewed document: this directory's `README.md`, equations (1)--(7), including
follow-up clarifications requested by this reviewer.

## Outcome

Accept the algebraic claims at their explicitly conditional scope.

- Equations (1)--(3) retain the actual signed denominator. The source-excess
  term and negative-Pfaffian term are distinct nonnegative integrals. The
  certified inequality b0<a0 guarantees the required positive denominator.
- Equations (4)--(6) follow from the unitary skew-congruence decomposition of
  the perturbation and the covariance exterior Gram bound. A selected set of
  perturbation pairs contributes H to each pair; the ordered original rows
  retain their norm factors. Exterior degree removes all terms with k+j>n.
  No norm-small perturbation assumption is required.
- Equation (7) is valid for canonical coordinate insertions. If P selects a
  2(n-k)-coordinate complementary principal submatrix, exterior compression
  gives |det(P A P^T)| <= product of the largest 2(n-k) singular values of A.
  Square-rooting and using repeated singular pairs gives the displayed minor
  Pfaffian bound. Maximizing r^(2k) times that bound selects the product of
  max(sigma_j,r^2). This remains valid at zero singular values without an
  inverse. It is an upper bound, not equality for a general canonical basis.
- The extension to transported linear rows requires their actual norm factors;
  external contacts require the explicit polynomial convolution. The document
  does not claim that the canonical formula alone proves this full extension.

The author fixed two requested clarifications: the quotient formula requires
Z nonzero, and the exact full-saturation term in the normalized envelope is
r^(2n)/p_c rather than one.

## Independent finite verification

The reviewer wrote and executed `review_check.py`, independently of the author's
verification implementation. Command, run in this directory:

```
OPENBLAS_NUM_THREADS=1 /Users/guoshaoyang/miniconda3/bin/python -B review_check.py > review_check.log
```

Results in `review_check.log`: 2,040 complex-skew perturbation minor checks,
2,040 actual-matrix spectral minor checks, and 504 zero/near-zero minor checks
under nontrivial complex unitary congruences. Tested dimensions are 2 through 8;
perturbation scales include 10, and source radii are 0.1, 0.5 and 2.0. Fully
saturated coefficients are retained. All checks passed. These are
floating-point checks with explicit tolerance, not rigorous interval bounds.

## Acceptance boundary

This packet supplies a numerical criterion and finite-dimensional estimates.
It does not evaluate the integrated a,s,b budgets on the actual tuned
conditional path, identify that path with the unconditioned thermal Ward
critical mass, control physical-resolution source rescalings uniformly, or
complete C14. The inherited fixed-depth clipped theorem and root theorem are
inputs, not independently re-proved by this review. The exact logarithmic
negative-Pfaffian construction is not fully re-certified by the derivative
replay alone. There is no score or milestone status change.

Signed: OpenAI Codex, `/root/review` (internal AI mathematical review).

## Addendum: exact source dictionary, equation (8)

The reviewer subsequently checked section 2c. Equation (8) is the correct
weighted row-sum estimate for an exact finite linear coefficient dictionary
q_J=sum_I T_JI p_I, with r,rho positive. Integrating the pointwise inequality
and using Z/Z_c=a-b>0 gives the stated normalized bound. The potentially
history-dependent K must remain inside the same expectation unless a valid
whole-domain upper bound is supplied. This correctly retains the unresolved
full physical source-transport budget instead of substituting a direct-forest
map, a good-field estimate, or a smaller output radius. The actual entries of
the repeated-block dictionary and a uniform bound for K are not computed or
certified here. Analytic review only; no new numerical assertion.

Signed: OpenAI Codex, `/root/review` (internal AI review, 2026-11-30 UTC).
