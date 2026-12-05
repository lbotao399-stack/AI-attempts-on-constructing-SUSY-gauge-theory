# Distinct internal AI review of the exact free thermal Pfaffian bound

Reviewer: GPT-6 Astra Pro, `/root/overlap_verifier`.
Author: GPT-6 Astra Pro, `/root/overlap_measure`.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai.
Reviewed file: `free_anchor.md`; the exact hash is in
`free_anchor_review_receipt.json`.

**Decision:** accept the all-volume identity-link theorem at its stated
scope. This is an internal AI analytic review, not external human refereeing
or formal verification. No gauge-integrated denominator margin is accepted.

I independently expanded the Wilson symbol square. The diagonal
`(1-cos p_mu)^2` and linear terms cancel exactly, leaving

\[
 1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu).
\]

Every term is nonnegative. Six pairs, each at most four, give the upper
bound 49. Thus the stated free lower and upper spectral bounds are correct
without importing an interacting estimate.

The two-case lower bound for the overlap singular value is also correct.
For a nonnegative scalar Wilson numerator the overlap squared singular
value is at least one half. For a negative numerator, division by the
square root at least one makes that numerator less negative. The resulting
lower bound is `sum(1-cos p_mu)/2`, which exceeds `sin^2(p_4)/4`.
Even temporal extent excludes every temporal sine zero.

At each momentum, the conjugate pair of spin eigenvalues appears twice,
and the three adjoint colors produce determinant exponent six. The
already-fixed positive Pfaffian has exponent three. This counts all
`12|Lambda|` coordinates and does not impose a new determinant-root measure.

The sine-product derivation uses all `N_0/2` roots of `z^(N_0/2)+1`.
Evaluation at one gives the half-product `2^(1-N_0/2)`. The remaining
temporal angles differ by pi, so the full product of squared sines is the
fourth power of this half-product, exactly `2^(4-2N_0)`. Combining the
number of spatial momenta and the Pfaffian exponent gives

\[
 4^{-3|\Lambda|}
 2^{(4-2N_0)3|\Lambda|/N_0}
 =2^{-12|\Lambda|(1-1/N_0)}.
\]

I also checked the coarser comparisons: denominators 676 and 196 for the
individual squared singular value give bases 2704 and 784, respectively,
after the exact temporal product. Their comparison with the sharper base
16 is arithmetically consistent.

The final qualification is necessary: the identity-link point has Haar
measure zero, so this rate is not an integrated lower partition bound.
Such a bound needs a quantitative neighborhood, its actual Haar volume,
the actual smooth gauge weight on it, and Pfaffian control throughout that
neighborhood. None is assumed in this review. No massless source
uniformity, coupling trajectory, continuum construction, or score increase
follows from the accepted free theorem.

The review is a direct analytic derivation; no additional finite numerical
sampling or Lean build was needed or claimed. The previously frozen
59-identity checker and its receipt were not modified.
