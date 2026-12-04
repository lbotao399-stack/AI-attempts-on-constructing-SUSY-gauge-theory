# Exact cyclic center-strip integration for native Wilson Ward measurements

Fix every adjoint link and the fundamental lifts outside one periodic time strip. The strip consists of the links in one fixed spatial direction \(i\), with common spatial basepoint \(\mathbf{x}_0\), one at each Euclidean time \(t\in\mathbb Z/N\). Choose reference lifts on the strip and denote their independent Haar-fiber labels by \(\sigma_t=\pm1\). The Wilson plaquette factor is \(\exp(\beta\,\operatorname{Re}\operatorname{Tr} U_p/2)\), up to a field-independent constant.

**Exact reduction.** A purely spatial plaquette meets the strip at most once: its other \(i\)-edge is displaced spatially. A temporal plaquette involving \(i\) either misses the strip or meets it in the two \(i\)-links at \(t,t+1\). All other plaquettes miss it. Reversing the orientation of an edge leaves its center label unchanged. Thus on this actual conditional Haar fiber the Wilson density is, exactly,
\[
 \exp\!\left(\sum_t h_t\sigma_t+\sum_t J_t\sigma_t\sigma_{t+1}\right),\qquad
 T_t(a,b)=\exp(h_t a+J_t ab),\quad Z_{\rm strip}=\operatorname{tr}(T_0\cdots T_{N-1}).
\]
Both couplings are computed by summing the actual associated reference plaquette traces times \(\beta/2\). No positivity assumption on \(h_t,J_t\), sector restriction, center flip of the fixed exterior, or averaging over boundary twists is made. The gauge links are periodic; the fermion AP signs stay untouched. The \(2^{-N}\) Haar multiplicity factor is required for a raw strip marginal, and cancels only in a normalized conditional expectation.

The Wilson–Majorana matrix is a function of adjoint links, so at fixed adjoints the entire original Pfaffian, adjoint matrix derivatives, and bordered polynomials are unchanged by these labels. That is an algebraic statement, valid also at a Pfaffian zero. If the outer measure is signed, perform the positive Wilson fiber expectation first and leave its signed Pfaffian multiplier outside; do not interpret the signed outer measure as a probability. Source terms that use fundamental words have a strip parity equal to the set of strip edges of odd multiplicity in that word. Keep the source coefficients unmodified and replace its parity by the exact expectation
\[
 \langle \sigma_{t_1}\cdots\sigma_{t_k}\rangle=
 \frac{\operatorname{tr}\prod_t[D^{\mathbf 1_{t\in\{t_1,\ldots,t_k\}}}T_t]}{Z_{\rm strip}},
 \qquad D=\operatorname{diag}(-1,+1).
\]
For products of source terms in the *same* history, insert the symmetric difference of the two parity supports; in particular, \(\langle\sigma_t^2\rangle=1\), not \(\langle\sigma_t\rangle^2\). For the native independent-history quadratic statistic integrate each history under its own conditional weights before taking the bilinear pairing. Both original source tapes, mixed marks and contacts survive.

**Implementation.** Precompute the ordered matrix product on every contiguous subinterval of \([0,N)\) in \(O(N^2)\) elementary 2-by-2 multiplications, including identity for empty intervals. A parity query of size \(k\) then costs \(O(k+1)\) multiplications, including with \(J_t=0\) (no inverses). In Wilson clover linear terms, the support is empty, a singleton, or adjacent times; at most two such words give size at most four. Cache by support rather than by spatial origin. Exact sequential sampling is also \(O(N)\): pick the initial sign with probabilities \((T_0\cdots T_{N-1})_{aa}/Z_{\rm strip}\); conditional on it, at each step use weights \(T_t(a,b)(T_{t+1}\cdots T_{N-1})_{b,a_0}\). This is an exact blocked conditional update on all strip signs including the seam, rather than a sequential local approximation. Rescaling matrices by scalar factors leaves conditional expectations invariant; track the scalars for the raw marginal. Directed entry intervals and positive summation suffice; subtraction is required only for signed parity numerators. Exact integration removes this conditional component of the estimator variance. It does not remove the variance, signed cancellation, or mixing problem of the remaining adjoint/exterior distribution, and does not prove the heavy Ward sign.

The accompanying integer replay uses positive rational transfer factors, frustrated rings, zero bonds, exact sampling marginals, and exhaustive parity-support and seam checks. No new physical score is claimed.

**Width-\(w\) extension without a dense transition application.** Select \(w\) strips in the same spatial direction and at distinct basepoints. A spatial plaquette now contributes a two-sign bond within a slice if both parallel \(i\)-edges are selected; the other cases are unchanged. The exact transition from slice \(t\) is
\[
 T_t=\operatorname{diag}(W_t)\bigotimes_{a=1}^w
  [\exp(J_{t,a}\sigma_a\sigma'_a)]_{\sigma_a,\sigma'_a},
\]
where \(W_t\) includes all spatial bonds and fields in that slice. Apply each \(2\times2\) factor in its own index, at cost \(O(w2^w)\) per vector. A trace computed on all basis vectors therefore costs \(O(Nw4^w)\) arithmetic operations and \(O(2^w)\) working memory beyond inputs. Strip parity/readers are additional diagonal factors with entries \(\pm1\). This exact extension covers all signs on the selected native strips, including frustrated spatial bonds, and still leaves the adjoint/exterior measure unchanged.
