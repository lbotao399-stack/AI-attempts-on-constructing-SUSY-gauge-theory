# Locality of the second-block exceptional source correction

2026-12-11 10:42 UTC. Deterministic same-history consequence of the source-minor envelope and the native good-site compression. This note concerns original unnormalized coefficients relative to an auxiliary coefficient; no score change.

Write the oriented charge-skew second-block form in good/exceptional coordinates as
\[
 \mathcal A=\begin{pmatrix}K&L\\-L^T&M\end{pmatrix},
 \qquad \mathcal H=M+L^T K^{-1}L .
\]
The genuinely retained low source polynomial is the exceptional polynomial with this skew Schur matrix. If the source columns are \(j_i=(f_i,g_i)\), exact Gaussian elimination gives the hard contact \(f_i^T K^{-1}f_j\) (with its common Grassmann convention), and the exceptional column \(\widehat g_i=g_i+L^T K^{-1} f_i\), up to the orientation sign defined by the source order. Both the original and auxiliary exceptional-site diagonal regularization keep \(K,L\), all \(f_i\) and their contact identical. Signs do not affect the bounds below; no individual source uses a different orientation.

Assume the native gapped Wilson kernel and the uniform good compression inverse on the actual history. Overlap locality follows from the finite-range kernel sign functional calculus. The good inverse has a uniform exponential kernel by weighted conjugation: compress the weight with the diagonal projection onto the good set, perturb its exponentially local operator by \(O(\alpha)\), and invert by a geometric series using its original uniform inverse. The constant is independent of the size and shape of the removed set. The same proof applies to the charge-skew form since the charge form acts within sites. Hence for physical source columns with bounded square-summable exponential localization about marked sets \(S_i\),
\[
 \|\widehat g_i\|_2\le C_i e^{-a\,d(S_i,E)}
\]
with \(E\) the set of exceptional sites. To see this, commute the exponential weight for distance from \(S_i\) through \(K^{-1}\) and \(L^T\); restriction to \(E\) then pays the displayed distance. This statement does not apply to a global or volume-growing source without the assumed localization norm.

For any given even coefficient in finitely many such marked sources, let \(F_{\rm orig}\) be the genuine unnormalized coefficient, and let \(F_{\rm hard}\) be the term with all marks contracted through the exact hard contact but with the true *original* exceptional vacuum Pfaffian left in place. Every remaining term puts a nonempty even set \(S\) of labels on exceptional columns. Applying the 09:42 decomposable source-minor bound, with the same good Pfaffian and the same external contacts, gives
\[
 |F_{\rm orig}-F_{\rm hard}|
 \le C_\ell |\operatorname{Pf}\mathcal A_{\rm aux}|
       \sum_{\substack{|S|\ {\rm even}\\|S|\ge2}}
                   \exp\!\left[-a\sum_{i\in S} d(S_i,E)\right].
\]
In particular, on an original history whose marked neighborhoods are separated from all exceptional sites by \(R\), the error in the full source coefficient is at most \(C_\ell e^{-2aR}\) times the auxiliary vacuum coefficient. The proof includes exactly null exceptional modes and never divides by the original vacuum coefficient. The direct hard contribution still carries the original vacuum factor, so this comparison does not delete rough fields that leave a mark on the hard source.

The bound gives an original source *numerator* localization relative to a common auxiliary weight, not a normalized probability estimate under the original law. Integrating it with the original gauge and collar produces the corresponding auxiliary-law exponential incidence average. A physical comparison still has to pay the vacuum ratio at the scale of this incidence bound, or establish a local conditional version that cancels the same distant exceptional factors. No estimate of physical marked derivatives, coupled tuning or second-scale admission follows here.
