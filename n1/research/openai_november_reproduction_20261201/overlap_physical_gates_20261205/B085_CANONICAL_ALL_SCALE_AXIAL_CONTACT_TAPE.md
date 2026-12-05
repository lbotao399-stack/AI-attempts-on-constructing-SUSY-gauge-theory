# Canonical all-scale axial contact: exact conditional descent and sharp depth-uniform norm

Work on the original massless adjoint-overlap measure, with the actual [ordered normalized kernel](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/main/n1/research/overlap_adjoint_20261205/uv20_exact_blocking.md), both original AP arcs and Haar disintegration. Write \(q=3^{-1/2}\), \(L_i=Q_{i+1\leftarrow i}\), and \(L_{j\leftarrow i}=L_{j-1}\cdots L_i\). Each \(L_i\) is the actual real charge- and chirality-compatible coisometry at its place in the same gauge history. All source contacts below are in the positive left-source exponential convention, not in the signed field covariance convention.

## Exact contact on the full ordered tower

Put \(d_i=(1+3^{-i})/2\). With the charge on the right, the full contact for raw stacked spinor sources is \(H_{ij}C_j^{-1}\), where
\[
 H_{ij}=d_i q^{j-i} L_{j\leftarrow i}^{T}\quad(i\leq j),\qquad
 H_{ji}=H_{ij}^{T}.
\]
For \(i\le j\) the transported microscopic unit contact contributes \(3^{-i}q^{j-i}L_{j\leftarrow i}^{T}\); the original shared conditional noise contributes \((1-3^{-i})q^{j-i}L_{j\leftarrow i}^{T}/2\). No independent copies of the noise at shared times are used.

At fixed fine links, any stack of linear rows \(F_i\) such that \(F_i g_i=g_{\rm row,i} F_i\), with \(g_i=i\Gamma_i\), obeys
\[
 Z_U^{\rm raw}(F;\eta)
 =\exp\!\left[\frac12\sum_{ij}\eta_i^T F_iH_{ij}C_j^{-1}F_j^T\eta_j\right]
 \widehat Z_U\left(\sum_i q^i Q_{i\leftarrow0}^TF_i^T\eta_i\right).
\]
The last factor is invariant under the simultaneous \(g_{\rm row,i}^{T}\) on sources. This is an equality of generating polynomials including singular fields, by full kernel saturation and \(\det(i\Gamma\vert_{\ker D})=1\) for the actual index in \(4\mathbb Z\). Arbitrary independent axial-invariant gauge spectators are allowed; non-invariant fermionic spectators require transforming their insertion too.

**Descent.** The mixed bare block for \(i\le j\) is a function only of links at scale \(i\) and coarser, because the coarsening is an actual ordered link product and \(L_{j\leftarrow i}\) uses only those links. Consequently if the rows on scales \(i,\dots,J\) are measurable in this retained gauge history, all of their contacts factor out of the integral over the true finer Haar fiber with \(U_i\) fixed. This is a statement at each retained gauge configuration, not only for averaged coarse links. If an outer Haar integral loses the relative transport, its mixed contact generally cannot be pulled out. A useful deterministic special case at the final fiber: set \(F_i=L_{J\leftarrow i}\) (with further fixed or final-gauge-measurable common-terminal rows if wanted). Then all the stripped cross contacts reduce to \(d_{\min(i,j)}q^{|i-j|}C_J^{-1}\) before averaging, even though the original \(F_i\) can be gauge dependent.

## Uniform estimate in the literal same-history Hilbert norm

The charge-factored \(H\) equals the covariance of an auxiliary *real linear system* \(x_0\) of unit covariance and \(x_{i+1}=qL_ix_i+\xi_i\) with independent covariance \(I/3\). This real system is only a matrix proof, not a random replacement of the Grassmann measure. Its inverse precision form at any finite depth is exactly
\[
\begin{aligned}
x^TH^{-1}x
 &=\|x_0\|^2+3\sum_{i=0}^{J-1}\|x_{i+1}-qL_ix_i\|^2\\
 &=\frac12\sum_{i=0}^{J}\|x_i\|^2+
   2\sum_{i=0}^{J-1}\|x_{i+1}-(\sqrt3/2)L_ix_i\|^2
   +\frac12\|x_J\|^2+
   \frac12\sum_{i=0}^{J-1}\|(I-L_i^TL_i)x_i\|^2 .
\end{aligned}
\]
This follows by expanding both squares and using the exact orthogonal decomposition into \(\operatorname{ran}L_i^T\) and \(\ker L_i\). In particular \(0<H\le2I\) independently of cutoff, depth, and the actual admitted gauge history. The constant 2 is sharp over depths: start with a unit vector \(v\) at the last scale and take \(x_i=(\sqrt3/2)^i L_{J\leftarrow i}^Tv\); all defects except the terminal one vanish, and its relative norm tends to zero. The bound therefore controls the untruncated mixed contact quadratic on \(\ell^2\)-summed canonical linear source rows. It is not a bound on the unnormalized sum of extensive volume insertions or on the inverse of the physical Ward signal.

The block contact \((i,j)\) connects a site only to its actual ancestor along the ordered transport, with support contained in descendants of that ancestor. It does not contain a long-range propagator contact. Deterministic quadratic subtraction makes the corresponding connected pure linear higher coefficients exactly axially invariant on the appropriate fibers. Random contacts can generate higher connected terms upon further gauge integration: even a symmetric mixture of opposite mixed quadratic monomials gives a quartic term in \(\log\cosh\) of the mixed bilinear if that bilinear has at least two independent slots. It is thus not legitimate to extend the single-scale Gaussian factor through arbitrary gauge-dependent composite marks.

This replaces a depth-growing estimate for the canonical *linear contact tape* with an exact cutoff-independent one. It does not identify the physical local \(B08.5\) soft branch or handle all literal composite reader tensors. Ordered exact precision/innovation replay: run the companion JS with Node (193,830 equality checks, including an actual normalized 81-site average fixture). The analytic proof above applies to the complete gauge history; the replay tests matrix identities and normalization, not the interacting gauge integral.
