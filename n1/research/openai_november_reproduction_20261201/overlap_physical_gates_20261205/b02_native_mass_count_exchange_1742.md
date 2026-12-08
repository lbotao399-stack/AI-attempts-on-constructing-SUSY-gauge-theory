# B02 exact native mass-insertion count and odd exchange for paired low susceptibility

Use actual adjoint overlap \(D_\mu=\mu+(1-\mu)D_0\), original AP both cuts, true \(\beta=4\log N\), original Pf/Haar/Wilson/positive collar. \(K_{ij}(\mu)\) are the four actual seam-**integrated** half kernels; each uses its true conditional Pf weight at \(\mu\), not a common seam law. Reflection gives \(K_{01}=K_{10}\) in the matched real setup. The objective is control of the signed low-current from the [exact mass-transport note](b02_native_signed_mass_transport_1742.md), not an assumed sign of unweighted singular mode counts.

## Exact positive polynomial on each original seam row

On any fixed admissible history U, normal \(D_0\) has the GW circle and the adjoint antiunitary \(J^2=-I,\ JD_0^\dagger J^{-1}=D_0\). The latter makes complex eigenvalues individually doubled, and \(\gamma_5\)-Hermiticity supplies their conjugate partners. Thus each nonreal eigenvalue quartet of singular value s contributes \(a_\mu(s)=s^2+(1-s^2)\mu^2\) to the actual positive Pf. On the two real ends of the GW circle, each exact zero Kramers pair contributes \(\mu\) (for \(\mu\ge0\)) and each s=1 pair contributes 1. Do not assume the number of zero pairs is even. Hence
\[
 p_\mu(U)=\mu^{z(U)}\!\!\prod_{j\ {\rm nonreal\ quartets}}\!\![s_j^2+(1-s_j^2)\mu^2]
\]
is a polynomial with nonnegative coefficients, \(z(U)\) the number of actual zero Kramers pairs. All coefficients remain integrable on the compact actual seam space, e.g. bounded by p1=1. The exact native seam integral of each coefficient gives \(K_{ij}(\mu)=\sum_k c_{ij,k}\mu^k\), \(c_{ij,k}\ge0\); measure multiplying the Pf is the true \(\mu\)-independent crossing Wilson/collar/Haar. No exchange of any original conditional densities was made.

For \(\mu>0\) this polynomial has an explicit mark on the true sampled U: take \(K(U,\mu)=z(U)+2\sum_j B_j\), where given U the \(B_j\) are independent Bernoulli with success probability \(\mu^2(1-s_j^2)/a_\mu(s_j)\). The label law after averaging over the **actual Pf-conditioned seam row at \(\mu\)** is exactly \(P^\mu_{ij}(K=k)=c_{ij,k}\mu^k/K_{ij}(\mu)\). This is only a positive bookkeeping extension of the actual path measure, no new gauge law. It follows pointwise or by the generating function that
\[
 \partial_{\log\mu}\log K_{ij}(\mu)=E_{\mu,ij}K,\qquad
 \partial_{\log\mu}^2\log K_{ij}(\mu)=\operatorname{Var}_{\mu,ij}K\ge0.
\]
The count's conditional mean is also the sum of \(q_\mu(s)=\mu^2(1-s^2)/a_\mu(s)\) over Kramers singular representatives; its s-derivative \(-2\mu^2s/a_\mu(s)^2\) gives exactly the previous native low-spectral-shift integral. Topological zero pairs are counted rather than silently dropped.

## True odd exchange and sufficient signs

Let \(A(\mu)=K_{00}K_{11}=\sum a_j\mu^j\), \(B(\mu)=K_{01}K_{10}=\sum b_j\mu^j\); \(\ell_\partial=\log A/B\). The pair label laws \(P_A^\mu(j)=a_j\mu^j/A\), \(P_B^\mu(j)=b_j\mu^j/B\) convolve the true two diagonal/crossed native seam rows respectively, using independent bookkeeping samples only within the indicated actual product. Then
\[
 \mu\ell_\partial'(\mu)=E_{P_A^\mu}j-E_{P_B^\mu}j
 =\frac{\sum_{j>k}(j-k)(a_j b_k-a_k b_j)\mu^{j+k}}{A(\mu)B(\mu)} .
\]
This is a genuine **odd label exchange \(j\leftrightarrow k\)**, not swapping 01 and 10 while claiming the even central contrast changes sign. Ordered coefficient likelihood ratio \(a_j b_k\ge a_k b_j\) for all \(j>k\) suffices for nonnegative derivative, so the known negative heavy-endpoint contrast then only gets more negative as mass decreases. One may instead prove one-sided stochastic order of the actual pair-count laws, or only a normalized one-sided mean bound; a directed quantile coupling cost \(E[(K_B-K_A)_+]\) controls the possible negative derivative exactly. No such order follows just from positive coefficients, reflection, AP, or gauge symmetries: arbitrary positive polynomials with \(K_{00}=K_{11}\), \(K_{01}=K_{10}\), equal value at 1 can make either sign for the ratio derivative. Even in actual holonomy examples a pure temporal phase is gauge-removable in the open half; integrating the seam then makes all affected kernels identical by the exact Haar change of variables even though pinned spectra vary strongly. That example is exact cancellation, not evidence of a general odd native sign.

For a numerical or analytic finite-grid certificate, on each interval \([\mu_i,\mu_{i+1}]\) one has \(\mu\ell_\partial'(\mu)\ge E_{P_A^{\mu_i}}K-E_{P_B^{\mu_{i+1}}}K\) using the exact monotonicity of each individual expectation (\(\operatorname{Var}K\ge0\)). Hence lower integrated bounds can use interval length in \(\log\mu\) and certified true row count expectations at endpoints, with no differentiation of approximate seam samples. To avoid an artificial divergent floor at \(\mu=0\) use the constant coefficient identity below.

## Actual massless hole probability and finite-pressure certificate

For any \(M>0\), \(K_{ij}(0)/K_{ij}(M)=\Pr_{M,ij}(K=0)\), including the possibility K=0 impossible on topologically nonzero samples. Therefore if the genuine massless entries are positive,
\[
 \ell_\partial(0)-\ell_\partial(M)=
 \log\frac{\Pr_{P_A^M}(K=0)}{\Pr_{P_B^M}(K=0)}.
\]
This reformulates the divergence-sensitive mass transport as an actual ratio of two zero-insertion hole pressures; the high bulk factors must cancel in that ratio, not within each separate pressure. Positive-coefficient polynomial alone makes neither hole probability large nor their relative ratio favorable.

For \(0<\mu<M\), if r is any known lower bound on the first positive degree, coefficients give the exact a posteriori true constant coefficient bracket
\[
 \left[\frac{K_{ij}(\mu)-(\mu/M)^r K_{ij}(M)}{1-(\mu/M)^r}\right]_+
 \le K_{ij}(0)\le K_{ij}(\mu).
\]
Use r=1 in general. Taking r=2 requires independent proof excluding odd positive degrees on the integrated row; do not assume such an adjoint index multiplicity. This can certify a literal zero-mass sign from two certified positive-mass pressure evaluations on each native row if the resulting intervals separate, without relying on formal extrapolation or a changed ensemble. It does not itself provide those pressure values or prove actual monotonic contrast in arbitrary rough time-dependent rows. All geometric and low soft-sign barriers in B02 remain as previously scoped.