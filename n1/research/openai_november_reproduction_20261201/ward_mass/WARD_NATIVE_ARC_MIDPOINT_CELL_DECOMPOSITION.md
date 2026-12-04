# Native AP Gram decomposition at arc midpoints

Let \(T\) be the positive original AP transfer on the physical gauge-invariant Hilbert space and \(Z=\operatorname{Tr}_{\rm phys}T^N\). Keep temporal holonomy Haar projection. Fix a native source and its exact coherent adjoint (including original parity and leaves) at two endpoints with \(N-t=2a,t=2b\). For \(N=6k,t=N/3\), both midpoints are integer times. Pick finite gauge-invariant spatial-slice POVMs \((P_i)_i,(Q_j)_j\) (positive multiplication operators summing to identity). They may encode any finite link-pattern partition modulo gauge at each single slice. Define the raw cell matrix by
\[
 G_{XY}^{ij}=\operatorname{Tr}_{\rm phys}
 [T^aP_iT^a O_X^\dagger T^bQ_jT^b O_Y]
 =\left\langle Q_j^{1/2}T^b O_X T^aP_i^{1/2},
              Q_j^{1/2}T^b O_Y T^aP_i^{1/2}\right\rangle_{\rm HS}.
\]
Each cell is PSD. More importantly, their sum is **exactly** the original unmasked raw matrix. No new masked ensemble serves as a substitute, and no nonpositive fixed-exterior cofactor has been represented as a Gram. For actual wave/mark conventions with an exact multi-slice coherent source block \(\mathcal O_X\), replace \(O_X\) with that block and retain its original accounted transfer steps, not a separate ad hoc pinning of the temporal leaves. If either arc is odd, its integer midpoint has unequal path lengths and plain slice multiplication is not a positive square. Leave that arc unconditioned or use the **auxiliary exact** spectral half-step decomposition, which is no longer pinning a physical midpoint slice. With odd \(N\) one arc is even, so a native single-slice decomposition is always available on that arc.

## Certified bad-cell tails with the original denominator

Let \(\rho=T^N/Z\) and \(p_P=\operatorname{Tr}_{\rm phys}(\rho P)\), \(p_Q=\operatorname{Tr}_{\rm phys}(\rho Q)\) for positive contraction effects \(P,Q\); these are actual one-slice probabilities for multiplication indicators (or weighted probabilities for general slice effects). For a quadratic form with combined field \(O=\sum_Y c_Y O_Y\), Hölder and a positive compression bound give
\[
 \frac{\|Q^{1/2}T^b O T^a P^{1/2}\|_2^2}{Z}
 \le \|O\|^2 p_Q^{2b/N}p_P^{2a/N}.
\]
Indeed, for \(\alpha=a/N>0\), the \(1/\alpha\) Schatten power of \(\rho^\alpha P^{1/2}\) equals
\[
 \operatorname{Tr}\left(P^{1/2}\rho^{2\alpha}P^{1/2}\right)^{1/(2\alpha)}
 \le\operatorname{Tr}\left(\rho P^{1/(2\alpha)}\right)
 \le p_P,
\]
by Araki–Lieb–Thirring for \(2\alpha\le1\) (or elementary compression Jensen for projections); same for \(Q^{1/2}\rho^{b/N}\). Then \(a/N+b/N=1/2\) gives Schatten Hölder. A zero exponent uses the operator norm. This proves the projected bad-good plus good-bad union bound
\[
 0\preceq G-G_{\rm good}
 \preceq \bigl(p_{P_{\rm bad}}^{2a/N}+p_{Q_{\rm bad}}^{2b/N}\bigr)\,\mathcal B
\]
in normalized trace units, for any deterministic norm majorant \(\|O(c)\|^2\le c^\dagger\mathcal Bc\); for example \(\mathcal B=(\sum_Y\|O_Y\|^2)I\). The union bound uses positive cell contributions, and can count bad-bad twice. Polarized entry errors can also be bounded by Gram Cauchy–Schwarz. Native \(t=N/3\) gives the characteristic two positive powers \(2/3\) and \(1/3\); no ratio of signed-to-phase-quenched partitions enters.

If a complete paired source block uses \(r\) original transfer steps **on each marked block** with \(2a+2b+2r=N\), replace \(\|O(c)\|\) by \(\|\mathcal O(c)\|_{N/r}/Z^{r/N}\). For a known exact product of bounded physical insertions and \(r\) powers of \(T\), Hölder bounds that factor by the product of those insertion norms. A general marked hop requires its own Schatten estimate, while the exact cell PSD decomposition holds whenever an exact bounded adjoint block representation with finite displayed Hilbert–Schmidt norm is available.

## Use and limits

This controls omitted **slice-event** cells when their actual probabilities are small enough at the original current scale. In particular, off-diagonal constraints in raw source geometry are useful only after the original partition and source norm are checked. It does not assert positivity of arbitrary exterior-conditioned paths, Markov independence of full AP histories, or that individual link cells satisfy a common absolute energy spectrum across clock shifts; ordinary multiplication effects need not commute with \(T\). If one wants an exact common-energy partition use a spectral resolution commuting with the original transfer, which then does not represent a local gauge condition. Physical nearest-clock interval data may still be separately enclosed via the exact cell decompositions and combined only after summing or controlling omitted raw contributions. No heavy Ward sign or score credit.
