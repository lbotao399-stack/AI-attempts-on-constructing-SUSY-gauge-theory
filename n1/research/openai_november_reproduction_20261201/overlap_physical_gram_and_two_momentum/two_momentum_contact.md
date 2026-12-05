# A two-momentum native curvature normalization that cancels the additive contact

This avoids the unbounded bare contact subtraction in the previous same-history hard curvature reader. It keeps the actual hard map, compact gauge law, lift, and original path transporters. It has exact algebraic cancellation and a uniform Gaussian benchmark; no assertion is made that the resulting actual finite-coupling ratio already restores the continuum observable.

Select one coordinate momentum line \(q=q_\nu e_\nu\), with the genuinely elementary oriented coarse plaquette curvature \(F_{\nu\mu}=(U_{\nu\mu}-U_{\nu\mu}^\dagger)/2\), \(\mu\ne\nu\), in the actual hard reader. This is not the separate four-leaf Ward clover. A four-leaf clover has a corresponding tree \(\cos^2(q_\nu/2)\) factor in this channel. If using that different reader the known tree factor must be divided out or included in the two-probe weights; the unadjusted weights below would not cancel a contact multiplied by it. On a coarse period \(M\), fix two distinct nonzero integer-compatible momenta \(q_1,q_2\) along that line, at the same \(N,L\) and the same physical running law. Let \(\mathcal C(q)\) be the actual real normalized compact bilocal curvature reading, with the same shortest native paths, sources and same-history weighting at both momenta (apply the same connector normalization convention to both if used). Write \(\lambda_i=2-2\cos q_i\), with \(\lambda_1\ne\lambda_2\). Define the gauge-invariant linear two-probe reader
\[
 \mathsf R(q_1,q_2)=
 \frac{\lambda_2\mathcal C(q_1)-\lambda_1\mathcal C(q_2)}
      {\lambda_2-\lambda_1}.
\]
It cancels **exactly** every additive scalar contribution of the form \(\lambda(q)\mathsf K\), even if \(\mathsf K\) depends on the actual coarse configuration, cutoff, and all other source tags, provided the exact same \(\mathsf K\) multiplies the two readings. In particular, it cancels the declared growing \(K_L\) contact algebraically without ever subtracting a large bare number from a bounded compact observable. It preserves constants (unit canonical curvature signal). This is an original linear combination of true observables, not abstract refitting of raw \(\mathcal C\), wavefunction coercion, or a replacement of their measures. Any same-history \(q\)-dependent additional contact remains and must be included if it is not in this exact common range.

For the actual hard-map tree coefficient on this coordinate line the complete cyclic \(r_\nu\) sum gives exactly
\[
  \mathcal C_\mathrm{tree}(q)
  =1+\lambda(q)\sum_{n\in\mathbb Z}k_L(n)e^{inq},
  \quad k_L(0)\asymp L,\quad |k_L(n)|\le C e^{-c|n|}\ (n\ne0).
\]
This expression includes thermal periodization when read at the allowed finite \(q\)'s. The bound on nonzero \(n\) follows from the exact periodic transfer summation for the two transverse alias indices, independent of growing \(L,M\). The two-probe tree result is
\[
 \mathsf R_\mathrm{tree}
   =1+\lambda_1\lambda_2
       \frac{\sum_{n\ne0}k_L(n)(e^{inq_1}-e^{inq_2})}{\lambda_2-\lambda_1}.
\]
Since \(k_L(-n)=k_L(n)\) and \(\cos(nq)=T_n(1-\lambda(q)/2)\), the exact uniform derivative inequality \(|T_n'(x)|\le n^2\) for \(x\in[-1,1]\) gives
\(
 |\mathsf R_\mathrm{tree}-1|\le C\lambda_1\lambda_2
\)
uniformly in \(L,M\), including the scaling bands in which the uncompensated contact itself exceeds the bounded actual reader. For fixed physical integers \(1\le\ell_1<\ell_2\) and \(q_i=2\pi\ell_i/M\), the two signed coefficients multiplying the original observables stay uniformly bounded as \(M\to\infty\), and the tree error is \(O(M^{-4})\). The same remainder estimate uses discrete aliases via the displayed infinite-time images, so no large-volume approximation was used to remove the contact. Higher divided differences could cancel successive finite range local analytical symbols, but adding more exact signatures requires their actual locality and scale identification.

The deterministic saturation counterexample for the single-reader additive subtraction does **not** force \(\mathsf R\) to diverge: cancellation is inside the chosen physical reader. Conversely it supplies no positive lower bound for \(\mathsf R\), and a common nonlocal perimeter effect or distinct frequency-dependent contact cannot be inferred to cancel. The point now is to estimate the actual two-momentum comparison at fixed physical momenta along the true compact law, preserving the original physical source normalization; no scoring claim.


## Strict sign of the inverse-log coefficient for every odd coordinate mode

The existing actual toron analysis expresses the continuum limit of the fixed-cutoff inverse-log coefficient on the native coordinate curvature as the integral against a positive regular-flat toron density, of the missing complementary-axis heat derivative. This kernel signs all *odd* integer momenta, not just the first cosine.

In the shortest interval \([-1/2,1/2]\), let \(u_\alpha(t,x)\) be the real even one-dimensional twisted heat kernel. Write
\[
 A_j(t,\alpha)=\int_{-1/2}^{1/2}\cos(2\pi jx)u_\alpha(t,x)\,dx,\qquad
 h_\alpha(t)=-2\partial_xu_\alpha(t,1/2).
\]
The independently checked native toron flux computation gives \(h_\alpha\ge0\) and \(A_0>0\); \(h_\alpha(t)>0\) for nonzero twist and \(t>0\). Twice integrating the ordinary heat equation by parts on the actual lifted shortest interval, the sine boundary term vanishes for every integer \(j\), and
\[
 \partial_t A_j=-(2\pi j)^2 A_j-(-1)^j h_\alpha(t),\qquad
 A_j(0+,\alpha)=1.
\]
The initial value follows from the centered Gaussian approximate identity, with the other periodized images exponentially small. For \(j\ge1\) odd this gives
\[
 A_j(t,\alpha)=e^{-(2\pi j)^2t}
  +\int_0^t e^{-(2\pi j)^2(t-s)}h_\alpha(s)\,ds>0 .
\]
Both terms are monotonically decreasing as \(j\) increases through odd integers, strictly for the first term at every \(t>0\); this avoids any invalid sine-sign argument for higher frequencies. In particular \(A_j\to0\) at each positive \(t\) as odd \(j\to\infty\), by pointwise convergence of the exponentials and finiteness of the heat boundary integral. Even values \(j\ge2\) have the opposite forcing and are not covered.

For \(F_{\nu\mu}\), \(\mu\ne\nu\), and physical coordinate momentum \(j e_\nu\), put \(B_\nu=A_j(t,\alpha_\nu)\) and \(B_i=A_0(t,\alpha_i)\) for \(i\ne\nu\). The same exact spatial two-curl heat factor gives the charged-plane coefficient minus its untwisted unit reference as
\[
 -\sum_{i\notin\{\nu,\mu\}}\int_0^\infty
       h_{\alpha_i}(t)\prod_{k\ne i}B_k(t)\,dt.
\]
Reason: the plane two-curl is the \(\nu,\mu\) part of the derivative of the full heat product, whose initial value is one and terminal value zero; its two omitted complementary derivatives have the displayed sign. Neutral colors cancel in the contrast. Together with the actual positive regular toron weight (integrable against this difference), this shows the continuum inverse-log coefficients \(\mathcal L_j\) obey
\[
 \mathcal L_1<\mathcal L_3<\mathcal L_5<\cdots<0,\qquad
 \lim_{j\to\infty,\ j\ {\rm odd}}\mathcal L_j=0 .
\]
Strictness comes from the open set on which at least one complementary twist is nonzero. The last limit follows by domination by the finite positive \(j=1\) integral. The same transverse reflection symmetry makes the coefficient scalar on the three-dimensional physical transverse subspace for these coordinate momenta.

For two distinct odd \(j_1<j_2\), the physical two-reader finite-part normalization above has negative continuum coefficient
\[
 \frac{j_2^2\mathcal L_{j_1}-j_1^2\mathcal L_{j_2}}{j_2^2-j_1^2}
    < \mathcal L_{j_1} <0 .
\]
This differs from the additive contact: the \(\lambda(q)\mathsf K\) nuisance cancels exactly, but the regular toron contribution does not. Along the earlier actual coefficient convergence window \(M=N/L\gg\log N\), the lattice two-probe inverse-log coefficient tends to this strictly negative number (for each fixed odd pair). This is still an ordered-genuine-coefficient theorem; it does **not** assert the sign of the full physical running-coupling curvature, an interacting continuum value, or a score.
