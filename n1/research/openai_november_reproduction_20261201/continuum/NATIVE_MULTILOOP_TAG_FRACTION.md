# Multi-loop bad-tag volume improves the native covariant screening scale

The signed AP exclusion of the one-slice adjoint diffusion window can be
strengthened with more private loop pivots per site, without assuming
any higher kinetic moments or independence in the physical state.
The improvement comes from the Haar volume of the local geometric
failure set, not multiplying conditional physical probabilities.

Use the exact original kinetic-centered state, the same mass cap, and
the averaged fractional Casimir bound (1) of
NATIVE_AP_EXCLUDES_DIFFUSIVE_ADJOINT_WINDOW.md. Fix an integer \(m\ge2\)
independent of \(N\). At each tagged site \(x\), take \(m\) bounded-length
based loops, each containing its own private edge exactly once and none
of the other private edges. For example take a positive \(3\)-axis trunk
of length \(m\), place a \(12\)-plaquette at each distal trunk vertex, and
use one private distal plaquette side and the trunk as the return path.
These \(m\) loops based at \(x\) have bounded overlap when translated
over the torus. On a specified fixed-fraction box all sites a fixed
distance from its boundary admit the same test. Constants may depend
on \(m\), while \(m\) is not growing with \(N\).

Write \(H_j\) for the adjoint transported holonomies and
\(a_j=\sin^2\theta_j\) for their fundamental angles. The bad tag is
\(\lambda_{\min}\sum_j(1-H_j)^*(1-H_j)<\tau\) with \(0<\tau\le1\).
For fixed spectator links the loop holonomies vary independently
with Haar volume in the \(m\) private pivots. The bad event implies
failure of every two-loop tag at threshold \(\tau\). Partition
according to an index \(j_*\) of largest \(a_j\). For any other
index \(j\), the two-loop failure implies
\[
  4a_j (1-|n_j\cdot n_{j_*}|)<\tau ,
\]
where the \(n_j\)'s are the color axes. Conditional on the
distinguished holonomy, the independent Haar probability of this
necessary condition for another loop is at most
\(\mathbb E\min\{1,\tau/(4a_j)\}\le\tau/2\).
To obtain an upper bound discard the restrictions \(a_j\le a_{j_*}\)
**after** using them to obtain the necessary inequality; do not
condition or divide by those restrictions. Summing over \(j_*\)
therefore shows the uniform Haar bad-set volume bound
\(m(\tau/2)^{m-1}\). The inequality remains valid at measure-zero
ties or vanishing angles by the limiting volume convention.

On the \(3m\)-dimensional compact pivot group the scalar
\(H^{1/2}\) embedding gives \(L^{6m/(3m-1)}\).
The same positive fractional Green-kernel argument applies to
vector-valued physical sections as in the earlier two-loop proof.
By Hölder the Haar volume enters to power \(1/(3m)\).
Thus using the original averaged first fractional Casimir, not a
product of kinetic moments, gives
\[
 \omega(\mathcal B_m(\tau))
 \le C_m (1+\beta)\tau^{\gamma_m}+O_m(N^{-1}),
 \qquad \gamma_m={m-1\over3m},
\]
for the bad site fraction (including the excluded fixed boundary).
The inequality
\((1+\sum_{e\in S}C_e)^{1/2}\preceq\sum_{e\in S}(1+C_e)^{1/2}\)
on commuting distinct links is the only needed group estimate.
The thermal average is in the native positive Gauss/AP state with
its original partition. No signed-history conditioning step is used.

A good multi-loop tag obeys the same covariant transport energy
inequality at its base site with a constant depending only on \(m\).
Consequently the previous uniform heat eigenfunction delocalization
argument gives
\[
 \omega({\bf1}_{\lambda_{\min}(L_U)\le A/N^2})
 \le C_m(1+A^{3/2})[(1+\beta)\tau^{\gamma_m}+N^{-1}]
 \quad\text{whenever }A/N^2<c_m\tau .
\]
For a concrete choice take \(m=7\), \(A=N^{1/4}\),
\(\tau=N^{-12/7}\) and \(\beta=4\log N\).
Then \(A/N^2=N^{-7/4}=o(\tau)\) and the probability is
\(O((1+\log N)N^{-45/392})\); the \(N^{-1}\) boundary term is
smaller. In particular the squared original thermal difference
between the once-screened polar cubic and its local root pin is
\[
 O\big(N^{-1/8}+(1+\log N)N^{-45/392}\big).
\]
Here the \(N^{-1/8}\) uses the uniform high-end Gram tail at
\(A=N^{1/4}\) and the pin's deterministic Gram floor, and the
second term is the native probability of the complementary event.
Each fixed higher screened power improves the first term only.

This does not control probabilities with a volume-dependent number
of private pivots, the physical odd time-transfer spectrum, or the
signed Ward numerator. It confirms that simply making the scalar
adjoint screened source smoother cannot recover the lost fixed
low-energy Gram overlap. No score change.
