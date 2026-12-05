# Native twist obstruction forces a macroscopic normalized-overlap phase tail

Work in the original admitted massless adjoint-overlap AP law, on a configuration with an invertible physical \(D\) and nonzero actual scalar-twist Chern number. The [local Chern theorem](B085_PHYSICAL_PROBABILITY_LOCAL_TWIST_CHERN_SOFT_BAND.md) gives such configurations with probability \(1-\exp[-cN^4\log\beta]\). We use the auxiliary twisted family only as a proof; all matrix observables below are evaluated at the original, untwisted AP field.

Write \(U=D(D^\dagger D)^{-1/2}\) for the **polar phase of the physical overlap**, not the Wilson-donor polar operator. One has \(U P_0=Q U\), where \(P_0=(1-\operatorname{sgn}H_0)/2\) is an exact modified chirality projector and \(Q\) the corresponding opposite fixed-chirality projection. This follows from the exact GW intertwinement and the fact that \(D^\dagger D\) commutes with \(P_0\). \(U\) is exactly unitary and gauge covariant, even when \(D^{-1}\) is extremely large. Define long blocks by the literal torus principal displacement \(\|d(x,y)\|_\infty\ge N/4\). Then
\[
 \boxed{\|U_{\rm long}\|_{\mathrm{HS}}\ge c>0}
\]
on every such sufficiently large configuration; no lower bound on the least singular value of \(D\) is required.

## Proof: exact short products and compatible chiral gluing

For \(A\) a matrix let \(({\cal T}_\theta A)_{xy}=e^{i\theta\cdot d(x,y)/N}A_{xy}\). This is smooth in \(\theta\), preserves Hilbert–Schmidt norm, and has the correct large scalar gauge gluing since \(d(x,y)\equiv x-y\bmod N\), even at principal ties. On strict short blocks \(\|d\|_\infty<N/4\) it preserves adjoints; for the product of two such matrices it is exactly multiplicative by unique lifted displacement addition. The strict inequalities are needed. It is not a multiplier estimate in operator norm on all matrices.

Put \(\delta=\|U_{\rm long}\|_{\mathrm{HS}}\), \(U_{\rm short}=U-U_{\rm long}\), \(B_\theta={\cal T}_\theta U\). Then
\[
 \|({\cal T}_\theta U_{\rm short})({\cal T}_\theta U_{\rm short})^\dagger-I\|
 \le\|U_{\rm short}U_{\rm short}^\dagger-I\|_{\mathrm{HS}}
 \le (2+\delta)\delta .
\]
The first identity uses exact multiplication on the short pair and \({\cal T}_\theta I=I\); the second follows by expanding against the actual unitary \(U\). Adding the transformed long blocks, which have HS norm \(\delta\), gives \(\|B_\theta B_\theta^\dagger-I\|\le C\delta\) for \(\delta\le1\), uniformly. No estimate of \(\|{\cal T}_\theta\|_{\rm op\to op}\) is needed.

Let \(P_\theta^{(M)}\) be the actual gapped Wilson-sign polynomial approximant of hopping range \(<N/8\), degree proportional to \(N\), so \(P_\theta^{(M)}={\cal T}_\theta P_0^{(M)}\) on the entire original field and \(\|P_\theta-P_\theta^{(M)}\|\le Ce^{-cN}\). (Finite path phases include the original AP edges; they are not changed.) Products of \(U_{\rm short}\) and \(P_0^{(M)}\) have exact principal-lift multiplication, and \(Q\) is onsite. The exact untwisted intertwining permits
\[
 \|U_{\rm short}P_0^{(M)}-Q U_{\rm short}\|_{\rm HS}
 \le C\delta+C N^2e^{-cN}.
\]
Apply the HS isometry, add the small projector error and the \(\delta\) long term to obtain
\(\|B_\theta P_\theta-Q B_\theta\|\le C\delta+CN^2e^{-cN}\). The projected matrix
\(Q B_\theta P_\theta+(I-Q)B_\theta(I-P_\theta)\) is an exact intertwiner with the correct large-gauge gluing. It would be uniformly invertible if \(\delta\) were smaller than an absolute constant, by the approximate-unitary estimate and norm control of the discarded blocks. It would identify the nonflat chiral bundle with the fixed-chirality flat one, contradiction. This proves the bound.

## Remove a uniformly local regularized phase; retain only the original soft-filtered phase

For \(s>0\) let \(U_s=D(D^\dagger D+s^2)^{-1/2}\). If \(s=A\log N/N\) with \(A\) a sufficiently large fixed constant, then
\[
 \|(U_s)_{\rm long}\|_{\rm HS}
 \le C N^2(1+|\log s|)e^{-c sN}=o(1).
\]
One can prove this with the Hermitian dilation \(M=\left(\begin{smallmatrix}0&D\\D^\dagger&0\end{smallmatrix}\right)\). The pinned Wilson donor gap implies uniform exponential locality of \(D\) by its sign-polynomial hopping approximation; all shell row/column sums with a smaller exponential exponent are bounded. At any site \(y\) conjugate \(M\) by the real weight \(e^{\alpha\,\operatorname{dist}(x,y)}\), identical on the two dilation components. By the triangle inequality for the native torus graph distance and the row/column exponential bound, its operator perturbation is \(\le C\alpha\). Choose \(\alpha=c_0s\) so this is \(\le s/2\). For \(u=\sqrt{s^2+t^2}\ge s\), the weighted resolvents \((M\pm iu)^{-1}\) have norm \(\le2/u\) by the Neumann resolvent identity. In the integral
\[
 M(M^2+s^2)^{-1/2}
   =\frac2\pi\int_0^\infty M(M^2+s^2+t^2)^{-1}\,dt
\]
the weighted integrand is \(O(1/u)\) for bounded \(u\), from the average of the two resolvents. For large \(u\) it is \(O(u^{-2})\) by the product resolvents with bounded weighted \(M\) in the numerator. Thus the weighted phase has a uniform \(C(1+|\log s|)\) norm bound. Each long column costs \(e^{-\alpha N/4}\), and summing the \(O(N^4)\) columns in squared norm yields the displayed estimate.

It follows that the original spectral matrix
\[
 U-U_s
 = U\left(I-\frac{|D|}{\sqrt{|D|^2+s^2}}\right)
\]
has a macroscopic HS tail \(\ge c/2\) on the high-probability Chern event and an ambient squared expectation \(\ge c^2(1-o(1))/4\) in original physical units. The weight is bounded by \(s^2/(2\sigma^2)\) above the soft scale, so this is a smooth, not sharp, soft filter at \(O(\log N/N)\). The observable is gauge invariant after taking the HS norm, equivalently after parallel transporting color on any fixed physical path and then taking the same norm. This removes the exponential inverse-conditioning exception for a **bounded polar-phase observable only**. It does not turn the lower bound into a signed linear Ward residue, a bare-resolvent bound, local kinetic normalization, or a new point.

The proof is independently scoped. The companion exact replay tests strict short cocycles, AP-compatible principal large-gauge gluing and the product perturbation expansion (1,229,780 checks including deliberate invalid-cocycle controls); it does not sample the interacting gauge measure.
