# Original-law spatial pin supplier from signed count and positive contact gain

This continues the confluent PV split at its actual deep soft window \(\sigma\le s\asymp\beta^{-1}\) using precisely \(M_\epsilon=D+W+\epsilon I\). Use a single normalized original positive anchored law \(P_\epsilon\) over actual fields, with the support, Wilson/collar weight, Pf orientation and \(\operatorname{Tr}W_-\) used by the corresponding original marked channel. No replacement by the pure Wilson law is used. Treat distinct original anchors separately. If disintegrating the actual law according to thinning, its exterior marginal must be the original one; collect a link average by uniform random offsets/selection independent of the original field. This is a volume average, not a per-exterior worst-case estimate.

## Frame rather than a separate estimate at every propagated pin

Let \(P_R(u),P_L(u)\) be the true right/left singular projectors \(1_{(0,u]}(|M_\epsilon|),1_{(0,u]}(|M_\epsilon^\dagger|)\), and \(n(u)\) their common rank. For the left pin, suppose \(T_\ell=X_\ell X_\ell^\dagger\) satisfies \(\operatorname{Tr}T_\ell\le a_1\) and \(\sum_\ell T_\ell\preceq a_2I\), pointwise, with constants uniform in cutoff. Then \(c_\ell(u)=\operatorname{Tr}P_L(u)T_\ell\) is between 0 and \(a_1\), and
\[
 \frac1V\sum_\ell c_\ell(u)^2
 \le a_1a_2 \frac{n(u)}V.
\]
Same for \(Y_\ell^\dagger Y_\ell\) on the right. For the exact admitted overlap sign-resolvent maps \(X_\ell=\gamma_5R_t P_\ell\), \(Y_\ell=P_\ell R_t\), these frame statements follow from each genuine \(P_\ell\) having bounded rank, \(\sum_\ell P_\ell\preceq C I\), and the Wilson kernel gap controlling the actual \(\|R_t\|\) with its usual resolvent-parameter decay. The interval of the gap is for the Wilson kernel, not for \(M_\epsilon\). For a non-projection localized map, use the corresponding \(P_\ell P_\ell^\dagger\) and its actual frame estimate.

Write \(e(u)=\mathbb E_{P_\epsilon}n(u)/V\). Then the joint spatial/physical \(L^2\) pin count is at most \(C\sqrt{e(u)}\), up to the true sign-resolvent coefficient. Minkowski on the joint space and Cauchy across left/right pins as in the balanced SVD estimate are valid. In particular \(e(u)\lesssim u^4\) would give an averaged \(O(u^2)\) local count, without any pointwise pin delocalization. With independent uniform offset/selection one recovers exactly the normalized spatial average; for a deterministic sparse selected set, division by its own cardinality would instead cost the spatial density and must not be substituted.

## Accretive contact uses the same law and gains a power

Since \(\Re M_\epsilon=D^\dagger D+W+\epsilon I\) and \(D\) is normal, a right singular vector subspace satisfies \(P_R(W+\epsilon I)P_R\preceq u P_R\) and \(P_RD^\dagger D P_R\preceq uP_R\): use the bound \(|\langle x,M_\epsilon x\rangle|\le u\|x\|^2\) on that subspace. On the left use \(M_\epsilon^\dagger\), with the identical Hermitian part. Consequently if an actual pin is \(X_\ell=(W+\epsilon I)^{1/2}F_\ell\), and \(F_\ell\) has bounded trace/frame as above, then \(\| (W+\epsilon I)^{1/2}P_L\|^2\le u\), and by swapping Hilbert–Schmidt factors each \(c_\ell\le u \operatorname{Tr}F_\ell F_\ell^\dagger\). Also \(\sum_\ell c_\ell\le C\operatorname{Tr} P_L(W+\epsilon I)\le Cu n(u)\). Thus joint \(L^2\) contact counts are at most \(C u\sqrt{e(u)}\); the same argument works with energy-root factors \(D\) or \(D^\dagger\), according to the handedness of the pin. The \(W\) term has this gain only if the literal source insertion has the stated factorization with bounded middle factor. No such claim is made for all \(\dot W\), or for the sign-link derivative.

## Genuine signed curvature at running spectral scale

Let \(a\) be an operator bound for \(W+\epsilon I\). On the right,
\(\|(W+\epsilon I)P_R\|\le\sqrt{au}\) by the preceding quadratic form and \( (W+\epsilon I)^2\preceq a(W+\epsilon I)\).
Therefore \(\|DP_R\|\le u+\sqrt{au}\), and \(\|D^\dagger P_L\|\le u+\sqrt{au}\) on the left. The latter bounds the same \(D^\dagger D\) form by normality. This is stronger below the contact scale than \(\|DP_R\|\le u+a\); it vanishes as \(u\downarrow0\).

Use the exact canonical \(L=D(I+|M_{\rm Wilson}|)D^\dagger-J^\dagger(G_++C)J\), with \(G_+\succeq0\), and the native AP covariant heat count. With \(P=P_R(u)\) or \(P_L(u)\) and \(X(u)=-\operatorname{Tr} CJ P J^\dagger\), Ky Fan gives \(c n(u)^{3/2}/b^2\le [C/b^2+C(u^2+au)]n(u)+X(u)\), where the lattice side \(b\) has \(V\asymp b^4\). Average with \(P_\epsilon\) before taking a positive part and use Jensen:
\[
 e(u)\le C\left[V^{-1}+(u^2+au)^2+
       \left(\frac{\mathbb E_{P_\epsilon}X(u)}V\right)_+^{2/3}\right].
\]
No scalar plaquette mask or unmarked gauge law is used. On \(u_0\asymp b^{-1}\le u\le s\), if the literal contact has \(a=O(b^{-1})\), the condition \((\mathbb E_{P_\epsilon} X(u)/V)_+\lesssim u^6\) gives \(e(u)\lesssim u^4\). Otherwise retain the stated \(au\) term. The unshifted curvature object \(J\) still uses the original Wilson kernel, while \(P\) is the true shifted left or right singular projector. This proof does not assert the required physical signed condition.

## Zero-safe remaining supplier below the finite-size threshold

Never integrate the \(V^{-1}\) floor to zero. Above \(u_0\), integrate the joint \(O(u^2)\) count against \(d(1/u)\) plus the top edge at \(s\); this controls the balanced inverse-first pin in joint \(L^2\) by \(Cs\). Below \(u_0\), for the same native pin family use Cauchy on its nonnegative spectral weights \(w_{\ell j}\):
\[
 \frac1V\sum_\ell\left(\sum_{0<\sigma_j<u_0}\frac{w_{\ell j}}{\sigma_j}\right)^2
 \le \frac{a_1a_2}V\operatorname{Tr}\left[1_{(0,u_0)}(|M_\epsilon|)|M_\epsilon|^{-2}\right].
\]
This estimate uses the actual left/right frame and true positive law. A uniform \(\mathbb E_{P_\epsilon}\operatorname{Tr}[\cdots]/V\lesssim s^2\) suffices for the remaining balanced link-averaged deep derivative pressure \(O(s^2)\); neither this deep expectation nor the oriented anchor derivative is presently bounded. When the contact gain applies, the same Stieltjes argument can often use fewer counts for that contact term, but not for the sign link. No ambient gate or point credit.

Exact replay checks the projection/frame algebra and positive-source compression on integer Hadamard fixtures; its 24,180 assertions test the algebra, not the original gauge-integrated pressure.
