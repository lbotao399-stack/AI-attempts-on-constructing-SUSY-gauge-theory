# Original marked C15 tail and the quartet squared-mass pressure

Use the original AP adjoint overlap \(D\) and massless Pfaffian support, the actual residual \(E\), and unchanged nonnegative original exterior/slope weight \(B\). Put \(A=|D|\), fix \(0<\eta<1\), and let \(P_s\) be the full complex spectral projector of \(A\) for each distinct singular value \(s\) in \((0,\eta]\). Write \(w_s=\operatorname{Tr}_{\mathbb C}(E^*P_sE)\). Keep the original normalized vacuum \(d\mu=|\operatorname{Pf}(CD)|\,d\lambda/Z\).

For \(s\in(0,1)\), the GW circle pairs a nonreal eigenvalue with its conjugate by chirality; each is doubled by the real-adjoint quaternionic symmetry. Hence \(\operatorname{rank}_{\mathbb C}P_s=4n_s\) for an integer \(n_s\). Each complex quartet gives two skew-Takagi pairs, hence the actual massless modulus contributes \(s^2\) per quartet, not \(s\). Let \(p=|\operatorname{Pf}(CD)|\); the unit-circle endpoint contributes 1.

The polynomial diagnostic below changes only actual soft quartet factors. For every such \(s\), replace each of its \(n_s\) copies of \(s^2\) in \(p\) by
\[
 s^2+u(1-s^2)w_s/n_s,\qquad u\ge0 ,
\]
and denote the resulting undivided product by \(J_\eta(u,U)\). The averaged mark on each degenerate eigenspace makes the definition basis independent. This is an auxiliary observable built from the original squared overlap mass identity \(|D_m|^2=A^2+m^2(I-A^2)\), not an assertion that a mark-dependent spectral floor is a local lattice action. Hard factors, \(E\), \(B\) and \(Z\) stay unchanged.

Each coefficient is nonnegative. The first is exactly
\[
 \partial_uJ_\eta(0,U)
    =p\sum_{0<s\le\eta}(1-s^2)w_s/s^2 .
\]
The original residual tail uses \(w_s/s\), so
\[
 \mathbb E_\mu[B\operatorname{Tr}(E^*\mathbf1_{(0,\eta]}(A)A^{-1}E)]
 \le \frac{\eta}{1-\eta^2}\frac1Z\int B\,\partial_uJ_\eta(0,U)\,d\lambda
 \le \frac{\eta}{(1-\eta^2)uZ}\int B[J_\eta(u,U)-J_\eta(0,U)]\,d\lambda .
\]
The last two integrals are on the original positive-massless-Pf support. The first-coefficient expression is a sum of positive deleted-*quartet* products, with no inverse in its undivided form. A direct inequality with only a measured soft count or a per-field \(p^{-1}\) is not required. In particular a normalized marked pressure bound uniform as \(\eta\downarrow0\) would now give an explicit factor of \(\eta\) in the inverse tail. The argument applies to the genuine normalized conditional integrals with the same fixed exterior mark too.

There is no hidden inverse pole in the original first inverse moment at an accidental soft-quartet crossing for fixed cutoff. Indeed \(p/s=s\) times the intact product of the other quartets, so the contribution of any quartet tending to zero tends to zero when \(B\) and \(E\) are bounded there. If other positive eigenvalues remain, their contributions also vanish through the intact zero-quartet factor. The squared-mass coefficient need not vanish at that crossing; its deleted-quartet product can have a finite nonzero limit. This observation is for approached zeros of the positive support, does not assign new weight to protected-index sectors, and is not a volume-uniform estimate.

What remains is an upper bound on the integral of this actual marked soft-only pressure relative to the native \(Z\), or directly on its first coefficient. Hard homogeneous mass-pressure estimates do not supply it. This changes no original gate or score.
