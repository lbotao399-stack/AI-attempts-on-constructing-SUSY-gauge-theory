# A supported, globally covariant cubic with bounded electric marks

The flat Coulomb derivative cost of order one is compatible with a globally defined dressing, with a uniform operator upper bound even on rough links. A screened covariant Green function supplies an explicit construction. This controls the mark squares separately, not the physical transfer gap.

Let \(\Omega\) be the whole spatial torus or a coordinate box of side \(\ell\asymp N\) in a single time slice with free (graph Neumann) edges. Set \(V=|\Omega|\), \(\mu=\ell^{-1}\), with \(\ell=N\) for the torus. On real, adjoint three-color site sections use oriented edge difference \(D_U f(e)=f(x)-R_e f(y)\), where \(R_e=\operatorname{Ad}_{U_e}\) transports from \(y\) to \(x\). Put \(L_U=D_U^*D_U\), \(G_U=(\mu^2+L_U)^{-1}\). Write \(E_r:\mathbb R^3\longrightarrow\ell^2(\Omega;\mathbb R^3)\) for the site inclusion. For one fixed real canonical Majorana spin row define
\[
 b_r=\sqrt V\,\mu^2 G_UE_r,\qquad
 \Gamma_{r,a}=\sum_{x,b}(b_r)_{xb,a}\gamma_{x,b},\qquad
 W_r={i\over6}\sum_{a,b,c}\epsilon_{abc}\Gamma_{r,a}\Gamma_{r,b}\Gamma_{r,c},
 \qquad W={1\over V}\sum_{r\in\Omega}W_r .
\]
The propagator is real, smooth on all gauge links and gauge-equivariant. Under a site gauge transformation the three \(\Gamma\)'s rotate together at their root (the transported rows use the transpose of the resolvent blocks displayed in \(b_r\)). Therefore the antisymmetrized cubic is gauge invariant, odd and self-adjoint; it gives a bounded supported canonical mark on the native Gauss Hilbert space. No orthogonality of the rows at rough links is needed. We do not assert it is unitary.

## Deterministic electric derivative estimate

Write \(G_0\) for the scalar Green function on the same graph. The continuous-time graph heat expansion (unit-rate jumps, diagonal holding at vertex degree) gives \(\|e^{-tL_U}(x,y)\|\le e^{-tL_0}(x,y)\): each path carries an orthogonal color transporter. Integration gives the block resolvent bound. Consequently
\[
 \sup_x\|G_U E_x\|_{\mathrm{HS}}^2
   \le 3\sup_x(G_0^2)_{xx}\le C\ell,\qquad
 \operatorname{Tr}G_U\le 3\operatorname{Tr}G_0\le C V.
\]
For the torus these follow directly from the Fourier eigenvalues and constant modulus of eigenvectors. For a box, the normalized tensor-product Neumann cosines are bounded by \(C/\sqrt V\) and eigenvalues are comparable to \(\ell^{-2}|k|^2\), including the zero mode after adding \(\mu^2\). Counting shells \(|k|\asymp j\) gives
\[
 V^{-1}\operatorname{Tr}G_0=O(1),\qquad
 \sup_x(G_0^2)_{xx}\ \le\
 C V^{-1}\ell^4\sum_{j\ge0}{(j+1)^2\over(1+j^2)^2}
 =O(\ell).
\]
In particular the CAR gives \(\max_{r,a}\|\Gamma_{r,a}\|\le C\), and hence \(\|W\|\le C\).

Let \(\partial_{e,j}\) be the native left-invariant derivative for one edge and adjoint axis \(j\). The link derivative of \(D_U\) has just the edge row \(e\) and a single endpoint column \(y\) with uniformly bounded block. Write \(E_e\) for the corresponding edge inclusion. Abbreviating \(G=G_U,D=D_U\),
\[
 \partial_{e,j} b_r=-\sqrt V\,\mu^2
 \big[G(\partial_{e,j}D)^*DGE_r+
      GD^*(\partial_{e,j}D)GE_r\big].
\]
The sum of squared Hilbert–Schmidt norms of the bracket's first terms over \((e,j,r)\) is bounded by
\[
 C\sup_x\|G E_x\|_{\mathrm{HS}}^2\sum_{e,r}\|E_e^*DGE_r\|_{\mathrm{HS}}^2
 \ \le\ C\ell\,\operatorname{Tr}(GL_U G)\ \le\ C\ell V.
\]
The corresponding sum for the other terms is at most
\[
 C\sum_e\|GD^*E_e\|_{\mathrm{HS}}^2\sum_r\|E_y^*GE_r\|_{\mathrm{HS}}^2
 \ \le\ C\ell\,\operatorname{Tr}(GL_U G)\ \le\ C\ell V.
\]
Here \(\operatorname{Tr}(GL_U G)=\sum_\lambda\lambda/(\mu^2+\lambda)^2
\le\operatorname{Tr}G\); no lower bound on the nonnegative covariant spectrum is used. Thus
\[
 {1\over V}\sum_{r,e,j}\|\partial_{e,j} b_r\|_{\mathrm{HS}}^2
 \le C\,\mu^4\ell V\le C .
\]
The product derivative and the uniform row bound give
\(\|\partial_{e,j}W_r\|\le C\|\partial_{e,j} b_r\|_{\mathrm{HS}}\). Operator Jensen for the arithmetic root average, followed by the last bound, yields the pointwise form inequality
\[
 0\ \preceq\ \sum_{e,j}(\partial_{e,j}W)^2\ \preceq\ C I .
\]
The squared sum is gauge invariant and the bound restricts to the native Gauss space. Its expectation in the original signed AP normalization is therefore also bounded, using the positive canonical transfer state, not pointwise positivity of the Pfaffian. The external supporting box is optional and all other links are left untouched.

## Nonzero flat benchmark and remaining physical estimate

At \(U=1\) the constant-mode projection of each \(b_r\) is the constant section \(V^{-1/2}\) in its color. In the full flat free comparison, the constant mode is projected with overlap \(1\) on the whole torus and \(\sqrt{V/N^3}\) for any such box. At each root the three color row vectors are mutually orthogonal, and the zero-momentum triple amplitude of \(W_r\) is the same cube of this overlap, with a shared phase. Root averaging preserves it exactly. As for the tree benchmark, the vacuum-to-color-singlet zero-mode triple gives strictly positive physical-window mass at \(m=\nu/N\) in the flat canonical comparison, with gap \(3|\log(1+m)|\); this uses only the flat free bounded excitation partition and the global singlet projection, not an interacting Gauss lower.

The unscaled electric mark sum is now \(O(1)\) uniformly in rough fields, rather than the obligatory \(\Omega(N)\) of a deterministic diffuse single tree. This is **not** an \(O(1/N)\) transfer-gap estimate. On the original interacting history the wave amplitude can shrink (for example strong covariant spectral localization may leave little coherent long-distance transport); \(W\) need not be unitary, its canonical time evolution includes gluino and magnetic terms, and the covariant resolvent bound is only an upper estimate. The remaining task is a physical positive-time lower, or meaningful control of the gauge and fermionic commutators at the original signed current scale. No continuum gate or score changes here.

## Root-pinned polar variant: exact contact and averaged electric bound

Combining the root-pin idea with the screened kernel also avoids loss of
operator norm on rough links. Fix \(0<\theta<1\), let
\(A_r=\sqrt{\theta}E_r+\sqrt{1-\theta}\,b_r\), and replace the rows
in \(W_r\) by the columns of \(Q_r=A_r(A_r^*A_r)^{-1/2}\).
The root block
\[
 E_r^*A_r=\sqrt{\theta}I+
 \sqrt{1-\theta}\sqrt V\,\mu^2 E_r^*G_UE_r
 \succeq\sqrt{\theta}I
\]
is symmetric positive at **every** field. Thus \(A_r^*A_r\succeq\theta I\),
uniformly in \(N,r,U\), and \(\|A_r\|\le C_\theta\). By covariance
of the polar normalization the new \(Q_r\) transforms exactly as
\(b_r\). Each individual polar cubic \(W_r^{\rm pol}\) now has
three orthonormal Majorana rows, so is a self-adjoint odd **unitary**
on the original Gauss Hilbert space.

The polar derivative is uniformly bounded in Hilbert–Schmidt norm.
Indeed, applying the differentiated resolvent formula to
\(M^{-1/2}=\pi^{-1}\int_0^\infty t^{-1/2}(M+t)^{-1}\,dt\) for
\(M=A_r^*A_r\) bounds \(\|\partial M^{-1/2}\|_{\rm HS}\) by
\(C_\theta\|\partial M\|_{\rm HS}\). The product rule and the upper
bound on \(\|A_r\|\) bound \(\|\partial Q_r\|_{\rm HS}\) by
\(C_\theta\|\partial b_r\|_{\rm HS}\).
The previous deterministic estimate consequently gives
\[
 {1\over V}\sum_{r,e,j}(\partial_{e,j}W_r^{\rm pol})^2
 \preceq C_\theta I .
\]
This is an arithmetic mean of the **individual squared** electric
marks, not merely the square of their mean. For the original
normalized AP transfer state it shows existence of at least one
deterministic \(r_N\) in the supported box whose sum of expected
electric mark squares is bounded uniformly. On the whole torus any
fixed root has that expectation bound when the state is spatially
translation invariant, since all roots are equal by translations.
Either way the exact same-slice contact is one in every state.
We do not replace the actual physical state by an ensemble of root
fields or take a signed-measure Jensen step.

At flat links, all three columns have the same scalar spatial profile
times the color unit vector, and the polar factor divides that profile
by its scalar norm, which is bounded above and below uniformly.
Its global constant-mode overlap is at least
\(c_\theta\sqrt{V/N^3}\): the screened summand supplies this
nonnegative overlap, and the pin summand has the same sign.
The earlier flat triple lower thus holds for all roots, including
the chosen \(r_N\). The pointwise contact identity still does not
prevent spectral mass from escaping the finite physical energy range
of the interacting transfer. A derivative-square bound controls
one additive electric commutator term, not the original signed
physical-time overlap or the magnetic and fermionic evolution.
