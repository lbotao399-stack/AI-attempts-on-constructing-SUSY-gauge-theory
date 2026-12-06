# B08.5 native same-plane Ward layer: positive square and exact coherence defect

Use the literal source-dressed Ky Fan contraction with outer \(C_2^{\rm ctr}\), the exact scalar Wilson comparison \(A=\operatorname{Tr}_{\rm spin}|M|^2/4\) from B085_NATIVE_BIVECTOR_STIELTJES_INSERTION.md, and the exact two-curvature layer isolated in B085_NATIVE_BIVECTOR_PIVOT_CORRECTION_AND_STEIN_0642.md. \(A\) acts on the original color-site space. This is distinct from the terminal pivot. Write \(F=f(A)\), \(R_t=(A+t)^{-1}\), and \(f(A)=\int R_t\,d\mu(t)\) with the actual Stieltjes measure. The native scalar reader \(Q_s=\tfrac14\operatorname{Tr}_{\rm spin}Q_+\) is positive and left unchanged: spectral projection, physical deflation, AP history, and literal original source stay in it. A spin trace is taken here only because the two equal-plane blades are the same.

Use Hermitian unit blades \(\Gamma_p=i\gamma_\mu\gamma_\nu\) for \(p=(\mu,\nu)\). Write the actual equal-plane outer coefficient as \(H_p=H_p^\dagger\) and inner one as \(B_p=B_p^\dagger\), i.e. \(C_{2,p}^{\rm ctr}=\Gamma_p H_p\) and \(C_{2,p}=\Gamma_p B_p\). These Hermiticity statements follow from the shift commutators: \([d_\mu,d_\nu]\) is anti-Hermitian, and the outer centered commutator obtained by the oriented plaquette splitting keeps the same adjoint relation when its whole adjoint path is split together. Equivalently use the two full Hermitian plane contributions before taking the spin trace. We retain all color and AP transport phases inside these operators.

The sign in the signed Ky Fan curvature is \(-\operatorname{Tr} C_2^{\rm ctr}\,f(T)Qf(T)\). The extracted linear inner \(C_2\) brings a second minus from the resolvent formula, so the equal-plane contribution from the two sandwiches is exactly
\[
 4\int \operatorname{Tr} Q_s\{F Z_t R_t+R_t Z_t^\dagger F\}\,d\mu(t),
 \qquad Z_t=H_p R_t B_p . \tag{1}
\]
The braces here group the two summands, not an anticommutator. Cyclicity has only placed the full scalar reader \(Q_s\) on the left. All terms with extra inner \(C_2\), distinct-plane terms involving the intrinsic bivector, and other parity branches remain separate. At nontrivial generic exterior, (1) describes the aggregate equal-plane layer; it does not project onto shared-link pairs.

## Double/first coherence split

Put
\[
 W_t=(FR_t)^{1/2},\qquad
 G_t=\left(F(A+t)/(1+t)\right)^{1/2}.
\]
These are functions of \(A\), so \(W_tG_t=F/\sqrt{1+t}\) and \(W_tG_t^{-1}=\sqrt{1+t}\,R_t\). Denote \(Z_h=(Z_t+Z_t^\dagger)/2\), \(Z_a=(Z_t-Z_t^\dagger)/2\). Then the exact ordered identity is
\[
 FZ_t R_t+R_t Z_t^\dagger F =
 W_t\left(2Z_h+G_t^{-1}[G_t,[G_t,Z_h]]G_t^{-1}
               +G_t^{-1}[G_t^2,Z_a]G_t^{-1}\right)W_t. \tag{2}
\]
For the Hermitian term expand the double commutator and multiply on both sides by \(G_t^{-1}\). For the skew term \(G_t Z_aG_t^{-1}-G_t^{-1}Z_a G_t\) gives the indicated first commutator; it need not vanish. Thus the Hermitian sector loses **quadratic** coherence in the actual reader, whereas the ordered skew sector can lose linear coherence.

Transfer the commutators onto the full positive \(Q_s\) by cyclicity. All \(W_t,G_t\) factors commute with each other. Since the genuine \(A\) has uniform admitted spectrum \([\ell,U]\subset(0,\infty)\), the functions \(g_t(z)=[f(z)(z+t)/(1+t)]^{1/2}\) and \(g_t^2\) have uniformly bounded holomorphic branches on a single compact contour enclosing \([\ell,U]\) in the right half-plane, for all \(t\ge0\). Use the principal roots there: the factor \(f(z)\) has phase of magnitude \(<\pi/4\), while \(z+t\) has phase of magnitude \(<\pi/2\). The contour resolvent identity
\[
 [g_t(A),Q_s]=(2\pi i)^{-1}\oint g_t(z)(z-A)^{-1}[A,Q_s](z-A)^{-1} dz
\]
shows, by using it a second time on \([A,Q_s]\), that
\[
 \|[G_t,[G_t,Q_s]]\|_1\le C\|[A,[A,Q_s]]\|_1,\qquad
 \|[G_t^2,Q_s]\|_1\le C\|[A,Q_s]\|_1 .
\]
The norm bound \(\|W_tG_t^{-1}\|^2=(1+t)\|R_t\|^2\le C/(\ell+t)\) and \(\|Z_h\|,\|Z_a\|\le \|H_p\|\|B_p\|/(\ell+t)\) make the defect bounds integrable against the actual \(\mu\), since \(\int(\ell+t)^{-1}d\mu(t)=f(\ell)\). Consequently the difference between (1) and its leading \(8\int\operatorname{Tr}(Q_sW_t Z_h W_t)d\mu(t)\) has trace-modulus upper bound
\[
 C\|H_p\|\|B_p\|\,\|[A,[A,Q_s]]\|_1+
 C \int \frac{\|Z_a(t)\|}{\ell+t}\,d\mu(t)\,\|[A,Q_s]\|_1. \tag{3}
\]
This is uniform in the native cutoff and keeps the original source. In particular, for any real \(a\), positivity gives the exact available fallback
\[
 \|[A,[A,Q_s]]\|_1\le
 2\sqrt{\operatorname{Tr}Q_s}\sqrt{\operatorname{Tr}\big(Q_s(A-a)^4\big)}
 +2\operatorname{Tr}\big(Q_s(A-a)^2\big),
\]
by the two exterior \((A-a)^2\) factors and the positive middle \((A-a)Q_s(A-a)\). It is a source-weighted spectral coherence requirement, not a rank assumption or an inference from bare chirality.

## Actual equal-plane shared-link specialization

At the genuine conditional exterior where all links other than \(e\) equal identity, every nonzero actual plane plaquette touches \(e\). By the 06:42 correction each such outer contrast chord is multiplied by the **same** \(\rho(s)=3\alpha(s)/4>0\) relative to its original chord on the collar. All other plane curvature terms vanish. The split preserves the same link shifts/multipliers, so \(H_p=\rho(s) B_p\) in each full plane. Equation (1) now exactly covers the equal-plane shared-link layer (not just its geometric monopole). There is no skew part in (2), and \(Z_h=\rho(s)B_pR_tB_p\ge0\). The leading term is an actual positive propagated source square,
\[
 8\rho(s)\int \|R_t^{1/2} B_p W_t Q_s^{1/2}\|_2^2\,d\mu(t).
\]
The signed remainder is bounded by \(C\rho(s)\|B_p\|^2\|[A,[A,Q_s]]\|_1\). Bounded midpoint paths on the actual collar give \(\|B_p\|\le C r\), \(r^2=1-s^2\), so the defect carries the genuine \(r^2\) from the shell. In particular if \(Q_s\) commutes with the **actual** scalar modulus, this equal-plane contribution is nonnegative and the defect is zero. No commutation claim is being made for the general physical reader, including the actual nonzero collar marks.

The raw mass \(p_A\) or \(D_2\), Wilson and collar, and sole original \(Z_A\) have not changed. The pointwise split may be integrated separately under that same law; it does not estimate the original exterior abundance, source coherence, other planes, or the signed integral. In particular the isolated equal-plane square contributes to the upper side in the native Ky Fan gate: its positivity does not supply a desired cancellation by itself. The hard task is a same-law bound on the square, true source commutators, and the actual skew/distinct-plane parts. No B08.5 gate or score closes.


## Robustness on an explicit native open exterior family

In an actual gauge, let every exterior link other than \(e\) be within \(\delta\) of identity in fundamental operator norm, and consider mutable \(U_e\) where the pure one-link field \((U_e,\mathrm{id})\) is inside the strict collar. Work on a compact subcap so that the midpoint inverse and staple normalizations for both fields are uniformly bounded; no change is made to the underlying collars or reference gauge law. The genuine full plane operators \(H_p,B_p\) are sums of a bounded number of types of bounded-length paths and local coefficients; each matrix row/column has uniformly bounded support count. Path products are Lipschitz in the supremum link metric, and staple normalization \(H_f/|H_f|\) is Lipschitz on the compact nonzero range. Thus on the original field,
\[
 \|H_p-\rho(\operatorname{Re}U_e)B_p\|\le C\delta,\qquad
 \|B_p\|\le C(r_0+\delta),\quad r_0=|\operatorname{Im}U_e|.
\]
For the same-plane aggregate (1), retain the positive square and commutator estimate with \(A,Q_s,B_p\) **all evaluated at the actual field**; no reader comparison to the pure one-link field is taken. The replacement of \(H_p\) by \(\rho B_p\) is paid by a separate signed error, of modulus at most
\[
 C\delta(r_0+\delta)\operatorname{Tr}Q_s .
\]
This follows directly in (1) using \(|\operatorname{Tr}Q_s X|\le\operatorname{Tr}Q_s\|X\|\) and actual uniform resolvent bounds. The coherence-defect part costs \(C(r_0+\delta)^2\|[A,[A,Q_s]]\|_1\). This neighborhood is explicit, but its mass under the original source-weighted law may be negligible and is not claimed. At nonzero exterior \(\delta\), the statement is for the aggregate over a direction plane, not only its shared-link dissection.


## A site-pinned upper bound for the actual positive square

On the one-link exterior \(B_p\) is supported at a bounded star of \(e\) (including the original AP signs). With \(J_e(x)=e^{-a\,d(x,e)}\), there is a uniformly bounded star factorization \(B_p=J_e K_p J_e\), \(\|K_p\|\le C r\). The actual scalar \(A\) is bounded finite range and gapped. For a fixed sufficiently small \(a>0\), the exponential conjugations of \(A\) by \(J_e\) and its inverse change \(A\) in operator norm by at most \(Ca\), using finite path locality. On the same contour as above, conjugated resolvents are therefore uniformly bounded by the Neumann identity. Apply holomorphic calculus to \((f(z)/(z+t))^{1/2}\) to get
\[
 \|J_e W_t J_e^{-1}\|\le C(\ell+t)^{-1/2}.
\]
Here inverse weights exist at each finite cutoff; the bound is uniform in it. Consequently the positive term is itself at most \(C r^2\operatorname{Tr}(Q_sJ_e^2)\) after integrating, since
\[
 \|R_t^{1/2} B_p W_t Q_s^{1/2}\|_2
 \le C r(\ell+t)^{-1}\|J_e Q_s^{1/2}\|_2.
\]
This removes global reader mass from the positive main on the exact link chart, replacing it by the original site-pinned reader mass. Its physical conditional distribution and its correlation with the true curvature on generic exteriors are not derived.

## Replay

The companion checker replays 15,264 exact calculations over three prime fields: original Clifford blade signs, ordered quadratic/linear identity, cyclic transfer signs, positive square algebra, and the vanishing commutator defect for a commuting source. It does not score physical exterior abundance or evaluate a complete interacting Ward integral.
