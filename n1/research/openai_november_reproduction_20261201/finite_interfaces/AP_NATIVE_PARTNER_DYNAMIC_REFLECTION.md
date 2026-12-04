# A native AP band witness and derivative state from the balanced odd partner

Input: draft #268 at f5087e2068ea6a73d4b0487bfdaf19fe05a05583. Keep the original positive physical transfer in its verified bare interval, native signed AP vacuum, coherent CAR completions and both thermal arcs of [the balanced partner construction](AP_NATIVE_BALANCED_ODD_PARTNER.md). On one candidate history let \(a=a_N\) be the physical lattice spacing, \(Na\to\mathcal T>0\), and use the same compactly spatially tested real profile family and deterministic field normalization for both marks. A balanced blade produces native Hermitian \(A,B\), with polarized Gram matrices at disjoint clock \(k\)
\[
 A_k=\int K_k(g)\,dM(g),\qquad B_k=\int K_k(g)w(g)\,dM(g),\qquad
 K_k(g)=\frac{e^{-kg}+e^{-(N-k)g}}{1+e^{-Ng}},\quad
 w(g)=\tanh^2(g/2).
\]
Here \(g=a\omega\) is the lattice transfer gap; \(dM\) is the positive matrix measure of the actual \(A\) readings. Infinite-gap mass gives zero at all interior clocks, independently of whether the completed contact is bounded.

## A band contrast using two native separated clocks, no contact subtraction

Take \(0<j<\ell\le N/2\), \(0<g_L<g_U\). Put \(w_L=w(g_L)\), \(w_U=w(g_U)\), \(f(g)=K_\ell(g)/K_j(g)\), \(\kappa=f(g_U)\). Then \(f\) is strictly decreasing for \(g>0\): the log derivative is \((N/2-\ell)\tanh((N/2-\ell)g)-(N/2-j)\tanh((N/2-j)g)<0\). Form the single linear combination
\[
 Q=B_\ell-w_L A_\ell-\kappa(B_j-w_L A_j).
\]
Its exact integrand against \(dM_j=K_j\,dM\) is \((w(g)-w_L)(f(g)-\kappa)\). The two factors have opposite signs below \(g_L\) and above \(g_U\); on the open band their product is strictly positive and bounded by \(c=(w_U-w_L)(f(g_L)-\kappa)>0\). In Loewner order,
\[
 M((g_L,g_U))\succeq M_j((g_L,g_U))\succeq Q/c .
\]
This is a truly dynamical witness: zero-gap contributions are nonpositive in \(Q\), regardless of the static weight, and escaping high gaps cannot raise the witness. There is no assertion that one such witness detects every possible dynamic limit. It uses four original marks at **two** separated clocks, instead of estimating a contact or measuring more widely separated time differences. Use \(e^{-g_L}=1-\lambda_L/N,\ e^{-g_U}=1-\lambda_U/N\) for fixed positive rational \(\lambda_L<\lambda_U<N\): every coefficient is rational, and the physical band remains strictly finite and positive as \(Na\to\mathcal T\). Compute the contrast as one signed cofactor combination with the original orientation, divide only by its actual signed vacuum. If the two limits \(aj\to s_j\) and \(a\ell\to s_\ell\) obey \(0\le s_j<s_\ell\le\mathcal T/2\), then \(c/a^2\) tends to a strictly positive finite constant for these rational cutoffs. A uniformly positive \(Q/a^2\) on a chosen normalized profile direction thus gives a constant lower band weight, but needs error controlled at that signed marked scale.

## The partner is a native differentiated two-point read, uniformly away from contact

At integer \(\ell\) with \(j<\ell-1\) and \(\ell+1<N\), define the centered second difference
\[
 L_\ell=\frac{A_{\ell-1}-2A_\ell+A_{\ell+1}}{a^2},\qquad d=a(\ell-j)>a .
\]
Assume \(\ell\le N/2\) (the other half follows by reflection). Put \(r=e^{-g}\). The exact multiplier of \(L_\ell-4 B_\ell/a^2\) is \(K_\ell(g)(1-r)^4/[a^2 r(1+r)^2]\), which is positive; at infinite gap all four reads still vanish. On the finite gaps, \(K_\ell/K_j\le 2e^{-(\ell-j)g}\) and \(1-r\le g\) give
\[
 0\preceq L_\ell-\frac4{a^2}B_\ell
 \preceq 2a^2\left(\frac4{e(d-a)}\right)^4 A_j .
\]
This needs only a positive-time anchor to control the error, not a cutoff contact. Equally, for the transfer interpolation \(A(s)=\int K_{s/a}(g)dM\) at real physical \(s=a\ell\), the physical second derivative is \(\int\omega^2K_{s/a}\,dM\). Since \(0\le x-\tanh x=\int_0^x\tanh^2 y\,dy\le x^3/3\) for \(x\ge0\), 
\[
 0\preceq \partial_s^2 A(s)-4B_\ell/a^2
 \preceq \frac{a^2}{3}\left(\frac4{ed}\right)^4 A_j .
\]
Indeed \(0\le\omega^2-4\tanh^2(a\omega/2)/a^2\le a^2\omega^4/6\), and use the ratio bound above. The same anchor makes the interpolant holomorphic on every compact subinterval of \(aj<s<\mathcal T-aj\), with uniform derivatives on each smaller region, by the exponentially dominated AP spectral representation. Whenever the normalized \(A\) limits are known on a dense set of physical separated times and \(A_j\) is uniformly bounded as a finite matrix, this derivative control yields locally uniform convergence of their second derivatives away from the anchor; the \(2B/a\) native source has precisely the limiting differentiated diagonal two-point read. This is a statement about actual separated transfer two-point Grams, not operator-norm convergence of \(2B/a\) or a literal derivative contact.

There is a useful scale diagnostic when \(d\) is bounded below. Since \(w(g)\le g^2/4\),
\[
 4B_\ell/a^2\preceq 2(2/(ed))^2 A_j.
\]
If \(Q\succeq0\) on a chosen subspace then \(\kappa B_j\preceq B_\ell+\kappa w_L A_j\), and hence \(B_j/a^2\preceq [ (2/(ed))^2/(2\kappa)+w_L/a^2]A_j\) there. So a positive witness at an earlier clock with an \(A_j\) bound automatically controls the corresponding earlier partner second energy scale. In particular a proposal with divergent \(B_j/a^2\) in that direction and bounded \(A_j\) cannot pass this specific test.

## A nonzero local reflected state without a bounded literal contact

If \(Q/c\succeq\eta I\) on a finite profile family at a common physical normalization, use the actual odd partner \(2B/a\) with any nonnegative smooth compactly time-supported test of integral one, in a positive chart whose earliest reflected separation is later than \(aj\). Use the original nonnegative cell weights before passing to the limit. On \(0<\omega_L\le\omega\le\omega_U<\infty\), its ordinary folded reflected multiplier is the multiplication of \(4w(a\omega)/a^2\) by the two-arc squares for that test. The first square divided by the AP denominator is at least \(\frac12 e^{-2s_{\max}\omega_U}\). For large \(N\), \(4w(a\omega)/a^2\ge\omega_L^2/2\) on this band. Hence this actual compactly smeared odd Gram is at least \(\eta\omega_L^2 e^{-2s_{\max}\omega_U}/4\), and no separate zero-integral time subtraction is needed. The second arc remains nonnegative and unchanged. The separated anchor controls the corresponding upper bounds and allows subsequential limits by the same gap calculus. This avoids neither source locality nor the demand for a single physical mass history: the spatially tested balanced operators remain precisely the quasi-local Majorana observables of the donor, and the witness must be evaluated on that history with its original signed normalization. Higher-point reconstruction and the aforementioned native physical inputs are not established. No score claim.

[Exact rational AP band and difference replay](check_ap_native_partner_dynamic_reflection.mjs).
