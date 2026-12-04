# Sparse-penciled native Wick locality down to a mesoscopic gap

Use the static Wilson–Majorana transfer and notation of AP_NATIVE_COVARIANT_LOCAL_WICK_GAP: on the spatial lattice with its native twisted-spin/color covariant shifts, \(b=4+m-\sum_i(T_i+T_i^\dagger)/2\), \(\|P\|\le3\), \(L=\left(\begin{smallmatrix}I&0\\P&I\end{smallmatrix}\right)\), \(S=L^\dagger\operatorname{diag}(b,(b^{-1})^T)L\). For \(|m|\le1/2\), \(I/2\preceq b\preceq8I\), \(\|L^{\pm1}\|\le4\) and \(I/128\preceq S\preceq128I\), as in the pinned earlier calculation. Set \(B=S-I\), \(0<d\le1\), and assume \(\operatorname{dist}(0,\operatorname{spec}B)\ge d\). The actual static vacuum creation projector is \(\Pi=(I+\operatorname{sgn}B)/2\) in the fixed creation convention. The AP partition, half-clock shifts and heat throughout remain those of the original transfer.

## Local pencil and polynomial approximation

Instead of approximating \(b^{-1}\) before approximating the sign, define
\[
 Q=L^{-1}\operatorname{diag}(I,b^T),\qquad
 K_z=(S-z)Q=L^\dagger\operatorname{diag}(b,I)-zQ.
\]
The two expressions are exactly equal: \((b^{-1})^T b^T=I\). The right-hand side, as well as \(Q\), has range at most two in spatial nearest-neighbor distance. This is true for noncommuting and inhomogeneous spatial shifts. Both objects are gauge-covariant on the Nambu double, owing to the transpose in the conjugate block. Also \(\|Q\|\le32,\ \|Q^{-1}\|\le8\). For \(t\in\mathbb R\) put \(R_t=130+|t|\), \(A_t=K_{1+it}/R_t\) and \(\alpha=d/1048\). Then
\[
 \|A_t\|\le32,\qquad
 \sigma_{\min}(A_t)\ge\frac{\sqrt{d^2+t^2}}{8(130+|t|)}\ge\alpha .
\]
For the last inequality split \(|t|\le1\) and \(|t|\ge1\). All these estimates are made on the full finite volume; there is no spectrum of a patch truncation to control.

For \(H=32,\ a=\alpha^2,\ b_\star=H^2\), the degree-\(k\) minimax residual candidate is
\[
 q_k(x)=\frac{T_k((b_\star+a-2x)/(b_\star-a))}{T_k((b_\star+a)/(b_\star-a))},\qquad
 p_{k-1}(x)=\frac{1-q_k(x)}x.
\]
The latter is a polynomial since \(q_k(0)=1\). On \([a,b_\star]\) the numerator is at most one in absolute value. The positive outside-Chebyshev parameter in the denominator is \((H+\alpha)/(H-\alpha)\), so
\[
 |q_k(x)|\le 2\left(\frac{H-\alpha}{H+\alpha}\right)^k
 \le 2e^{-2k\alpha/H}.
\]
By singular-value calculus \(p_{k-1}(A_t^\dagger A_t)A_t^\dagger\) approximates \(A_t^{-1}\) with norm error at most \(2e^{-2k\alpha/H}/\alpha\). Multiplying on the left by \(Q/R_t\) therefore gives a gauge-covariant range-\(4k\) approximation to \((B-it)^{-1}\) with norm error bounded by \(64e^{-2k\alpha/H}/(\alpha R_t)\), uniformly in all admissible fields and \(t\). The range counts \(4(k-1)+2+2\).

Use the spectral sign formula
\[
 \Pi=\tfrac12 I+\frac1{2\pi}\int_0^\infty[(B-it)^{-1}+(B+it)^{-1}]\,dt .
\]
The exact integrand equals \(2B(B^2+t^2)^{-1}\). Thus truncation at \(T\ge1\) costs at most \(129/(\pi T)\) in projector norm. Using the above approximations in this integral costs at most
\[
 \frac{64}{\pi\alpha}\log(1+T/130)e^{-2k\alpha/H}.
\]
Hermitizing does not increase the error or range. Each component of the integrated finite-range operator is a linear combination of paths in the original shifts: integrate only the scalar coefficients over the compact interval. Thus both gauge covariance and locality are exact, and the approximation is not used as a quasifree state.

For projector error \(N^{-M}\) choose \(T\ge 260N^M\), then
\(k=O_M(d^{-1}[\log N+\log(1/d)])\). The new physical radius vanishes, in particular, when \(Nd/\log N\to\infty\). This sharpens the previous two-step spatial range and remains valid along any static sequence with this gap scaling. For the native onsite cubic replace only off-diagonal covariance and antisymmetrize in the real color indices; the earlier CAR telescoping then gives \(O(N^{9/2-M})\) error for a single Wick cubic and \(O(N^{11/2-M})\) for the original divided half-clock difference. For a fixed physical endpoint buffer \(\eta>0\), the original zero-ground-energy Fock heat has uniformly bounded HS norm in this regime: \(|\log s|\ge |s-1|/128\) for the actual \(s\in[1/128,128]\), so \(\log\operatorname{Tr}(e^{-2\eta H_{\rm phys}})\le O(N^3)e^{-2\eta Nd/128}\). The same native pair replacement then costs \(O(N^{11-M})\) in AP buffered HS norm for bounded, normalized Riemann-summed tests, keeping the actual denominator \(\ge1\). This concerns substitution of the two single-insertion Wick linear terms, not separate diagonal pair counterterms.

## Sharp obstruction at a bounded physical gap for the global norm method

Take actual free flat spatial links, \(m=1/N\), periodic spatial momenta. Along \(k=(2\pi j/N,0,0)\), write the spectator spin/color labels in fixed frames. At \(k=0\), \(S\) is diagonal by Nambu blocks, with projector \(\operatorname{diag}(I,0)\). At \(k=(2\pi/N,0,0)\),
\[
 N(S-I)\longrightarrow
 H_c=\begin{pmatrix}I&V^\dagger\\V&-I\end{pmatrix},
 \qquad V=2\pi i\,\epsilon\sigma_1
\]
with identity color factor. This follows directly from \(b=1+N^{-1}+O(N^{-2})\), \(P=N^{-1}V+O(N^{-3})\), and the pinned \(L^\dagger\operatorname{diag}(b,(b^{-1})^T)L\). The spin matrix \(i\,\epsilon\sigma_1\) is unitary and \(H_c^2=(1+4\pi^2)I\). The off-diagonal block of the limiting projector is \(V/(2\sqrt{1+4\pi^2})\); choosing a fixed unit input/output spin pair for the unitary, its projected scalar changes by more than \(2/5\) for all sufficiently large \(N\). For these free parameters \(d\asymp N^{-1}\): \(k=0\) gives the upper bound, and the free \(\cosh E-1=[(m+w)^2+\sum_i\sin^2 k_i]/[2(1+m+w)]\) implies a uniform lower bound by \(m^2/16\), hence \(\min|e^{\pm E}-1|\gtrsim1/N\).

Suppose any operator of range \(r\) approximates the full free projector in norm to \(1/20\). Translate-average it, without increasing range or error, so the corresponding spin/color scalar on the one-axis momentum line is a complex trigonometric polynomial \(f(k_1)\) of degree at most \(r\) for \(r<N/2\). Its grid values have magnitude at most \(21/20\). Bernstein's inequality \(\|f'\|_\infty\le r\|f\|_\infty\) and nearest-grid distance \(\pi/N\) imply either \(r\ge N/(2\pi)\) or \(\|f\|_\infty\le21/10\). The difference at adjacent grid points is greater than \(2/5-2/20=3/10\). In the second case it is at most \((2\pi/N)r(21/10)\), proving \(r\ge N/(14\pi)\) in either case. This rules out a vanishing physical stencil for global operator-norm projector approximation at physical mass one, even on flat gauge background. It does not prohibit a local prescription for selected onsite contractions at the tuned scale; such a prescription must avoid uniform global vacuum-projector approximation (for instance, separating short-distance mixing from a truly physical low-momentum part).

This result covers no time-dependent or interacting gauge average, and closes no critical OS or scoring gate. The accompanying exact replay tests the pencil's noncommuting algebra, the Chebyshev residual with exact rational fixtures and the two-spin limiting projector margin. The Native free spectral limit and geometric range estimates are analytic.
