# Universal high-smoothing limit of the actual Common classical source-lower E-mirror term

This is only \(K_2^O:K_0^S\), one of the three pieces in the first stationary classical Hessian contraction. It is not the physical operator coefficient or a new retained measure.

## 1. Actual selected history and real covariance

Primary November mathematical construction (repository yang-mills-group/OpenAI-informal-20261115, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb), §8.2–3, equations (8.2), (8.7), (8.9), (8.10)–(8.13). Actual Overlap Common schedule, repository lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory, overlap_schedule_common_dec26.md blob c07cdcd69795530093b3566ba10ce8640ca61923 §1, and overlap_schedule_stationary_dec26.md blob 2aed01970a66f66d323d33ed362d1e66aabe5280 §1. The original schedule permits unbounded smoothing order J and ratio L a power of 3, with fixed original bond stiffness κ. We use the literal same-history quadratic recursion, not a new comparison action.

Let \(p\in[-\pi,\pi]^4\setminus\{0\}\), \(\Delta(p)=\sum_i4\sin^2(p_i/2)\). Write \(q_i=2\sin(p_i/2)\) in midpoint link coordinates. For any cumulative dilation M, the centered aliases \(k_l=(p+2\pi l)/M\) lie in the fine Brillouin cube (endpoint choice immaterial). Principal denominator \(\Delta(k_0)\ge cM^{-2}|p|^2\), nonprincipal denominator \(\Delta(k_l)\ge cM^{-2}(1+|l|^2)\). The cumulative factor \(b(k)\) in (8.7) is the full box to power at least six times intermediate box factors, each bounded by one on the real cube. In each coordinate the normalized full box has absolute value at most \(\min(1,C/(1+|l_i|))\), with absolute C on centered aliases. This follows directly from the sine denominator lower bound; the principal case is at most one. The line factor has norm at most M. Thus the original expansion (8.9)

\[
G_{m,i}=M^{-4}\sum_l|f_{1,l}^{m,N}|^2/\Delta(k_l)+\kappa^{-1}\sum_{r=m}^{N-1}M_{m,r}^{-4}\sum_l|f_{1,l}^{m,r}|^2
\]

is bounded by \(C_\kappa(1+|p|^{-2})\), uniformly over depth and actual varying ratios/orders: use four of the six box powers before squaring, then extend the summable product alias majorant to all integer l. The propagated noise at each distance has bound \(C M_{m,r}^{-2}\), and ratios at least 3 make the sum geometric, including the outgoing noise \(M_{m,m}=1\). This bound on real p has no J-dependent analytic-strip constant.

## 2. Actual high-order outgoing step

At a step with order J and ratio L, (8.9) gives
\[
G'_i(p)=\kappa^{-1}+L^{-4}\sum_l |f_{l,i}|^2 G_i(k_l).
\]
For \(|p|\ge\delta>0\), one coordinate has \(|p_j|\ge\delta/2\). Each alias in that coordinate has box modulus bounded by the principal one (centered sine denominator is monotone on \([0,\pi/2]\)); for \(L\ge3\) the latter is at most
\[
\frac{\sin(|p_j|/2)}{3\sin(|p_j|/6)}=\frac{1+2\cos(p_j/3)}3 \le e^{-c\delta^2}.
\]
Here monotonicity in L follows by differentiating \(L\sin(x/L)\), or the monotonicity of sinc. Splitting off four powers for alias summability as above yields
\[
0\le G'_i-\kappa^{-1}\le C_\kappa(1+\delta^{-2})e^{-c(J-4)\delta^2}.
\]
This convergence is uniform over preceding histories, as long as J tends to infinity on the actual selected sequence of outgoing steps. The real transverse Hessian (8.13) is
\[
K_0=E-Eq(q^TEq)^{-1}q^TE,\qquad E=\operatorname{diag}(1/G'_i).
\]
The nonnegative outgoing noise ensures \(0\le K_0\le\kappa I\), and uniformly away from zero \(K_0\to\kappa P_T(q)\), \(P_T=I-qq^T/\Delta\). No derivatives, longitudinal chart inverse, or nonlinear classical rows have been compared here.

Consequently for the fixed bounded source Hessian tensor \(T_2(p)\) of the actual local clover E mirror highest row, its normalized periodic momentum average against K_0 converges to \(\kappa\int T_2:P_T\) if the side in outgoing lattice units also grows. Indeed exclude \(|p|<\delta\), whose lattice uniform proportion is \(O((\delta+1/n)^4)\); all other errors first tend to zero for arbitrary simultaneous J,n→∞. Then send δ→0. This also proves the result for cutoff-first infinite-side structural moments. Neither periodic nonquantized background flux nor arbitrary finite-volume affine gauge extension is needed: \(T_2\) is the previously fixed finite local source stencil, evaluated on the same lifted midpoint polynomial.

## 3. Exact longitudinal subtraction

Take the same Landau slope as the reviewed structural ledger, \(B_{01}=B_{23}\), root potential \(A_0(x)=-b x_1 e,\ A_3(x)=-b x_2 e,\ b=t_s/4\); complementary choice of sign in the duality row does not change the calculation under its simultaneous convention. The source upper row is the positive square combination \(C_{01}+C_{23}\) minus the orthogonal E combination \(C_{02}-C_{13}\) in the declared mirror test. All components are in the original coarse raw clover normalization, each clover literal 1/4 sum; source Hessian factor \(8b^2/t_s^2=1/2\). Let \(T\) be the integer coefficient tensor of the independently reviewed full source-lower checker, whose actual \(T_2=T/128\), midpoint displacement r/2. Exactly
\[
\int \operatorname{tr}T_2=192/128=3/2,\qquad q^TT_2(p)q=|g(p)|^2,
\quad g=-(1+e^{ip_0})\cos p_1+(1+e^{ip_3})\cos p_2.
\]
The second identity is also the finite gauge identity for the clover first variation in the moving gauge direction, including both opposite colors and the source factor 1/2. It is not a claim of transverse source Hessian at nonzero background. The companion checker expands \(q_iq_j=-(z_i-z_i^{-1})(z_j-z_j^{-1})\), \(z_i=e^{ip_i/2}\), and checks the entire Laurent polynomial against the product of eight integer monomial entries for 2g. Thus the algebra requires no numerical quadrature or continuum rotational symmetry. At p0, g=0 and boundedness follows from finite stencil.

The limiting source-lower is \(\kappa I_T\), where with normalized Brillouin integration
\[
I_T=3/2-\int |g(p)|^2/\Delta(p).
\]
To evaluate, set \(u_i=1-\cos p_i,\ s_k=e_k(u_1,\ldots,u_4)\). Averaging numerator over signed coordinate permutations before division by \(\Delta=2s_1\) gives \(N=2s_1^2-\tfrac13 s_1s_2+s_1-7 s_2+4 s_3-2 s_4\); this follows by expanding \(|g|^2\) and averaging all distinct indices. Because independent coordinates have Euclidean Haar measure, \(E s_1=4,E s_2=6\). Write
\[
\phi(t)=E e^{-tu}=e^{-t}I_0(t),\qquad \psi(t)=E u e^{-tu}=e^{-t}(I_0(t)-I_1(t)).
\]
Tonelli on the positive individual symmetric monomials gives
\[
I_T=-2+\int_0^\infty (21\psi^2\phi^2-8\psi^3\phi+\psi^4)\,dt.
\]
For \(t\ge0\) both φ,ψ decrease and \(0<\psi\le\phi\) (covariance of increasing u with decreasing e^{-tu} is nonpositive). The integrand is nonnegative and decreases: its φ and ψ derivatives at positive admissible values are positive, since \(21\phi-4\psi>0\) and \(21\phi^2-12\phi\psi+2\psi^2>0\). On [0,π], \(2\theta^2/\pi^2\le u\le\theta^2/2\), so for positive t, φ≤\(t^{-1/2}\) and ψ≤\(t^{-3/2}\) by bounding Gaussian half-line integrals (actual constants are smaller than one). Thus the tail from T is at most \(7/T^3\). The integrand at 0 is14.

## 4. Certified interval and obstruction

The companion directed interval program uses T=32, h=1/16384, monotone left/right rectangles. Positive Bessel series through index128 have tails bounded by twice the next positive term since every following ratio ≤256/129²<1/2. Alternating exponential on t/64≤1/2 through order24 then six squared interval powers. The printed endpoints satisfy
\[
1.1699796124232302\le I_T\le1.1710477291340198.
\]
This is a rigorous bracket for the **one selected-history classical term** in the stated high-J, growing-side regime, not a convergence claim for h_E. Its width is primarily the monotone rectangle and tail errors, not a physical uncertainty.

The remaining cubic and quartic curvature derivatives of \(K^S\) are not bounded by this real-mode covariance convergence. In particular the selected J and ratios are varying, strip width may shrink, and derivatives at lifted affine backgrounds need moving gauge vertical and frame terms. Prior n4 symmetric structural result is not the limit of the Common trajectory without new inherited classical and quantum source comparisons. No physical E12 or NP coefficient follows from this number.

## 5. Quantitative version (same component only)

For \(0<\delta\le1\), the difference between the actual normalized lattice average at outgoing side n and the universal integral is bounded by
\[
C_{\kappa,T_2}\left[(\delta+n^{-1})^4+(1+\delta^{-2})e^{-c(J-4)\delta^2}+n^{-1}\right].
\]
The first two terms are the preceding cut-ball estimate and real symbol comparison. The last is the Riemann error for the *fixed* function \(T_2:P_T\): away from zero its first derivative is at most \(C(1+|p|^{-1})\); divide the lattice cells into those meeting a ball of radius \(C/n\) (bounded function times volume \(O(n^{-4})\)) and dyadic annuli of larger radius r. On each annulus the error is at most \(C n^{-1}r^{-1}\) times volume \(Cr^4\), summable. Periodicity is in the original midpoint link scalar contraction, so boundary cells have the same bound across the Brillouin seam. Choosing \(\delta^2=A\log J/J\), with fixed A large enough, gives \(O_\kappa((\log J)^2/J^2+n^{-1})\). The constant may depend on the fixed source stencil, not the preceding selected quadratic history. This does not estimate derivatives of the stationary symbol or the actual renormalized contact.
