# Bare Wilson-overlap hard compensating proper source for the centered-current artifact

This is a concrete finite free-regulator source diagnostic, separate from the actual selected physical high qP comparison. Use a mass-one Wilson-overlap symbol and bare Wilson/clover/centered derivative source, in the normalized units of the preceding fixed-shell current artifact. The literal local artifact there was \(7a^2\gamma_\kappa p_\kappa^2 X_0/96\) modulo the true midpoint gradient for a degree-two exterior harmonic jet. Locally constant this artifact is itself a genuine gauge-gradient background (linear gauge parameter). The complete gauge Ward then pairs its background response with a compensating exterior source variation. We compute just this compensating proper-source arm. It must not be mistaken for the complete background+source Ward sum, a physical gauge variation, or a selected lattice qP coefficient.

## 1. Why the continuum rotational cancellation is not enough

For the selected pure-three-spin scalar monitor the only degree-two exterior target is color \(e_0=2\), spin slot 2, null dual \(p_n\). Thus strip the common \(7a^2/96\) and put \(B_\kappa=(p_n)_\kappa^2(\gamma_\kappa)_{1,2}\). In the literal frame \(n=(-i,-1,0,0),m=(0,0,i,-1),p_n=(i/2,-1/2,0,0),p_m=(0,0,-i/2,-1/2)\), this vector equals \(-n/4\). The compensating source inserts the linear gauge parameter \(H(x)=B\cdot x\) with the ordered exterior spin at the proper P vertex. The remaining two target colors are 0 and 1, both spin slot 3, with exterior spin degrees 0 and 1 respectively (direction \(p_m\) for degree1).

Redo the genuine straight radial proper Taylor arm with this constant B, retaining the bare gauge-spin hard kernel. In the continuum Gaussian derivative model every ordinary spherical angular power vanishes. However in a signed-axis/permutation-invariant moment algebra the exact remaining grouped numerator at the pair of Gaussian derivative powers \((2,1)\) is
\[
 {4\over3}M_{0004}-4M_{0022}.
\]
Here \(M_{0004}\) is the moment of a fourth power of one coordinate and \(M_{0022}\) of the product of squares of two different coordinates, under an arbitrary hypercubic invariant measure. They are independent under hypercubic invariance; only the rotational identity \(M_{0004}=3M_{0022}\) kills this term. The companion exact orbit-polynomial checker proves the stated numerator. It does not assert that a continuum Gaussian numerator multiplied by an arbitrary hypercubic measure is the actual lattice kernel. It motivates measuring the genuine bare overlap/clover symbol rather than treating the source as identically zero by rotational algebra.

## 2. Actual finite free Fourier symbols in this fixture

Set lattice unit \(a=1\). Let \(s_\nu(p)=\sin p_\nu\), \(W(p)=\sum(1-\cos p_\nu)-1\), \(\omega(p)=\sqrt{W(p)^2+\sum s_\nu(p)^2}\).
The Wilson polar sign and normalized massless overlap symbol are
\[
 A(p)=W(p)+i\gamma\cdot s(p),\quad V(p)=A(p)/\omega(p),\quad D(p)=\tfrac12(1+V(p)).
\]
Near the origin \(D=i\gamma\cdot p/2+O(p^2)\), as the earlier centered spin source normalization. For nonzero AP momenta \(\omega+W>0\),
\(D^{-1}=1-i\gamma\cdot s/(\omega+W)\), and near the external low mode \((1-D)^{-1}=1+i\gamma\cdot s/(\omega-W)\). No inverse \(1-D\) is used on a hard Brillouin-zone leg.

For a single oriented antihermitian gauge-field matrix insertion on a positive Wilson link, let \(p=q+k\). Its stripped Wilson derivative is
\(L_\nu=\gamma_\nu\cos((p_\nu+q_\nu)/2)-i\sin((p_\nu+q_\nu)/2)\).
This follows by differentiating the two actual forward and backward Wilson hoppings \(-\frac12(1\mp\gamma_\nu)U_{\pm\nu}\); the spin part of the adjoint derivative is \(-L_\nu^\sharp\) where \(L_\nu^\sharp=\gamma_\nu\cos((p_\nu+q_\nu)/2)+i\sin((p_\nu+q_\nu)/2)\). Since \(A^\dagger A=\omega^2\) at flat, differentiate the positive inverse square root between the two momentum eigenspaces, whose divided difference is \(-1/(\omega_p\omega_q(\omega_p+\omega_q))\). The actual polar derivative therefore gives
\[
 D'_\nu(p,q)= {L_\nu+V(p)L_\nu^\sharp V(q)\over2(\omega_p+\omega_q)} .
\]
This formula contains the Wilson variation, not merely a canonical continuum gamma matrix. It obeys the exact discrete Ward identity
\[
 \sum_\nu\hat k_\nu D'_\nu=-i(D(p)-D(q))
\]
because \(2\sin(k_\nu/2)\cos((p_\nu+q_\nu)/2)=\sin p_\nu-\sin q_\nu\) and the corresponding sine product is \(\cos q_\nu-\cos p_\nu\); substitute these in the divided-difference expression and use \(A_p=\omega_pV_p\), \(A_p^\dagger=\omega_pV_p^\dagger\). The midpoint phase convention is essential.

For a regular centered free field, \(S=-(D^{-1}-1)C^{-1}\). The ordinary one-positive mixed response on an amputated exterior centered spin is thus precisely the stripped matrix
\[
 R_\nu(p,q)=S'_\nu(p,q) S(q)^{-1}
 =-D(p)^{-1}D'_\nu(p,q)(1-D(q))^{-1}.
\]
This follows before taking a hard limit and keeps the genuine external centered normalization. This is a regular flat AP fixture only, not an all-rank physical Pfaffian division in an interacting history.

The linear clover curvature propagating from the P root to the gauge vertex is
\[
 G_\nu(k)=-i\,{c_\nu(k)[(n\cdot d(k))m_\nu-(m\cdot d(k))n_\nu]\over\hat k^2},
\quad
 d_\mu(k)=\sin k_\mu,\quad c_\mu(k)=\cos(k_\mu/2).
\]
Strip the common covariance/current/gauge factors as in the preceding bare source diagnostics. Put
\(c_N=-i n\cdot d(k), c_M=-i m\cdot d(k), s_N=i n\cdot d(k+q)\), from the actual centered derivative at the curvature root and on the hard spin. Literal signed P rows and the ordered compensating exterior color variation sum to five entries:
\[
\begin{array}{c|c|c|r}
\text{hard spin slot, derivative}&\text{curvature derivatives}&
\text{exterior degree}&\text{weight incl. }g/2\text{ stripped}\\
2,\varnothing&NM&1&1/6\\
3,\varnothing&NN&1&-1/6\\
2,\varnothing&N&0&-1/6\\
3,N&N&1&1/6\\
2,N&M&1&-1/6
\end{array}
\]
The exterior spin slot is 3 in each row. This is exactly the earlier P scalar source expression and color sum, not a new effective fitting basis. Set
\[
 F_0(k,q)=\tfrac16\sum_\nu G_\nu(-c_N R_{\nu,23}),\\
 F_1(k,q)=\tfrac16\sum_\nu G_\nu(c_Nc_M R_{\nu,23}-c_N^2 R_{\nu,33}
                     +s_Nc_N R_{\nu,33}-s_Nc_M R_{\nu,23}).
\]
The displayed row/column labels use the literal zero-based slots 2 and 3. These sums are invariant under changing the representative \(k_\nu\) by \(2\pi\), because the midpoint gauge and vertex factors change sign together.

## 3. A directed finite AP-symbol Taylor fixture

On side N use periodic gauge momenta \(k_\mu=2\pi j_\mu/N\) with only the true harmonic \(k=0\) omitted, and actual AP external base mode \(q_0=(\pi/N,\ldots,\pi/N)\), so \(p=k+q_0\) is AP. Take formal ordinary Taylor jets of the finite symbol around this admissible base momentum in directions \(B,p_m\). This is an analytic finite-symbol derivative, not a claim that coordinate polynomials with arbitrary momentum variation are periodic source fields. The stripped proper-source diagnostic is the single finite sum
\[
 I_N=N^{-4}\sum_{k\ne0}\big[-i\,\partial_B F_0(k,q_0)-\partial_B\partial_{p_m} F_1(k,q_0)\big].
\]
The signs \(-i,-1\) are the Fourier conversion of \(B\cdot x\) and \((B\cdot x)(p_m\cdot x)\). The common \(7a^2/96\) artifact and all declared common raw-to-physical prefactors are **not** included in \(I_N\).

The accompanying directed checker uses complex interval arithmetic at 32 decimal digits and ordinary coefficient slots \(1,u,v,uv\) in the exact truncated Taylor ring \(u^2=v^2=0\). Thus the mixed coefficient is the mixed derivative with no extra factorial. Every elementary sine/cosine/square-root/inverse and matrix product is interval evaluated; each physical base momentum is real, and no zero denominator is admitted. N4 directed results:
\[
 I_{0,4}\in[-.00018214461798057681922836733998307879,-.00018214461798057681922836733998197759],
\quad
 I_{1,4}\in[.000098607603567228016083909261951282661,.000098607603567228016083909261966425473],
\]
\[
 \boxed{\Re I_4\in[-.00008353701441334880314445807803179612938,
 -.000083537014413348803144458078015552114]}.
\]
The residual imaginary interval is contained in \([-10^{-30},10^{-30}]\). Thus this specific finite actual bare-symbol compensating arm is definitely nonzero, whereas the corresponding rotational angular calculation was zero. This is not a physical value since the compensating arm is not the full Ward grouping.

The separate floating Taylor-jet checker gives \(I_4=-8.353701441334874\times10^{-5}\), \(I_6=2.6493792142808615\times10^{-5}\), \(I_8=7.08682311688911\times10^{-5}\), with imaginary roundoff near \(10^{-20}\). Independent central finite differentiation at small step sizes on N12,16,20,24 gives respectively about \(9.24174916,9.68511372,9.84780474,9.92739135\) times \(10^{-5}\). Those are exploratory floating checks, not directed sign enclosures or an extrapolated constant. The finite N4 sign is explicit and deliberately not used to infer the sign at larger N.

A genuine infinite bare-symbol integral exists structurally: near k=0 and q0=π/N the AP hard momentum is uniformly comparable to k on the nonzero periodic modes (integer shifts give componentwise \(|j+1/2|\ge |j|/2\) on the lifted low region). The hard inverse and r derivatives are \(O(|k|^{-1-r})\); \(D'\) and exterior inverse are smooth uniformly there. Curvature propagation is \(O(|k|^{-1})\), each literal extra derivative gives its corresponding power. In each five-row combination the total differentiated integrand is bounded by \(C|k|^{-2}\), also when a derivative falls on the hard centered spin stencil rather than the inverse. Its four-dimensional small-ball integral and periodic dyadic sums are \(O(\delta^2)\). Away from zero Riemann convergence is uniform and q0 tends to zero. This proves convergence to a genuine improper integral of the bare q=0 Taylor symbol, not its value or sign.

## 4. Actual high restoration remains the decisive distinction

A constant local B correction is locally a pure ordinary gauge gradient. Its full same-source contribution includes the gauge-background response, compensating exterior source/transport, local Ward shifts and genuine proper subtraction, not this one source arm alone. The exact identity for the hard polar derivative shows what must be paired; one may not drop the compensating arm from rotational continuum intuition. The original selected lattice path/occupied history also changes \(D,K\), physical current, shell profile and fitted compact inverse. Nothing here proves that the actual high marked qP coefficient equals \(I_N\) or the earlier auxiliary heat subtotal, nor that either determines Q1P or physical d2. The finite fixture is an actual free Wilson-overlap source-level counterexample to declaring the bare compensating arm numerically zero by rotational angular moments alone.
