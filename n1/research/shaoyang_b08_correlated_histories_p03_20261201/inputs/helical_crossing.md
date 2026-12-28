# A simple Wilson Pfaffian crossing with nonzero complete thermal Ward overlap

Use the original periodic compact \(SU(2)\) links, temporal antiperiodic Wilson gluino, all four clover leaves per plane and the two physical thermal Ward traces at \(t=N/3\). At the shifted bare mass write \(m=-u\), where \(u\to0\), \(N^{-2}=o(u)\), and \(N\) is divisible by three. This includes \(u=\alpha_*K_0/\log N-z/N\) on every bounded \(z\)-interval at large \(N\).

For each sufficiently large compatible \(N\) and all these masses outside a finite exceptional set at that \(N\), there are near-identity compact backgrounds at which the full gluino matrix has corank exactly two. The oriented Pfaffian has a simple real sign crossing through these backgrounds. The exact two-coordinate minor has nonzero projected \(\chi,S_0,T_0\) rows. In particular at these crossings the determinant formed from the original **pointwise Berezin coefficients** \(c_i,\tau_i\) is strictly negative. The negative determinant persists through the crossing into the open positive- and negative-Pfaffian sets. The actual Haar-averaged Ward determinant involves determinants of integrated channels, so this calculation supplies a deterministic obstruction and an explicit low-mode overlap.

## 1. Literal helical perturbation

Let \(J_a x=e_a\times x\), \(\eta=\pi/N\), \(q=6\eta\), \(h=\eta+q\),
\(v_\pm=(e_1\pm i e_2)/\sqrt2\), and \(\Pi_\pm\) be the spin eigenspaces \(\gamma_1\gamma_2=\pm i\). Set \(e(\varphi)=\cos\varphi\,e_1+\sin\varphi\,e_2\). Throughout, the fine compact links are the \(SU(2)\) lifts near the identity of the following adjoint rotations, with \(t\) the integer time:
\[
\begin{aligned}
 R_0(t)&=e^{(\eta+\beta)J_3/2}
   \exp\{a J_{e(q(t+1/2))}\}e^{(\eta+\beta)J_3/2},\\
 R_1(t)&=e^{\theta J_1},\qquad R_2(t)=e^{\theta J_2},
       \qquad 1-\cos\theta=u+\lambda,\\
 R_3(t)&=e^{\gamma J_3/2}\exp\{b J_{e(qt+\pi/2)}\}e^{\gamma J_3/2}.
\end{aligned}
\tag{1}
\]
The bare mass \(m=-u\) is held fixed. The five perturbation parameters are \(a,b,\lambda,\beta,\gamma\). The background is spatially constant and has period \(N/3\) in time. The two formerly resonant antiperiodic momenta \(p_0=\eta,-\eta\) are in different eigenspaces of the time translation by \(N/3\), with eigenvalues \(e^{i\pi/3},e^{-i\pi/3}\). These eigenspaces stay disjoint under (1). The spatial momentum of the two low sectors is zero.

At \(a=b=\lambda=\beta=\gamma=0\) the four exact zeros are the two spin modes in \(v_+\Pi_+\) at \(p_0=\eta\) and the two in \(v_-\Pi_-\) at \(p_0=-\eta\). The temporal phase cancels the respective adjoint charge. The spatial Wilson term cancels \(m\) and the spatial kinetic term is proportional to \((i\gamma_1-\gamma_2)\) on \(v_+\), which kills \(\Pi_+\). The other branch is its conjugate. Write \(s_\theta=\sin\theta\) at these unperturbed parameters. At \(p_0=\eta\) the remaining states split into the \(v_-\Pi_-\) spin pair with nonzero temporal phase \(2\eta\) and two coupled pairs \(v_+\Pi_-\) with \(e_3\Pi_+\), and \(v_-\Pi_+\) with \(e_3\Pi_-\). The coupling on each pair has squared modulus \(2s_\theta^2\). The former coupled block is invertible since its upper diagonal is zero and the off-diagonal maps are isomorphisms. For the latter eliminate its \(v_-\) phase \(2\eta\); the resulting neutral \(2\times2\) block has strictly positive scalar real part \(u+1-\cos\eta+s_\theta^2\). The same considerations hold at \(p_0=-\eta\).

At every other full lattice momentum the determinant is real analytic in \(\theta\) with \(u=1-\cos\theta\). At \(\theta=0\) the free temporal adjoint twist cancels an antiperiodic momentum only for the two already specified \(p_0\) and zero spatial momentum. Hence none of these other determinants vanish identically in \(\theta\). They have finitely many zeros on a fixed closed small angle interval because they are analytic across its endpoints. For a fixed \(N\) remove the union of those finite exceptional mass values. At each remaining mass the full complement of the four resonant modes is invertible. Small perturbations are permitted to depend on this finite-volume complement gap.

## 2. Exact quadratic scalar term in the low Schur matrix

Use \(H=\gamma_5D_W\) and compress within the zero-spatial-momentum time-translation sector containing \(p_0=\eta\). Let \(P\) project onto \(v_+\Pi_+\) at \(p_0=\eta\) and \(Q\) be the complementary projection within that sector. Let
\[
 K=P H P-PH Q(QHQ)^{-1}Q H P
\tag{2}
\]
be its \(2\times2\) low Schur matrix at zero. It is Hermitian and analytic in a neighborhood of the base.

At first order in \(a,b\), application to \(P\) moves only to color \(e_3\), spin \(\Pi_+\), and momentum \(p_0=h\). To check the temporal vertex, use the forward variation \(e^{ip_0}\delta R_0(q)\) and backward variation \(e^{-i(p_0+q)}\delta R_0^T(q)\), including the two spin projections. The color expression \(e(q(t+1/2))\times v_+=i e^{iq(t+1/2)}e_3/\sqrt2\) gives its momentum and phase. The corresponding \(D_W\) vertices from the parameters \(a,b\) respectively are
\[
 V_0=\frac{\sin(h/2)+i\gamma_0\cos(h/2)}{\sqrt2},
 \qquad
 V_3=-\frac{\gamma_3}{\sqrt2}.
\tag{3}
\]
The minus sign in \(V_3\) uses the \(\pi/2\) color phase in (1).

The unperturbed \(D_W^{-1}\) restricted to the intermediate neutral spin sector is \(G=(A+i\gamma_0 B)^{-1}\), where
\[
 A=u+1-\cos h+s_\theta^2,\qquad
 B=\sin h+s_\theta^2\cot(q/2).
\tag{4}
\]
Indeed, this neutral block couples spatially only to \(v_+\Pi_-\). The charged diagonal on that block is \(1-\cos q+i\gamma_0\sin q\). The off-diagonal map anticommutes with \(\gamma_0\), and its squared modulus is \(2s_\theta^2\). Eliminating the charged block therefore adds \(2s_\theta^2(1-\cos q-i\gamma_0\sin q)^{-1}=s_\theta^2(1+i\gamma_0\cot(q/2))\) to the neutral diagonal.

On \(\Pi_+\), \(\gamma_5=i\gamma_0\gamma_3\). The second-order Schur term from (3) is
\(-(aV_0+bV_3)^\dagger\gamma_5G(aV_0+bV_3)\).
Each pure quadratic term has zero scalar part, since \(\gamma_5G=(iA\gamma_0\gamma_3-B\gamma_3)/(A^2+B^2)\) and multiplication by either pure vertex and its adjoint produces only traceless spin matrices. The direct pure quadratic terms of \(PHP\) are also traceless: a term from one link has spin dependence only \(I,\gamma_0\) or \(I,\gamma_3\) before multiplication by \(\gamma_5\). There is no direct mixed term because the two perturbations act on different links. Multiplying (3) therefore gives the following exact coefficient of \(ab\) in \(\tfrac12\operatorname{tr}K\):
\[
 \rho=
 \frac{\cos(h/2)A-\sin(h/2)B}{A^2+B^2}
 =\frac{u\cos(h/2)-s_\theta^2\sin(\eta/2)/\sin(q/2)}{A^2+B^2}.
\tag{5}
\]
For \(q=6\eta\), since \(s_\theta^2=2u-u^2\), its numerator is positive and asymptotic to \(2u/3\). Its denominator is comparable to \(u^2/q^2\) when \(q^2=o(u)\), so \(\rho\asymp q^2/u>0\).

## 3. Analytic exact crossing at fixed prescribed mass

The first derivatives of the traceless part of \(K\) in the three real controls \(\lambda,\beta,\gamma\) are \(\gamma_5,-i\gamma_5\gamma_0,-i\gamma_5\gamma_3\), respectively. They give three independent Pauli directions on \(\Pi_+\). The first derivatives in \(a,b\) vanish by their nonzero momentum transfer. The real implicit-function theorem therefore gives unique analytic small controls in terms of \(a,b,r\) for which
\[
 K=\varphi(a,b,r)I+r\gamma_5 .
\tag{6}
\]
All direct first derivatives of its scalar part vanish. Formula (5) yields \(\varphi(a,b,r)=\rho ab+O_N((|a|+|b|)^3+(|a|+|b|)|r|+r^2)\). Set \(a=\varepsilon,\ b=\varepsilon/2\). Another real implicit-function theorem gives a simple solution
\[
 r=\varphi(\varepsilon,\varepsilon/2,r)
   =\rho\varepsilon^2/2+O_N(\varepsilon^3)>0
\tag{7}
\]
for sufficiently small \(\varepsilon>0\) at that fixed \(N\). The three controls are \(O_N(\varepsilon^2)\). The two eigenvalues of (6) are then \(0,2r\), and the zero spin component inside \(P\) is the \(\gamma_5=-1\) line. Changing \(r\) through this value while keeping \(a,b\) fixed changes the zero eigenvalue of (6) to first order with derivative \(-1+O_N(\varepsilon)\).

The ordinary adjoint Wilson charge symmetry maps this sector to its conjugate. For example in a Hermitian gamma representation with \(\gamma_0,\gamma_2\) real and \(\gamma_1,\gamma_3\) purely imaginary, take \(\mathcal J=\mathcal B\) followed by complex conjugation, with \(\mathcal B=\gamma_1\gamma_3\). It commutes with \(H\) for real adjoint links, its square is \(-I\), and it reverses the temporal translation eigenvalue. Thus there is one additional zero in the conjugate sector, and every other state remains gapped at fixed \(N,\varepsilon\). The rank-two zero has a simple real Pfaffian sign crossing. Indeed the determinant of the skew Majorana matrix is the square of its oriented Pfaffian; Schur elimination in the two coupled sectors makes that square equal to \((\varphi-r)^2\) times an analytic nonzero factor locally at (7). The Pfaffian is real in the fixed orientation and crosses at first order. The links in (1) remain at distance \(O(\sqrt u)\) from identity and have plaquette chord \(O(u)\), by further decreasing \(\varepsilon\) at fixed \(N\) if necessary.

## 4. First complete clover projections on the crossing kernel

Use quaternion imaginary-part units for the clover components, namely the mean of the four leaves' imaginary parts. The standard generator components multiply each row below by the same constant two. Let \(\psi\) have unit spin norm on \(\Pi_+\) and \(\gamma_5=-1\), and let \(\phi_+\) be the normalized full-volume zero mode continued from \(N^{-2}e^{i\eta t}v_+\psi\). The first-order correction at momentum \(h\) has neutral spin component
\[
 w_+=-G(aV_0+bV_3)\psi
\tag{8}
\]
and a \(v_+\Pi_-\) component found by the charged elimination in (4). The normalization correction has order \(O_N(\varepsilon^2)\). Since \(\gamma_3\psi=i\gamma_0\psi\), equation (8) and (4) give, for \(a=\varepsilon,\ b=\varepsilon/2\),
\[
 w_+=-\frac{a-b}{\sqrt2\,B}\psi+o_N(\varepsilon q/u),
 \qquad B\sim 2s_\theta^2/q.
\tag{9}
\]
Here the little \(o_N\) describes the first-order coefficients under \(q=6\eta\), \(u\to0\), \(q^2=o(u)\), and the Taylor remainders in \(\varepsilon\) at each fixed \(N\) are separately \(O_N(\varepsilon^2)\).

At the base the magnetic \(12\) clover is \(s_\theta^2e_3/2\). The \(0i\) clovers for \(i=1,2\) are \((\sin\eta\,s_\theta/2)(e_3\times e_i)\), by averaging the four oriented commutators of two perpendicular quaternion rotations. The leading base magnetic coupling to \(v_+\psi\) vanishes by color, and the base electric coupling vanishes because \((i\gamma_1-\gamma_2)\psi=0\). The following are the first nonzero terms, after factoring out \(N^{-2}e^{iht}\) for the displayed components.

- The magnetic term comes from the \(12\) clover on \(w_+\) and is \(i(s_\theta^2/2)w_+\). The direct new \(i3\) clovers differentiate to a constant times \(J_i e(qt+\pi/2)\), which is along \(e_3\) for \(i=1,2\); their contraction against \(v_+\) is zero.
- The base \(01,02\) electric clovers on the induced \(v_+\Pi_-\) component give \(\sin\eta\,s_\theta^2\gamma_0(1-\cos q-i\gamma_0\sin q)^{-1}w_+\). This follows by using their kinetic combination \(\gamma_0(i\gamma_1-\gamma_2)\) and the same charged elimination as in (4).
- The direct \(03\) clover is, to first order in \(b\), \(b(R_0 e(q(t+1)+\pi/2)-R_0^{-1}e(q(t-1)+\pi/2))/4\). This is the exact derivative of the four leaves. Its contraction with \(v_+\) and \(\gamma_0\gamma_3\) gives \(-ib\sin h\,\psi/(2\sqrt2)\) in the factored units. The temporal-link perturbation cannot contribute to this plane at first order because \(R_3=I\) at the base.
- The direct temporal-link perturbations of \(01,02\) have contraction against \(v_+\) of order \(O(a|\theta|(|\eta|+|q|))\), hence \(o_N(\varepsilon\eta)\). To see this, the derivative of the four-leaf clover is smooth in \(\theta,\eta,q\) after extracting either time harmonic. At \(\theta=0\) these clovers are the identity for every temporal link. At \(\eta=q=0\) their derivative is the difference of the adjoint forward and backward spatial rotations applied to the perturbing transverse color, divided by four up to sign. It is along \(e_3\), so its contraction is zero. The mixed mean-value bound gives the claimed order. Constant compensators are quadratic in \(\varepsilon\).

Consequently the positive-sector physical spinor source amplitudes have leading terms
\[
 \begin{aligned}
 \chi^B[\phi_+](t)&=N^{-2}e^{iht}
       \left(-\frac{i(a-b)q}{4\sqrt2}\psi\right)+\text{error},\\
 \chi^E[\phi_+](t)&=N^{-2}e^{iht}
       \left(-\frac{i(a\eta+bq)}{2\sqrt2}\psi\right)+\text{error}.
 \end{aligned}
\tag{10}
\]
The first-order errors are \(o_N(N^{-2}\varepsilon\eta)\). They have only the time frequencies \(\eta\pm q\), so their central time differences are \(o_N(N^{-2}\varepsilon\eta^2)\). The nonlinear errors and their time differences are \(O_N(\varepsilon^2)\) at fixed \(N\). Thus after taking \(N\) large and then \(\varepsilon\) sufficiently small at each \(N\), the magnetic and electric overlaps in (10) have the same nonzero leading phase and chirality. In units of \(-i\varepsilon N^{-2}e^{iht}\psi\) their respective coefficients are \(3\eta/(4\sqrt2)\) and \(2\eta/\sqrt2\), and the full \(\chi\) coefficient is \(11\eta/(4\sqrt2)\). The two current overlaps use \(T_0=\gamma_0\chi^E\) and \(S_0=\gamma_0(\chi^B-\chi^E)\), so both are also nonzero to leading order.

## 5. Nonzero Berezin pair and sign of the two-trace determinant

Take \(C=\gamma_0\gamma_2\) in the above representation, so that \(C^T=-C\), \(\mathcal B^TC=\gamma_5\) and \(C\mathcal B=-\gamma_5\). Write \(\phi_-=\mathcal J\phi_+\). At a simple rank-two crossing the complete Gaussian Pfaffian-minor matrix is
\[
 \ell\bigl(\phi_+\phi_-^T-\phi_-\phi_+^T\bigr)
\tag{11}
\]
for one real \(\ell\ne0\). In fact for \(H\) the matrix \(\operatorname{Pf}(CD_W)H^{-1}\) tends to \(\ell\) times the orthogonal kernel projection, as seen by approaching the simple crossing from either side. Multiplying it by \(\gamma_5 C^{-1}=-\mathcal B\) gives (11), which by polynomial continuity is the original complementary minor at the singular configuration. Up to its orientation, \(|\ell|\) is the product of one absolute eigenvalue from each nonzero Kramers pair. In particular it contains the other low eigenvalue \(2r+O_N(\varepsilon^3)\).

For complete original source images \(\Phi[\phi_+](t)\) and \(\chi[\phi_+](0)\), the two spin traces of (11) are \(2\ell\) times the real parts of the corresponding inner products with \(\gamma_5\) and \(\gamma_5\gamma_0\), respectively. This follows by substituting \(\phi_-=\mathcal B\bar\phi_+\), using the real curvature coefficients and \(\mathcal B^T C=\gamma_5\). The spatial sum multiplies these homogeneous products by \(N^3\). Put \(C_* =11\eta/(4\sqrt2)\), \(E_* =2\eta/\sqrt2\) in quaternion component units. With \(t=N/3\) and the original half forward-minus-backward derivative, (10) gives the leading pointwise unnormalized components
\[
 \begin{aligned}
 \widehat c_1/\ell&=-2\varepsilon^2 C_*^2\cos(ht)/N,\\
 \widehat\tau_2/\ell&=2\varepsilon^2 C_*E_*\sin h\sin(ht)/N .
 \end{aligned}
\tag{12}
\]
Their relative errors tend to zero as \(N\) increases and then \(\varepsilon\) is taken sufficiently small for that \(N\). The components \(\widehat c_2/\ell\) and \(\widehat\tau_1/\ell\) are lower order at their respective scales, because \(\gamma_0\) switches \(\gamma_5\) chirality. Here \(ht=7\pi/3\), so \(\cos(ht)=1/2\), \(\sin(ht)=\sqrt3/2\), and \(\sin h>0\) at sufficiently large \(N\). Thus the determinant \(\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1\) is strictly negative, of size comparable to \(\ell^2\varepsilon^4/N^7\) for fixed \(N\) and sufficiently small \(\varepsilon\). Switching back to the pinned clover generator units multiplies the determinant by a common positive constant. Because the gauge-background Berezin coefficients in (11) are polynomial, this strict sign persists in a neighborhood that straddles the Pfaffian zero.

The accompanying replay checks (5), solves the exact reduced compact crossing, and replays all four clover leaves, the two spin traces and the two physical time shifts for \(N=27,45,81\). The proof above provides the large-\(N\) regime and the generic fixed-volume full complement. It does not estimate the Haar weight of these neighborhoods.

## 6. The physical absolute-Pfaffian law has a nonzero local inverse-square tail

There is a stochastic consequence at each finite volume of the theorem. Let \(p(U)\) be the original oriented Pfaffian on the full compact link manifold and \(U_*\) one crossing. The nonzero derivative in the analytic crossing path implies \(dp(U_*)\ne0\) in the full link space. In a smooth local product chart write \(s=p(U)\), with the other coordinates denoted by \(y\). The pure gauge weight and the Haar density combine to a smooth strictly positive density \(w(s,y)\). Under the original absolute-Pfaffian probability its local density is \(Z_{\rm abs}^{-1}|s|w(s,y)\). Restrict to a compactly supported nonnegative smooth test \(f\) in this chart with \(f(U_*)>0\).

For either \(O=c_1\) or \(O=\tau_2\), write \(A_O=\widehat O\) for the complete Berezin polynomial and \(Y_O=A_O/p\) on the nonsingular set. By (12), \(A_O(U_*)\ne0\). Changing variables from \(s\) to \(sR\) in the event \(|Y_O|>R\) and applying dominated convergence in this chart gives the exact local tail constant
\[
 \lim_{R\to\infty}R^2\mathbb E_{\rm abs}
     [f\,\mathbf1_{\{|Y_O|>R\}}]
 =\frac1{Z_{\rm abs}}
    \int f(0,y)\,w(0,y)\,|A_O(0,y)|^2\,dy>0.
\tag{13}
\]
In fact the rescaled integral is over \(|sR|<|A_O(s,y)|\), which stays in a fixed bounded interval by compact support, and the integral of \(|sR|\) over its limiting interval is \(|A_O(0,y)|^2\). Thus the absolute-Pfaffian second moment of either original background channel is infinite, with a logarithmic local divergence. Its first moment is locally integrable. This uses the actual full compact measure even when the chart has very small gauge weight.

The same tail holds for the corresponding low spectral channel obtained by an even separated filter with \(q(0)=1\) and any positive cutoff. Indeed the discarded \(|\lambda|\ge\omega\) part of the original Berezin numerator is \(p\) times a bounded covariance at this fixed \(N,\omega\). Its size is \(O(|s|)\) even if a higher mode crosses the threshold. The exact crossing numerator therefore stays the same in the limit in (13). In particular a mean-square estimate of individual filtered background resolvents on the absolute sea is unavailable, whereas signed averages of their complete Berezin coefficients remain well defined by the polynomial formula.

Likewise, the pointwise determinant of the four individually normalized background coefficients is \(\widehat\delta(U)/p(U)^2\). Its negative part has infinite mean under the absolute-Pfaffian law because \(\widehat\delta(U_*)<0\) and \(\int_{|s|<c}|s|/s^2\,ds=\infty\). Integrating this pointwise determinant against the signed law has both an infinite positive part and an infinite negative part in the same chart. By contrast the physical observable is the determinant of the separately integrated first moments. The singularity concerns the compact inverse moments and does not prevent that physical determinant from existing.

The original sources and trace signs are fixed by [the pinned thermal Ward definitions][ward] and [the reflection and spectral identity][reflection].

[ward]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb/n1/research/stage30_20261124/wilson/ward/current_and_ward.md
[reflection]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md
