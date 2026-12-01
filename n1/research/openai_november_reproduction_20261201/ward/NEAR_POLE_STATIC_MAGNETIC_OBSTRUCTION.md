# Extended near-pole AP modes with nonzero clover signal and zero electric row

Use the original finite Wilson–Majorana operator and four-leaf fundamental clover, with ordinary AP time and \(\beta_N=4\log N\). This constructs actual link histories at every sufficiently large admitted \(N\), at the **prescribed** negative mass \(m=-x\), \(x=b/\beta_N\), for any fixed \(b>0\), in particular the pole coefficient. It does not change the physical gauge law or tune the mass after choosing independent histories. This is a pointwise obstruction to inferring determinant control from small singular values, extended eigenvectors, ordinary spin balance or Pfaffian sign. It is not a counterexample to an uncut gauge-integrated inequality.

## An exact extended kernel on the original spatial slice

All links are independent of all coordinates. Set \(U_0=U_3=1\), \(U_j=\exp(-i\theta_j\sigma_j)\) for \(j=1,2\), and
\[
 a_1=1-\cos(2\theta_1)=3a/2,\quad
 a_2=1-\cos(2\theta_2)=a/2,\qquad
 d_j=\sin(2\theta_j)=\sqrt{2a_j-a_j^2}.
\]
Here \(a>0\) will be chosen at the given mass. Temporal plaquettes and electric clover are identically trivial; the magnetic clover in plane 12 is nonzero. In quaternion coordinates with the usual cross product, the average of the vector parts of the four positively oriented leaves is \((0,0,2\cos\theta_1\sin\theta_1\cos\theta_2\sin\theta_2)=(0,0,d_1d_2/2)\). This is the exact original four-leaf average, not its linearization. Converting to the original color-component convention multiplies by a fixed nonzero real factor. No other plane contributes.

Let \(\Gamma=\gamma_0\), \(G=\gamma_1\gamma_2\gamma_3\) with \(G^2=-1\), \(G^\dagger=-G\), \(G\Gamma=-\Gamma G\). At zero spatial momentum conjugate the three color spinors by \(S=\mathrm{diag}(\gamma_1,\gamma_2,\gamma_3)\). The exact spatial-volume Wilson block becomes
\[
 M+G K,\quad
 M=\mathrm{diag}(M_1,M_2,M_3),\quad
 (M_1,M_2,M_3)=(-x+a_2,-x+a_1,-x+a_1+a_2),\quad
 K=\begin{pmatrix}0&0&d_2\\0&0&d_1\\d_2&d_1&0\end{pmatrix}.
\]
The conjugation follows by applying \((R_j-R_j^T)/2=d_j J_j\) in colors, with \(J_j v=e_j\times v\), and Clifford anticommutation. The magnetic mark becomes \(F_* G u_3\) for \(u=S\lambda\), with \(|F_*|\asymp d_1d_2\).

Choose \(a=a(x)\) so that
\[
 M_1M_2M_3+M_1d_1^2+M_2d_2^2=0.
\]
The leading rescaled equation with \(a=xk\) is \(k(3k-4)+O(x)=0\), uniformly on a neighborhood of \(4/3\). The derivative there is nonzero; the analytic implicit-function theorem gives \(a=4x/3+O(x^2)\). In particular \(M_1\sim-x/3\), \(M_2\sim x\), \(M_3\sim5x/3\). The nullspace is exactly
\[
 u_1=-(d_2/M_1)G u_3,\qquad
 u_2=-(d_1/M_2)G u_3,\qquad u_3\in\mathbb C^4.
\]
Its normalized color-3 projection is \(L^{-1/2}I_4\), where
\(L=1+d_2^2/M_1^2+d_1^2/M_2^2\asymp x^{-1}\).
The exact kernel is four-dimensional, spatially constant and clover-coupled. Its projected mark Gram is \(|F_*|^2L^{-1}I_4\asymp x^3 I_4\).

The eight other singular directions in the spatial-zero block have gap \(\gtrsim\sqrt x\), since \(K\) has eigenvalues \(0,\pm\sqrt{d_1^2+d_2^2}\), with \(M=O(x)\). On the **actual AP** frequency \(k_0=\pi/N\), the perturbation to the Hermitian Wilson block \(H=\gamma_5D\) has norm \(O(1/N)\). Thus this genuine spectral fiber has four eigenvectors of \(|H|\le 4/N\), and its low projector differs from the spatial kernel projector by \(O(1/(N\sqrt x))\) in norm. This follows from the hard gap and the usual Hermitian subspace perturbation bound, or by bounding the projection of each of the four orthonormal kernel vectors onto the hard eigenspace. All the AP soft modes are full-box plane waves in this translation-invariant history. The projected magnetic mark Gram in this AP fiber is \(|F_*|^2 L^{-1} I_4+O(x^{3/2}/N)\), relatively asymptotic to a nonzero scalar identity at the pole. This is spin balance of an actual **one-particle Wilson spectral fiber**, not a claim about the full integrated native transfer weights.

## Full Pfaffian sign and separated current, not just a Rayleigh vector

In fact all static histories with \(U_0=1\) have positive physical AP Pfaffian in the given cap. For any spatial static operator \(D_{\rm sp}\), \(\Gamma(D_{\rm sp}+1-\cos k_0)\) is Hermitian: the Wilson scalar part is Hermitian and commutes with \(\Gamma\), and the spatial skew part anticommutes. Hence \(\Gamma D(k_0)=\Gamma(D_{\rm sp}+1-\cos k_0)+i\sin k_0\) is invertible when \(\sin k_0\ne0\). The AP set excludes zero, and if it contains \(\pi\), the real Wilson part at that temporal frequency is \(\succeq(m+2)I>0\). It follows that the actual full Majorana skew Pfaffian cannot cross zero while deforming the static spatial links to identity, then deforming to a positive mass. The oriented sign is therefore positive. The same reasoning works for spatially varying static links.

To verify a genuine separated readout, let \(z=e^{ik_0}\), \(A_j=1+M_j\). In the above transformed variables the temporal additions are \(1-\cos k_0-i\sin k_0\Gamma\). Eliminate colors 1 and 2. Their coupling is \(d_2G,d_1G\) to color 3. The \(\Gamma=+1\) scalar Schur complement on color 3 is exactly
\[
 S_+(z)=A_3-z+\frac{d_2^2 z}{A_1z-1}
                    +\frac{d_1^2 z}{A_2z-1},
 \qquad S_-(z)=S_+(z^{-1}).
\]
The retained denominator, without dividing by any vanishing Pfaffian, is the cubic
\[
 P(z)=(A_3-z)(A_1z-1)(A_2z-1)
       +z[d_2^2(A_2z-1)+d_1^2(A_1z-1)] .
\]
The two Schur formulas are valid at the AP sample points; the rational continuation supplies their poles. \(P(1)=0\) holds exactly. At \(z=1+\sqrt x\,y\), the scaled cubic \(x^{-3/2}P(z)\) tends coefficientwise to \(-y^3+(16/3)y\). Its three simple real roots therefore give \(r_0=1\) and \(r_\pm=1\pm\sqrt{16/3}\sqrt x+O(x)\), all positive and simple. No numerator pole cancellation occurs: \(N(z)=(A_1 z-1)(A_2 z-1)\) is nonzero at each. In the partial fraction
\[
 \frac{1}{S_+(z)}=\sum_{j\in\{0,+,-\}}\frac{R_j}{1-z/r_j},
 \quad R_j=-\frac{N(r_j)}{r_j P'(r_j)},
\]
we have \(R_0=L^{-1}>0\), because \(S_+'(1)=-L\). At either hard root \(N(r_\pm)>0\) and \(P'(r_\pm)<0\) for small \(x\), so \(R_\pm>0\) as well.

The original AP factor and both arcs are exact: for temporal shift \(T\) with \(T^N=-1\),
\[
 (1-T/r)^{-1}=(1+r^{-N})^{-1}\sum_{j=0}^{N-1}r^{-j}T^j.
\]
On a separation \(1\le t<N\), the two orientations consequently give \(g(t)=\sum_j R_j r_j^{-t}/(1+r_j^{-N})\) and \(-g(N-t)\). The magnetic bivector is anti-Hermitian and commutes with \(\Gamma\) before the spatial block conjugation; the original Clifford adjoint thus yields the ordinary current proportional to the **sum** \(|F_*|^2[g(t)+g(N-t)]>0\), and the other spinor trace proportional up to a fixed sign to the difference. The resulting ordinary folded measure has positive equal-gap weight \(|F_*|^2R_0\) and two positive hard-gap weights at \(|\log r_\pm|\asymp\sqrt x\). In particular at \(t=N/3\), the ordinary readout is \(\asymp x^3\); the ordinary current is not a delta supported at the marked site. The hard contribution is exponentially smaller than the zero-gap term in \(N\sqrt x\).

The Wronskian of these full fixed-history scalar readouts is strictly positive at each such \(N\), even though it is exponentially small at the macroscopic lag. Apply the same ordinary spin disintegration as in near_pole_three_lag_ward_window.md to this explicit positive elementary measure: its covariance of \(\sinh e\) and \(\tanh[(N/2-t)e]\) is strictly positive, using the equal-gap weight and a hard-gap weight. An overall convention sign on the other reader cancels out of \(c_1 D c_1\). The sign convention of the ordinary row is the original positive magnetic one. The electric row \(\tau\) is **identically zero**, as every time-space plaquette is identity. Therefore the pointwise products give
\[
 W(U)>0,\qquad p(U)=\delta(U)=0
\]
with both source arcs and the positive Pfaffian intact. By continuity there are positive-Haar-measure neighborhoods at this mass with \(W(U)>0\), positive Pfaffian, and arbitrarily small \(|\delta(U)|/W(U)\). This rules out any positive uniform **pointwise** guard based solely on Pfaffian sign and nonzero W, even when a genuine clover-coupled extended Wilson soft mode exists.

The action of the exactly static field has \(1-\tfrac12\operatorname{tr}U_{12}=a_1a_2/2\) on its only nonflat plaquette plane, so the Wilson exponent costs \(\Theta(\beta_N N^4 x^2)\); no entropy or signed-history lower is inferred from it. Moreover the original determinant is formed from **two independently integrated rows**, not from the pointwise determinants. The constructed retained weight at zero gap dominates; it does not meet a macroscopic positive-gap midpoint-ratio margin. Consequently it neither contradicts an actual integrated sign theorem nor supplies B08 tuning, a physical guard or a score increase.

## Strengthening: positive macroscopic gap and polynomial W, still zero electric row

Keep the prescribed mass and the tuned first two links above. Change only the spatial third link to \(U_3=\exp(-i\theta_3\sigma_3)\) with \(d_3=\sin(2\theta_3)=\alpha/N\), \(\alpha>0\) fixed and \(a_3=1-\cos(2\theta_3)=O(N^{-2})\). The full Pfaffian is still positive, since the history is static with \(U_0=I\). The electric clover is still zero exactly. The extra four-leaf magnetic coefficients are \(O(d_3\sqrt x)\) and remain in the readout.

Use the transformed Hermitian spatial operator \(B_s=\Gamma D'_{\rm sp}\) (where \(D'=SDS\)). Its unperturbed kernel is parametrized by the isometry
\[
 Q u=L^{-1/2}(-b_1G u,-b_2G u,u),\qquad
 b_1=d_2/M_1,\quad b_2=d_1/M_2 .
\]
In these transformed variables the spatial skew term added by the third link is \(d_3G K_3\) where \((K_3)_{12}=(K_3)_{21}=1\), and the remaining third-link Wilson term is \(O(N^{-2})\). Direct Clifford multiplication gives
\[
 Q^\dagger\Gamma G K_3 Q=k_x\,\Gamma G,\qquad
 k_x=-2 b_1 b_2/L\longrightarrow\sqrt3/2 .
\]
The matrix \(\Gamma G\) is Hermitian with eigenvalues \(\pm1\), each twice, and anticommutes with \(\Gamma\).

For complex \(z\) near 1 put
\[
 B(z)=\Gamma D'(z)=B_s+
  \left(1-\tfrac{z+z^{-1}}2\right)\Gamma
  -\tfrac{z-z^{-1}}2 I.
\]
Let \(q=\alpha\sqrt3/2>0\) and \(z=1+\zeta/N\). The native spatial hard block of \(B_s\) remains separated by \(c\sqrt x\). In the block decomposition given by \(Q\) and its orthogonal complement, its Schur complement uniformly on bounded \(\zeta\) equals
\[
 B_{\mathrm{eff}}(z)=
 \frac{k_x\alpha\,\Gamma G-\zeta I}{N}
       +O(N^{-2} x^{-1/2}).
\]
The time term linear in \(\zeta\) is scalar and has no off-diagonal blocks; the hard Schur correction costs \(O(N^{-2}x^{-1/2})\), and the symmetric temporal term costs \(O(N^{-2})\). All these are controlled in the original finite spatial-zero block. If \(A\) denotes the full transformed magnetic clifford row, then
\(A Q=(F_*/\sqrt L)G+O(\sqrt x/N)\).
Writing \(B_*=|F_*|^2/L\asymp x^3\), the full Schur inverse implies
\[
 \frac{A B(z)^{-1}A^\dagger}{N B_*}
   \longrightarrow G(q\Gamma G-\zeta I)^{-1}G^\dagger
\]
uniformly on small fixed contours around \(\zeta=\pm q\). Indeed the effective outer rows differ from \(AQ\) by \(O(x\,d_3/\sqrt x)\); the hard direct term has norm \(O(x^{3/2})\), negligible compared to \(NB_*\).

### Control of the AP coefficient, including the tails and the spin derivative

Take the annulus with positive radii \(1\pm c_0\sqrt x\), for sufficiently small fixed \(c_0>0\). At \(d_3=0\) the determinant on this annulus boundary is \(P(z)^2P(z^{-1})^2\), because the four three-color spin sectors group into two copies for each temporal sign. More explicitly, the equal multiplicity is two per sign, each three-color determinant is \(z^{-2}P(z)\) or its reciprocal version, and the \(z\) powers cancel. Each factor \(|P|\) is at least \(c x^{3/2}\) there, by the already established three roots. Adjugates are uniformly bounded, so the inverse norm is \(O(x^{-6})\) on both circles. The \(O(1/N)\) third-axis change cannot overturn that bound, since \(N x^6\to\infty\), and the number of determinant zeros in this annulus is preserved by this homotopy. At \(d_3=0\) there are exactly four zeros counted with multiplicity, all at 1. The low Schur expansion puts two near each \(1\pm q/N\) after the third-axis change and excludes any other annular pole.

The two clusters in fact lie on the positive real axis. For real positive \(z\), \(B(z)\) is Hermitian, with
\[
 B'(z)=-\tfrac{1+z^{-2}}{2}I-\tfrac{1-z^{-2}}2\Gamma
       \preceq -\min(1,z^{-2}) I .
\]
The full inertia jumps by two over a small real interval around each limiting cluster, from the low Schur expansion while the hard inertia is unchanged. Strictly decreasing eigenvalues and the total multiplicity count show all zeros there are real. At any such zero, (B^{-1}) has only a first-order pole with negative semidefinite matrix residue: in the zero eigenspace its derivative is strictly negative and the hard complement is invertible. Thus arbitrarily near paired poles do not invalidate the calculation.

For the full original Fourier coefficient at \(t\) use the AP roots \(z^N=-1\) and residue weight \(z^{t-1}/(1+z^N)\). At an AP root the residue is \(-z^t/N\) times the matrix symbol. The annular residue theorem expresses the physical coefficient as the sum of **both** soft-cluster contour contributions minus the annulus boundary terms. The inner radius costs \(e^{-c t\sqrt x}\), the outer costs \(e^{-c(N-t)\sqrt x}\), times a polynomial in \(x^{-1}\). This controls the exact AP coefficient without discarding the reverse propagation. The centered time difference multiplies the integrand by \((z-z^{-1})/2\); the same outer estimates are negligible even relative to \(B_*/N\).

Since the magnetic spin row commutes with physical \(\Gamma\) before transforming the input, in the present variables its full propagating matrix is \(-A B(z)^{-1}A^\dagger\Gamma\). Thus \(c_2\) reads \(-\operatorname{tr} A B(z)^{-1}A^\dagger\), while \(c_1\) inserts one extra \(\Gamma\) in that trace. On the soft contours the AP residue weight tends to \(e^{s\zeta}/(1+e^\zeta)\), \(s=t/N\), the measure \(dz=d\zeta/N\) pays the factor \(N\), and \(\operatorname{tr}(\Gamma G\Pi_\pm G^\dagger)=0\) for the two spectral projections \(\Pi_\pm\) of \(\Gamma G\). Consequently, writing \(H_q(s)=\cosh[(1/2-s)q]/\cosh(q/2)\), the actual fixed-history readouts satisfy
\[
 \frac{c_2(t)}{B_*}\to 2H_q(s),\quad
 \frac{N D c_2(t)}{B_*}\to 2H_q'(s),\quad
 \frac{c_1(t)}{B_*}\to0,\quad
 \frac{N D c_1(t)}{B_*}\to0 .
\]
Here the spin factor two is for the unnormalized trace reader; a common positive current convention multiplies all by the same fixed factor. These hold at the actual \(s=1/3\) and at the midpoint (or integer rounding thereof). At \(s=1/3\), \(H_q>0\) and \(H_q'<0\). Both scaled time arcs enter \(H_q\). The fixed-history midpoint ratio approaches \(1/\cosh(q/6)<1\), the low leading spin residue is balanced, and the physical fixed-history Wronskian is genuinely polynomial:
\[
 W(U)=c_1D c_1-c_2D c_2\asymp B_*^2/N\asymp x^6/N>0,
 \qquad p(U)=\delta(U)=0.
\]
The two soft clusters sit at cutoff energy asymptotic to \(q/N\); the hard analytic contribution is superpolynomial at the requested separation. This is a stronger pointwise obstruction than the zero-frequency example, even at the simultaneous ordinary spin/midpoint/derivative scale of the low-band guard. It is still a prescribed, static gauge history, not a construction of the signed uncut ensemble. In particular a true proof of the physical determinant must use a lower or signed comparison involving temporal gauge fluctuations in the integrated electric mark. None of these static fields is a score increase.

### A quantitative positive-measure neighborhood of the pointwise failure

The construction is not relying on a measure-zero exception to a purported almost-everywhere pointwise bound. In the full original link space put a uniform fundamental link-ball radius \(\varepsilon=c x/N^3\) around the preceding three-axis history, with fixed sufficiently small \(c>0\). Spatially normalized clover spin rows (using the original zero-momentum sums) have operator norm \(O(x)\) there and change by \(O(\varepsilon)\), while the electric row has norm \(O(\varepsilon)\). These follow by telescoping the four unitary links in each leaf and the spatial \(\ell^2\) norm of the normalized vector of local coefficients. The center full Dirac inverse has norm \(O(N)\) by the \(\Gamma D(k_0)\) Hermitian argument, and the Wilson operator changes by \(O(\varepsilon)\) in norm, uniformly in the number of links, by bounded nearest-neighbor incidence. Resolvent stability thus gives \(\|D(U)^{-1}\|=O(N)\) and difference from the center inverse \(O(N^2\varepsilon)\). It also proves positivity of the Pfaffian throughout the connected ball (interpolate links along geodesics).

Every conditional \(c_i\) and its centered difference at the fixed marked lags changes by at most \(O(x^2N^2\varepsilon+xN\varepsilon)=O(cx^3/N)\). At the center \(c_2\asymp x^3\), \(g=-Dc_2\asymp x^3/N\), \(c_1=o(x^3)\), \(Dc_1=o(x^3/N)\). Choosing \(c\) small preserves \(W(U)\gtrsim x^6/N\) throughout the ball. For the complete electric readout \(|\tau_i|\lesssim \varepsilon x N\), again using the exact conditional full inverse and both odd source time shifts. Uniformly on this open set,
\[
 \frac{|\delta(U)|}{W(U)}
 \lesssim \frac{\varepsilon N^2}{x^2}
 = O\!\left(\frac{c}{Nx}\right)\longrightarrow 0 .
\]
Hats at fixed history give the same ratio, because both products multiply by the same positive \(\operatorname{Pf}(U)^2\). The positive-Haar-density link ball has volume at least \((c'\varepsilon^3)^{4N^4}\). Its bare gauge action exponent is \(O(\beta_N N^4(x^2+\varepsilon))\), and its Pfaffian floor follows from the \(c'/N\) full singular-value floor. These give at best an \(e^{-O(N^4\log N)}\) lower size relative to the full partition; there is no competitive ensemble weight comparison. The statement is a quantitative failure of a pointwise guard on an actual open part of the physical regulator, not a proof that the independently integrated physical guard fails.

### The same open neighborhoods are negligible in the true signed normalization

An upper comparison with the actual physical \(Z_N\) is elementary at this very small link radius; it is important not to misread the pointwise obstruction as a contributing ensemble sector. The canonical kinetic-centered positive transfer is \(T=K^{1/2}vF K^{1/2}\) on the Gauss-invariant Hilbert space. (See the original construction used in dressed_thermal_mark_bound.md; a fixed bounded mass convention changes the log by \(O(N^4)\).) Use the normalized gauge-constant, Fock-vacuum vector \(\Omega\), which is Gauss invariant. On a spatial slice of volume \(V_s=N^3\), the constant gauge function has eigenvalue \(k_0(\beta)^{3V_s}\) for \(K\), where \(k_0\ge c\beta^{-3/2}\) by the full Haar ball of link angles at most \(\beta^{-1/2}\). The actual canonical multiplier is \(F=e^R\det(b_{\rm can})\Gamma_{\rm Fock}(b_{\rm can}^{-1})e^{R^\dagger}\). Its vacuum expectation is at least \(\det b_{\rm can}\ge e^{-C V_s}\): the vector \(e^{R^\dagger}\Omega\) has vacuum coefficient one, and the positive number-block-diagonal middle factor has vacuum eigenvalue \(\det b_{\rm can}\). The positive scalar spatial action \(v\) has \(\int v\,dU\ge e^{-C V_s \log(2+\beta)}\) by the product of the same fixed slice link balls; each spatial plaquette angle is at most \(4\beta^{-1/2}\), and its Wilson exponent costs only a fixed constant. It follows directly that
\[
 Z_N=\operatorname{Tr}_{\rm phys} T^N
 \ge \langle\Omega,T^N\Omega\rangle
 \ge \langle\Omega,T\Omega\rangle^N
 \ge e^{-C N^4\log(2+\beta_N)}.
\]
This is a lower bound on the original **signed** partition, not on its absolute-Pfaffian alternative.

The Pfaffian is bounded globally by \(C^{6N^4}\) from the finite Wilson norm, and the scalar Wilson weight is at most one. For the specific above link ball \(\mathcal U_\varepsilon\), each of its \(4N^4\) factor balls has Haar measure at most \(C\varepsilon^3\). Therefore
\[
 0\le\frac1{Z_N}\int_{\mathcal U_\varepsilon} dU\,
              e^{-\beta_N S_g}\operatorname{Pf}(U)
 \le \exp[-36N^4\log N+O(N^4\log\log N)].
\]
All the same ball's normalized one-history marked integrals admit this bound times a polynomial, by the conditional inverse and row bounds already proved. This exclusion applies only to the chosen link balls (including their gauge orbit images only with a separate covering estimate), not to all small electric fields or all collective extended modes. It quantitatively distinguishes a uniform pointwise implication, which fails, from a physical normalized estimate, which could still hold after integrating the time-dependent fluctuations.

The comparison can be made gauge invariant and enlarged to **all** static spatial link histories with trivial temporal links, not just the constructed examples. A sup-norm \(\varepsilon\)-net of \(SU(2)\) has size at most \((C/\varepsilon)^3\) by its three-dimensional compact Haar chart. Give all \(N^4\) site gauge transformations and all \(3N^3\) spatial static links separate such nets. The gauge action on a link is uniformly Lipschitz in its two endpoint transformations and its link in this norm, so the gauge-saturated static \(\varepsilon\)-collar is covered by at most \((C/\varepsilon)^{3N^4+9N^3}\) unrestricted original product link balls of radius \(C'\varepsilon\). Its Haar measure is at most \(e^{C''N^4}\varepsilon^{9N^4-9N^3}\). Using the same true signed partition lower and absolute Pfaffian ceiling, the absolute signed-law mass of this enlarged collar at \(\varepsilon=cx/N^3\) is bounded by
\[
 \exp[-27N^4\log N+O(N^4\log\log N)].
\]
The same holds for complete two-source marked integrals up to a polynomial: the Pfaffian minors are globally bounded by powers of the original Wilson norm even at zeros, and the clover row norm and the number of normalized aligned spatial contractions are polynomial. This does not control a collar of time-dependent fields with only a small electric *current* or a small electric–magnetic covariance. It rules out using neighborhoods of any exact static history as the dominant source of a physical common zero; it does not show that true temporal fluctuations generate a positive transverse determinant.
