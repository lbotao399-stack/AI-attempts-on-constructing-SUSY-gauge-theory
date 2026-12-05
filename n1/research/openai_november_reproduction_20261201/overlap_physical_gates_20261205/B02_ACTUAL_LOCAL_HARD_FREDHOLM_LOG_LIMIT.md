# Actual local hard contact has a free Fredholm logarithm without a global center

Keep the genuine original massless AP vacuum on the canonical \(N=32\cdot3^j\) torus at \(\beta=4\log N\). Let the scalar estimating contact \(J^2\) be an exponential mask around the fixed finite cut patch of the true rooted-source comparison; \(J(x)=e^{-\kappa d(x,S_R)}\). Let \(P=P(U)\) be the unchanged, actual fixed-rank chiral positive-half source projection of that comparison, even when its rows are macroscopic, and use its physical strength \(\xi_b=O(N^{-1})\). All statements concern this original normalized vacuum except for a free Fredholm comparison at the final local limit. No global gauge center, vacuum reweighting, or new bare mass is introduced.

## 1. Same-vacuum trace-class removal of the cap in the controlled band

On original invertible vacuum fibers, \(A=D^\dagger D\) and \(K_0=D^{-1}-1=-(D-D^\dagger)/(2A)\) is anti-Hermitian by the exact GW relation. Let
\[
 K^{\mathrm{hard}}_\eta=\mathbf 1_{\sigma(D)\ge\eta}K_0,\qquad
 K^{\mathrm{sm}}_u=-(D-D^\dagger)[2(A+u^2)]^{-1},
 \qquad \eta=\beta^{-1/24}.
\]
These commute with \(A\), and each skew spectral modulus at \(\sigma=\sqrt A\) has the expected scale \(1/\sigma\) in the hard band and \(\sigma\sqrt{1-\sigma^2}/(\sigma^2+u^2)\) for the smooth cap. Exact singular fibers have zero original vacuum measure; the capped operators can also be defined there without inverse. For any scalar localized \(M\) with \(\operatorname{Tr}M^2=O_R(1)\), the same-history anti-Hermitian difference \(L=K^{\rm hard}_\eta-K^{\rm sm}_u\) obeys
\[
 \|MLM\|_1\le \operatorname{Tr}(M|L|M).
\]
Indeed split its polar unitary and \(|L|^{1/2}\) and use Schatten Cauchy–Schwarz; normality gives the two equal Hilbert–Schmidt norms. Under the original AP vacuum, translated diagonal site traces coincide (moving the seam is a local sign conjugation), so its mean is bounded by \((\operatorname{Tr}M^2/V)\mathbb E_0\operatorname{Tr}|L|\), with an inessential fixed spin/color factor. There is no independence assumption on the gauge law.

For \(u\ge\eta\), on \(0<\sigma<\eta\) the difference is bounded by \(1/\eta\), with normalized mean count \(O(\eta^4)\) at the known actual moderate Weyl threshold. On \(\sigma\ge\eta\) its modulus is at most \(\min(\sigma^{-1},u^2\sigma^{-3})\). The actual mean Weyl bound at all shell radii at or above \(\eta\) yields, by a dyadic sum,
\[
 \mathbb E_0\|M(K^{\rm hard}_\eta-K^{\rm sm}_u)M\|_1
 \le C_R(\eta^3+u^2).
\]
The part \(\sigma\le u\) costs \(O(u^3)\); the rest costs \(O(u^2)\) including the finite hard endpoint. This only uses the already established \(\eta=\beta^{-1/24}\) same-law count; none below the threshold was inferred. It is stronger than an operator \(O(1/\eta)\) bound on the hard rooted response.

## 2. Free limit of the hard local estimator in the genuine interacting law

For a fixed \(u>0\), \(M K^{\rm sm}_u M\) converges in mean trace norm, up to the actual gauge-adapted local frames, to its free infinite-lattice local counterpart. First truncate the exponential mask to a fixed radius. Its trace-norm error is bounded deterministically by \(\|K^{\rm sm}_u\|\) times its exponentially small Hilbert–Schmidt tail and the fixed total Hilbert–Schmidt bound. Then approximate the gapped Wilson sign and the fixed-\(u\) rational multiplier by finite-hop polynomials with uniform norm error; both steps use only the true Wilson admissibility gap. The remaining localized matrix depends only on a fixed box. Root its actual gauge tree. Each straightened link in this box differs from identity by a finite sum of true plaquette chords, vanishing in first mean under the original \(O(1/\beta)\) per-face second-moment estimate. The AP line is removed locally by its scalar site-sign gauge inside the contractible lifted box; the actual periodic indexing and equilibrium law remain unchanged. The gauge-transported finite matrices therefore converge by telescoping their genuine paths. Let cutoff grow, then remove the polynomial and spatial mask approximation. Finally \(u\downarrow0\) is permitted by the preceding \(O_R(u^2)\) bound and by the same local free Weyl integral. This defines the free localized centered inverse \(M_\infty K_{\rm free}M_\infty\) in trace norm, despite the global free multiplier behaving as \(1/|p|\).

To keep the original physical \(P\) even at the hard estimating stage, put \(W=J^2+\xi_b P\), \(H_W=W(1+W)^{-1}\), and \(M=H_{J^2}^{1/2}\). Then \(H_W\ge H_{J^2}\) and \(\operatorname{Tr}(H_W-H_{J^2})\le \xi_b\operatorname{rank}P\) by the resolvent identity or integrating the positive derivative. Operator monotonicity of the square root gives \(H_W^{1/2}-M\ge0\), hence its square Hilbert–Schmidt norm is at most \(\operatorname{Tr}(H_W-H_{J^2})\) by expanding the square and using positivity of the trace of the product of the difference with \(M\). Both square-root Hilbert–Schmidt norms stay bounded. Consequently
\[
 \|H_W^{1/2}K^{\rm hard}_\eta H_W^{1/2}
                  -M K^{\rm hard}_\eta M\|_1
 \le C_R\eta^{-1}\sqrt{\xi_b\operatorname{rank}P}=o(1)
\]
uniformly even for the macroscopic, gauge-dependent original \(P\). This does not omit \(P\) from the relevant deep part.

For anti-Hermitian trace-class \(X,Y\), the real Fredholm logarithm \(\log|\det(1+X)|\) is 1-Lipschitz in trace norm: interpolate by the anti-Hermitian segment, so the inverse \(1+X_s\) is a contraction throughout, then integrate the trace derivative. We obtain the original-vacuum **\(L^1\) convergence**
\[
 \frac12\log\det(1+W)+
 \frac12\log\left|\det(1+H_W^{1/2} K^{\rm hard}_\eta H_W^{1/2})\right|
 \ \longrightarrow\
 \frac12\log\det(1+J_\infty^2)+
 \frac12\log\left|\det(1+M_\infty K_{\rm free}M_\infty)\right|.
\]
In particular the isolated genuine hard logarithm is finite and asymptotically constant on true thermal exteriors using **local** gauge adaptation only; no covering by globally coherent centers appears.

## 3. What this does and does not buy for the true outgoing source

The original exact \(p_W/p_0\) identity contains \(X_{\rm full}=H_W^{1/2}K_0 H_W^{1/2}\). Writing \(X_{\rm full}=X_{\rm deep}+X_{\rm hard}\), the same anti-Hermitian segment bound gives
\[
 \left|\log|\det(1+X_{\rm full})|
          -\log|\det(1+X_{\rm deep})|\right|
 \le\|X_{\rm hard}\|_1 .
\]
The true vacuum expectation of the right side is \(O_R(1)\), and it is uniformly integrable by the trace-norm convergence above; it no longer costs a deterministic diverging \(1/\eta\) on ordinary histories. This is not an upper bound on the exponential mean of that logarithm, nor on the mean under the rooted **deep** determinant tilt. In particular logarithmic \(L^1\) convergence cannot be exponentiated inside the outgoing raw source pressure without a separate uniform integrability or same-mark argument. The unresolved truly deep contact pressure and any exact-zero raw contributions remain separate. No full B02, score, or GitHub action.


## Higher ordinary-vacuum hard logarithmic moments

The same argument strengthens the hard convergence to \(L^p(\nu_0)\) for every fixed \(1\le p<4\). For any positive weighted spectral reading, Jensen on the finite scalar spectral weights gives
\[
 [\operatorname{Tr}(M|L|M)]^p
 \le (\operatorname{Tr}M^2)^{p-1}\operatorname{Tr}(M|L|^pM).
\]
There is no matrix operator-convexity assumption: diagonalize only the normal difference \(L\), and use its resulting nonnegative scalar diagonal weights from \(M^2\). Translation and the same moderate count therefore give, for the cap error, deep-strip bound \(C_{p,R}\eta^{4-p}\), intermediate bound \(C_{p,R}u^{4-p}\), and hard-band bound \(C_{p,R}u^{2p}\sum_{u\le s\le1\ {\rm dyadic}}s^{4-3p}\). The last tends to zero for every \(p<4\) (at \(p=4/3\) it has only a logarithm). At fixed smooth cap, all finite local approximations have bounded norms, so the local probability/mean convergence used above implies \(L^p\) convergence. The actual macroscopic physical \(P\) replacement estimate on the hard comparison is pointwise \(o(1)\), unchanged. This gives genuine finite moment information on the ordinary-vacuum hard logarithm/error; it still does not imply an exponential moment or any statement under the separate deep-current marked weight.
