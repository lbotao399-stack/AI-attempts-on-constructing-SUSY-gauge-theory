# Original X3 absolute normalization on a full thermal link cube

The earlier [unaugmented massless proof](OVERLAP_ACTUAL_ABSOLUTE_ODD_THERMAL_PRESSURE.md) did not contain the true transported terminal or this positive microscopic mass. This extends the pressure bound to that actual augmented mark, removing the cutoff-entropy deficit in the crude \(e^{-C V\log N}\) box for the fixed literal polarized X3 pair, with \(V=N^4\). It does not establish a signed ambient lower. Use the original AP static identity-temporal anchor of X3_NATIVE_WHOLE_FIBER_SIGN_WITHOUT_TAYLOR_0712.md and the full actual \(F_U=D_m(U)+\tau P_U\), with \(m=\kappa/N^2\), \(\tau=O(N^{-1})\), genuine C14 resolution fixed in physical units, and the original two local clover rows. Let \(Z_{\rm abs}\) integrate the absolute value of the original full ordered Pfaffian coefficient times the actual Wilson deficit and collars, using product normalized Haar. Any scalar original coefficient depending polynomially on \(N\) may be kept explicitly or absorbed in the constants below.

## Anchor and global analytic envelope

The genuine static anchor's full AP singular estimate in X3_NATIVE_STATIC_AP_TERMINAL_THERMAL_FIBER_0642.md gives \(s_{\min}(D_{m,*}(p))\ge c(\min(1,|p|)+N^{-1})\). Dyadic shells have \(O(Vr^4)\) momenta for \(r\ge N^{-1}\). Hence the sum of the negative scalar logs of all these singulars is \(O(V\sum_{j\ge0}2^{-4j}(1+j))=O(V)\), including the \(O(\log N)\) very lowest contribution. It follows that the anchor bare Pf modulus is at least \(e^{-C V}\). The true positive terminal does not decrease its modulus: the exact determinant lemma reduces the ratio to \(I+\tau Q_*D_{m,*}^{-1}Q_*^*\), whose additive second term is accretive. Its singular values are at least one. The native divided signed anchor has magnitude bounded below in this specified mark's units, so the literal oriented coefficient \(n_*\) obeys \(|n_*|\ge e^{-C_1V}\). This is stronger than counting the artificial estimate in which every singular value is assigned the same positive-mass floor.

Fix a spanning tree of the original graph with \(V\) sites and \(4V\) links (including the wraps), and use exact tree-gauge Haar disintegration. The gauge factors integrate to one: iteratively solve the site gauge from the root along the tree and translate the non-tree links, preserving their Haar measures. The literal ordered curvature pair, terminal, Pfaffian, collars and Wilson action are gauge invariant; the adjoint gauge transformation has determinant one on the fermion space and is periodic, so the AP sign and actual source frames are preserved. This is done both in the integral and at the anchor. There are \(3V+1\) independent non-tree links. Use fundamental charts on them \(U_e=U_{*,e}\exp(\sum_{a=1}^3 z_{e,a}E_a)\), with \(D=9V+3\) scalar variables and fixed-radius complex polydisc. There is a cutoff-independent radius \(r_0>0\) on which the native local Wilson donor, analytically continued with inverse links and analytic adjoints, retains its defining gapped sign contour. Indeed \(\|H_W(z)-H_W(0)\|\le C\max|z_{e,a}|\) by the sum of finitely many shifts. The resolvent contour gives a bounded genuine holomorphic overlap \(D_m(z)\) there. The Majorana antisymmetry identity extends holomorphically from real link charts.

The original \(Q_U\) and its analytic adjoint use actual paths of length \(O(N)\), so both norms are at most \(e^{CN}\) on this fixed polydisc (polynomial row factors can be absorbed). The update \(\tau Q^\star Q\) has rank at most the number of retained spin-color rows, fixed because the original cell side is proportional to \(N\); no norm bound near one is claimed on complex links. The exact rank-two source update \(z'(uv^{\mathsf T}-vu^{\mathsf T})\), \(|z'|=1\), represents the original ordered row pair. The continued clovers are fixed length, so their packet norms grow at most polynomially in \(N\). A bounded matrix plus a rank-\(r\) update has all but at most \(r\) singulars bounded by the norm of the bounded matrix (restrict min-max to the kernel of the update). Thus the Pfaffian squared for the actual augmented matrix plus the source update is bounded by \(e^{C V+C_rN}\), including if it is singular. Cauchy coefficient extraction in \(z'\) bounds the holomorphic mark \(n\) by \(e^{C_2 V}\) uniformly on the fixed polydisc. If the as-written real contraction is selected, use the holomorphic reflection \((g(z)+\overline{g(\bar z)})/2\) of the ordered coefficient. The same bound holds. No complex inverse of the actual terminal has been assumed.

## Total degree, not per-coordinate degree

Let \(r=c/\sqrt{1+\beta}\) at fixed \(c>0\) and set \(u(x)=n(rx)\) on the entire real cube \([-1,1]^D\). Along each ray \(n(tx)\), \(|t|\le r_0\), the above uniform bound gives by scalar Cauchy the uniform total-degree Taylor approximation \(P_K\):
\[
 |u(x)-P_K(x)|\le 2e^{C_2V}(r/r_0)^{K+1},\qquad P_K(0)=n_*.
\]
The Taylor coefficient in one ray is the homogeneous coefficient of the multivariable analytic expansion. This requires no bound on sums of absolute mixed coefficients.

Let \(L_j\) be normalized Legendre in the probability measure \(dx/2\) on \([-1,1]\). Then \(\sup|L_j|\le \sqrt{2j+1}\), since the usual Legendre polynomial has sup norm one there. Reproduce evaluation at zero for total degree \(\le K\) by
\[
 \mathcal K_{D,K}(x)=\sum_{|\alpha|\le K}\prod_{i=1}^D L_{\alpha_i}(0)L_{\alpha_i}(x_i),\qquad
 \|\mathcal K_{D,K}\|_\infty\le 3^K\binom{D+K}{K}.
\]
Indeed the univariate paired product is bounded by \(2j+1\le3^j\). This yields the \(L^1\) lower
\[
 \mathbb E_{\mathrm{cube}}|u|\ge
   \frac{|n_*|}{3^K\binom{D+K}{K}}-
               2e^{C_2V}(r/r_0)^{K+1}.
\]
Taking \(K=\lceil A V/\log(2+\beta)\rceil\) with a sufficiently large fixed \(A\) makes the error at most half the first term for large \(\beta\). In particular take \(K\le V\) eventually, bound the first term below with \(\binom{D+K}{K}\le2^{D+K}\), and choose \(A\) to dominate that fixed exponent. Thus \(\mathbb E|u|\ge e^{-C_3V}\). A tensor degree bound with the same degree in every coordinate would instead lose order \(V\log V\) and would not yield the stated conclusion.

On the real cube the original charts have Haar density bounded below by a fixed constant per link, every plaquette is \(O(r+N^{-2})\) from identity, the actual collar is bounded below by a fixed positive constant per face, and the real Wilson action is \(O(\beta V(r+N^{-2})^2)=O(V)\). Integrate the actual coefficient to obtain
\[
     \boxed{ Z_{\rm abs} \ \ge e^{-C_4V}(1+\beta)^{-\frac32(3V+1)}. }
\]
This is the absolute normalizer of this particular fixed literal mark, not a bound on its signed integral, a claim that this cube is a nonnegligible fraction, or a bound on an unrelated shell-restricted Ward anchor.

## Actual macroscopic bad stars in this marked absolute law

On the whole real admitted domain the absolute source coefficient has the pointwise upper \(e^{C V}\) (the same rank argument and bounded real donor, now with \(\|P_U\|=1\) and only polynomial physical row norms). The geometric bad-star event in B085_NATIVE_SMALL_CAP_LABEL_MIXTURE_0712.md forces \(E_W\ge\delta V/32\). Using the just-proved lower for the original \(Z_{\rm abs}\) gives this absolute law an exponentially small probability \(e^{-c\beta V}\) of that macroscopic bad event. Unlike the bound in top/vacuum units, this uses the raw source's own normalization. It applies to neither the B08.5 separately shell-restricted anchor denominator nor the signed mean, and does not supply the original mixed refresh energy. No gate or score is claimed.


**Original thermal scale.** Keeping the same source, mass and terminal while using \(\beta/2\) only in a Markov estimate, the native temporal-axial Haar integration gives \(Z_{\rm abs}(\beta/2)\le e^{CV}(1+\beta)^{-9(V-N^3)/2}\). In time-tree gauge retain the actual temporal plaquette branches connecting successive time slices for each of the \(3N^3\) spatial-link chains; drop the closing edges and other nonnegative deficits. Each of the \(3(V-N^3)\) branch links then integrates with the radial \(SU(2)\) factor \(O((1+\beta)^{-3/2})\), and the original absolute source contributes only its global \(e^{CV}\) envelope. Dividing by the actual marked lower just proved yields
\[
 \mathbb P_{{\rm abs},\beta}(E_W>s)
       \le \exp[-\beta s/2+CV+O(N^3\log(1+\beta))].
\]
Hence \(E_W=O(V/\beta)\) with exponentially high probability in the actual terminal-marked absolute law. The expected fraction of original stars failing a fixed geometric collar margin is \(O(\beta^{-1})\) by the same deterministic two-time-edge counting. This gives no lower on the sign or on a fixed small set of rooted cells.

Replay: 1,933 exact total-degree kernel and dyadic-shell checks. The actual analytic and Haar arguments are separate from the finite tests.
