# Native high kinetic channels: exact slice bandwidth and Gaussian leakage through spatial Wilson weight

Keep the original heavy AP transfer, gauge projection, coherent convention and all contact signs. The exact cut/source representation uses \(S(U)=v(U)F_\kappa[\mathcal O](U)\) **between** adjacent temporal convolutions, not a guessed square root of a marked insertion. This identifies a quantitative spin transport bound through the actual non-band-limited slice; it isolates but does not supply the current-relative endpoint normalization.

## Exact fermion bandwidth at one varying spatial link

Freeze all other links and let \(u\in SU(2)\) be the varying link. In the original coherent [Berezin source map](../../../team_20261124/c14/canonical_source_metric_20261125/continuation/bilocal_sources/input/source_transfer_theorem.md), expand directly before integrating. Each \(u\)-dependent Wilson slice bilinear uses one Grassmann variable at each endpoint: there are twelve independent variables at either endpoint (six \(\psi\), six \(\bar\psi\)). Hence at most twelve link bilinears can occur in a nonzero monomial, each degree two in the fundamental quaternion. The rest of the coherent-source polynomial has no \(u\)-dependence except its specified coefficient, of fixed degree \(d_{\mathcal O}\) for a retained finite clover/current term. Thus \(F_\kappa[\mathcal O](u)\) is an actual matrix polynomial of degree \(D\le24+d_{\mathcal O}\), independent of volume and with all coincident contractions present. There is no separate degree restriction on \(F_\kappa^{1/2}\) or on an arbitrarily integrated source map.

Let \(F_0=F_\kappa(u_0)\) on an arbitrary fixed reference value \(u_0\) with the same frozen exterior. The finite-link form estimate of the [fixed negative pressure review](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/fixed_negative_mass_pressure_review.md) yields \(e^{-C_\kappa}F_0\preceq F_\kappa(u)\preceq e^{C_\kappa}F_0\). One way to verify is to write \(F=L W L^\dagger\) in its coherent form, \(W=\det B\,\Gamma(2\kappa B^{-1})\), and use the unitary \(F^{-1/2}L W^{1/2}\) to reduce the relative derivative to the scalar determinant derivative, a second-quantized trace-class one-body derivative, and the conjugated annihilation pair derivative and adjoint. They have uniformly bounded norm since varying one link changes \(B,A\) by fixed-rank bounded matrices and \(B\) has uniform spectral floor. Integrating along a shortest bounded link geodesic gives the stated comparison. The exact bounded source map then implies \(\|F_0^{-1/2}F_\kappa[\mathcal O](u)F_0^{-1/2}\|\le C_{\mathcal O,\kappa}\). Because \(F_0\) depends only on frozen links, these left/right fiber factors commute with the kinetic Casimir on the varying link and preserve the exact \(D\)-bandwidth.

## Actual analytic spatial weight gives sublinear Fourier approximation

The affected purely spatial staple factor is \(f(u)=e^{v\cdot u}\), \(s=|v|\le4\beta\); factors independent of this link can be kept exactly. A left quaternion translation reduces \(f\) to \(e^{s\cos\phi}\), without changing link dimensions. Its degree-one-and-up character expansion has coefficient \(2d I_d(s)/s\) on \(\chi_d\), by the Wilson Bessel formula, and \(|\chi_d|\le d\). Truncating dimensions above \(L\) produces a polynomial of degree \(L-1\) with error
\[
 \|f-f_{\le L}\|_\infty
 \le C e^s(1+\beta)^{3/2}
      \exp\!\left[-c\min\{L^2/(1+\beta),L\}\right].
\]
Indeed for \(s\ge1\), the standard entire contour shift bounds \(I_d(s)/e^s\le e^{-s\psi(d/s)}\) and \(s\psi(d/s)\ge d^2/(2\sqrt{s^2+d^2})\). Reserve half the exponent for the tail start; sum \(d^2 e^{-c d^2/(1+\beta)}\) up to \(O(1+\beta)\) and \(d^2e^{-cd}\) after it. For \(0<s<1\) use \(I_d(s)\le e^{1/4}(s/2)^d/d!\), including the \(1/s\) prefactor; \(s=0\) is constant.

Define the locally max-normalized multiplication \(\widehat S=e^{-s}F_0^{-1/2}f F_\kappa[\mathcal O]F_0^{-1/2}\); other independent spatial weights can be attached outside this local estimate. Let \(P_{\le \ell}, P_{\ge J}\) be kinetic dimension projections on this link. SU(2) tensor product addition for quaternion polynomials gives zero transfer for degree \(<J-\ell\). Hence, for \(J>\ell+D+1\),
\[
 \|P_{\ge J}\widehat S P_{\le\ell}\|
 \le C_{\mathcal O,\kappa}(1+\beta)^{3/2}
    e^{-c\min\{(J-\ell-D-1)^2/(1+\beta),\,J-\ell-D-1\}}.
\]
No analytic estimate on a fictitious square root of \(F[\mathcal O]\) is needed. For one adjacent actual convolution \(K_e\), split its input at \(\ell=\lfloor J/2\rfloor\) and use the kinetic Bessel tail on the complement, obtaining
\[
 \|P_{\ge J}\widehat S K_e\|
 \le C_{\mathcal O,\kappa}\lambda_1(\beta)(1+\beta)^{3/2}
    e^{-c'\min\{(J/2-D-2)^2/(1+\beta),\,J/2-D-2\}}
\]
when \(J/2>D+2\). Taking \(J\) of order \(\sqrt{\beta\log\beta}\) with a sufficiently large constant beats arbitrary fixed polynomial factors, well below the \(J\asymp\sqrt{e_*}\beta\) low-channel allowed range eventually. The gauge projection commutes with the native link Casimirs; take the full operator bound before projection if the frozen reference \(F_0\) is not itself gauge covariant. The physical all-rotation statement restores the original invariant weights; this is not a replacement of \(F\) by \(F_0\) in the measure.

## Why the envelope is not a pointwise relative approximation

The \(e^s\) cost is a **local max**, not the actual weight \(f(u)\), and treating it as uniformly comparable can cost \(e^{2s}\). In fact no polynomial degree \(o(s)\) can approximate \(e^{s x}\) on \([-1,1]\) with multiplicative error \(1/2\): on \([-1,1/2]\) its norm must be \(\le (3/2)e^{s/2}\), while at \(1\) its value must be \(\ge e^s/2\). By the Chebyshev extremal bound after affine rescaling \([-1,1/2]\) to \([-1,1]\), the ratio can grow at most \(|T_d(5/3)|\le3^d\), so \(d\ge(s/2-\log3)/\log3\). Any group-wide polynomial approximation would restrict to a class-angle great circle; averaging opposite angles makes a cosine polynomial in \(x\) with the same degree and relative error, so it has the same lower bound. Thus one must keep the reweighting inside an endpoint norm, not claim low-degree pointwise relative flatness.

The practical remaining estimate is an endpoint-weighted local normalized cost: dominate the reflected source Grams with independent-link \(e^s F_0\) envelope on this one adjacent slice by the actual original propagated Grams at sufficiently small overhead. The local leakage estimate then inserts directly into the high term of the sharp bad cut proof. Neither this comparison nor a Ward-current-relative high bound follows from the preceding matrix norm, and no score is implied.

## Paying the local-max cost for low **incoming** dimension in the original slice form

There is an endpoint-weighted comparison on the projected low incoming space, not on arbitrary \(L^2\). Let \(w\) be a Hilbert-valued one-link field with dimensions \(\le\ell\). Uniformly in the staple direction and \(s\ge0\),
\[
 \int e^{v\cdot u}\|w(u)\|^2\,du
 \ge e^s e^{-C(\ell+1)\log((\ell+2)(s+2))}
           \int\|w(u)\|^2\,du .
\]
To prove it rotate the staple center to \(I\) and take cap angle \(r=(s+2)^{-1/2}\). On each geodesic ray \(u=\cos t+\mathbf n\sin t\), \(w(t)\) is a trigonometric polynomial of degree at most \(\ell-1\). Choose \(q=2\ell+1\) separated subintervals of lengths \(\asymp r/q\) between \(r/2\) and \(r\); in each take one node where \(\|w\|^2\) is no greater than the interval average. Since \(\sin^2 t\gtrsim r^2\) there, each selected norm is bounded by \((C q r^{-3}\int_0^r\|w(t)\|^2\sin^2 t\,dt)^{1/2}\). Multiply \(w(t)\) by \(e^{i\ell t}\) to interpolate it as a vector-valued polynomial in \(z=e^{it}\) of degree at most \(2\ell\). Unit-circle numerator differences are at most two, denominator differences between selected nodes at least \(c r/q\), so the Lagrange sup cost is at most \(q(Cq/r)^{2\ell}\) times the selected max. Square, integrate the whole ray with Haar weight \(\sin^2t\), then average directions \(\mathbf n\). Finally \(e^{s\cos t}\ge e^{s-1/2}\) on the cap. The proof carries Hilbert-valued endpoints without a fiber dimension factor.

Apply this to \(F_0^{1/2}w\), since the frozen \(F_0\) commutes with the varying-link spin projector, and use \(F(u)\succeq e^{-C_\kappa}F_0\). For \(w=P_{\le\ell}w\), the actual native unmarked local slice form with the *same* endpoint \(w\) controls its max-weighted frozen norm at a cost \(e^{C(\ell+1)\log((\ell+2)(s+2))}\). In particular, writing \(\varepsilon_{J,\ell}\) for the previous offdiagonal multiplier bound and \(S=fF[\mathcal O]\),
\[
 \|e^{-s/2} F_0^{-1/2} P_{\ge J} S w\|
 \le \varepsilon_{J,\ell}\,
      e^{C(\ell+1)\log((\ell+2)(s+2))}
      \|f^{1/2}F^{1/2} w\| .
\]
Independent exterior weights may be included in the common \(L^2\) norm. For \(\ell=o(\beta/\log\beta)\) and fixed small \(J/\beta>0\) as allowed by the sharp bad-cut low bound, this still decays exponentially in \(\beta\). This controls **low incoming to high outgoing** through the original spatial multiplier with the original slice norm of that projected endpoint. It does not bound the separate high incoming endpoint, nor identify the norm of a projected endpoint with the full original coherent propagated Gram (there can be interference). The latter is precisely the remaining input.

A sharper cap trade-off is available if a fixed linear-in-\(\beta\) incoming bandwidth is required. Keep spacings proportional to \(|j-k|r/q\) in the selected-node proof. The denominator product then has the factor \(k!(q-1-k)!\ge (c q)^{q-1}\), so the log cost is \(C(\ell+1)(1+\log(1/r))+Cs r^2\), rather than containing \(\ell\log\ell\). Set \(r=c_0\min(1,\sqrt{(\ell+1)/(s+1)})\) to obtain cost at most \(C(\ell+1)[1+\log_+((s+1)/(\ell+1))]\). In particular if \(J/\beta=j_*>0\) is fixed, \(\ell/\beta=\epsilon>0\) can also be fixed sufficiently small in terms of \(j_*\), since \(\epsilon[1+\log(1/\epsilon)]\to0\). This still leaves the high incoming propagated Gram to be estimated, but its cutoff can be a genuine (small) positive multiple of \(\beta\).
