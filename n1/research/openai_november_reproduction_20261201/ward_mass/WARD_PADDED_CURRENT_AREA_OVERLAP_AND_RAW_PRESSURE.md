# Area-scale quantitative padded current overlap and matched heavy mark pressure

Use the original Wilson–Majorana positive physical transfer and complete width-two current. Work in canonical source units with spatial volume \(V_s=N^3\), spacetime volume \(V_4=NV_s\), \(m=-1/2\), \(\beta=4\log N\). Set \(v=e^{-\beta E_{\rm sp}}\), \(A=vF\), and use normalized Haar convolution \(K\) with constant eigenvalue one on every spatial link. Then \(T=A^{1/2}K A^{1/2}\). Gauge invariance means the Hilbert space is the Gauss-invariant subspace. No positivity claim about individual four-dimensional Pfaffians is required. All constants below are independent of \(N\) for sufficiently large \(N\).

## 1. Full current with both chronological electric leaves

Use the existing native electric-kernel reduction, in the same coherent pin order:
\[
 J_\chi=A^{1/2}K L_\chi K A^{1/2}=T\mathcal L_\chi T,\qquad
 L_\chi=A_B+(2/\beta)\sum_{\ell,a}\{X_{\ell a},vF[H_{\ell a}]\},\qquad
 \mathcal L_\chi=A^{-1/2}L_\chi A^{-1/2}.
\]
Here \(A_B=vF[\chi_B]\). \(X_{\ell a}\) is the correctly oriented left/right Haar vector field. The equality is on smooth physical sections, then for the bounded padded operator by the native kernel formula. Anticommutator order and Weyl sign are not inferred by commuting a magnetic/temporal derivative.

For clarity, \(M=A^{-1/2}vF[H]A^{-1/2}\), \(B=A^{-1/2}(X A^{1/2})\) give the normalized differential anticommutator
\[
 A^{-1/2}\{X,vF[H]\}A^{-1/2}
 =\{X,M\}+BM-MB^\dagger .
\]
The scalar \(\tfrac12 X\log v\) cancels in \(BM-MB^\dagger\); keep \(B_FM-MB_F^\dagger\), \(B_F=F^{-1/2}(XF^{1/2})\), and the derivative of \(M\). These are genuine coherent contacts. This cancellation does **not** modify either outer \(T\) or remove Wilson terms from the original Ward hierarchy.

For the estimates below it suffices to bound every zeroth-order coefficient of \(\mathcal L_\chi,\mathcal L_\chi^*\) by \(e^{CV_s}\), including the derivatives of first-order coefficients used in the formal adjoint. This follows directly from \(\|F^{\pm1}\|\le e^{CV_s}\) and fixed-order one-link derivative bounds \(\|X^jF^{\pm1/2}\|\le e^{C_jV_s}\). Indeed the canonical coherent \(F=e^R \det(b)\Gamma(b^{-1})e^{R^\dagger}\) has \(\|R\|\le CV_s\), \(cI\preceq b\preceq CI\), and fixed-order local coefficient derivatives. Fixed derivatives of the pairing exponentials follow from Duhamel; in each exterior power of \(b^{-1}\) multilinearity contributes at most a polynomial in \(V_s\) per derivative. Positive square-root and inverse-square-root derivatives follow from the resolvent integrals, since \(\sigma_{\min}(F)\ge e^{-CV_s}\). Any fixed power of \(V_s\) is absorbed. No inverse \(v\) occurs in this coefficient bound. \(X\) is skew-adjoint on Haar and the already gauge-invariant total expression maps smooth Gauss-invariant sections to themselves. Haar integration by parts therefore gives the adjoint pairing on smooth physical sections, which is all the argument uses.

## 2. A coercive commutator on concrete forward trials

Let \(h\) be the product of squared normalized plaquette characters from the [forward-PW trial note](WARD_FORWARD_PW_TRIAL_AREA_NORM.md), doubled spin \(n\asymp\sqrt\beta\). Fix a local nonwrap \(ij\) plaquette \(P\) and \(f=\operatorname{ReTr}P/2\). For a lower temporal spin output (pure creator in the canonical coherent variables), the **full** source commutator on the smooth core is
\[
 [L_\chi,f]=(4/\beta)vF c^\dagger(w_P).
\]
Both the actual magnetic part and the undifferentiated terms commute with scalar \(f\). The covariant row \(w_P\) is the plaquette-force contraction at the complete electric pin, without \(F\) or \(v\). At a corner with one nonzero plaquette-axis force, the two incident outgoing contributions are a fixed row of \(\gamma_0(\gamma_i\pm\gamma_j)\) times \(\sin\theta/2\). The matrix is invertible; other corners have independent CAR labels. Use a local tree-gauge subcap by choosing a plaquette with one adjustable non-tree edge, putting that edge in a fixed angular subcap at distance \(c/n\) from identity and the other non-tree edges of that plaquette closer to identity. Then \(\|w_P\|\gtrsim n^{-1}\) uniformly there, by the local nonzero linear coefficient. The other near-identity caps may be chosen as in the even trial, and the finite changed subcaps lose only a fixed factor in Haar volume. Both \(w_P\) and \(f\) are fixed local Peter–Weyl polynomials.

Take \(\phi_0=h|0\rangle\), \(\phi_1=h c^\dagger(w_P)|0\rangle\), \(M_i=\langle\phi_i,A\phi_i\rangle\). The \(\phi_i\) are physical (even and odd, respectively) by color covariance at the pin. The two-sided cap/triangular-tree estimate from the forward-PW note, using \(F\ge e^{-CV_s}\) and the subcap above for \(\phi_1\), gives
\[
 \|\phi_i\|^2/M_i\le e^{CV_s},\qquad
 M_1/M_0\ge e^{-CV_s}.
\]
In the second comparison, \(M_0\le \|A\|\|\phi_0\|^2\le e^{CV_s}(Cn^{-3})^{2V_s-2N^2}\), while \(M_1\ge n^{-2}e^{-CV_s}(cn^{-3})^{2V_s+1}\), so the unmatched \(O(N^2\log n)\) exponent is absorbed.

Normalize \(\psi_i=A^{1/2}\phi_i/\sqrt{M_i}\). Since \(f\) commutes with \(A\), the exact creation pin gives a positive identity with no probabilistic sign:
\[
 \langle\psi_1,[\mathcal L_\chi,f]\psi_0\rangle
 =\frac{\langle\phi_1,[L_\chi,f]\phi_0\rangle}{\sqrt{M_1M_0}}
 =\frac4\beta\sqrt{M_1/M_0}.
\]
Thus at least one ordered pair \(u,v\) among \((\psi_1,f\psi_0)\), \((f\psi_1,\psi_0)\) has \(|\langle u,\mathcal L_\chi v\rangle|\ge e^{-CV_s}\). These are not yet trials for \(J_\chi\). They have norms at most one and \(\|T^{-1/2}u\|,\|T^{-1/2}v\|\le e^{CV_s}\): the exact forward form identity is \(\|T^{-1/2}A^{1/2}\varphi\|=\|K^{-1/2}\varphi\|\) from the polar decomposition of \(A^{1/2}K^{1/2}\). The one-link doubled spins remain \(O(n)\) after multiplying by \(f,w_P\), and the product kinetic inverse on their PW cap costs \(e^{O(V_s n^2/\beta)}\). In those form estimates keep \(M_i\) for the base trial even on \(f\psi_i\), rather than assuming a separate lower bound on its norm. Also \(\|\mathcal L_\chi v\|\le e^{CV_s}\): derivative of \(A^{1/2}=v^{1/2}F^{1/2}\) costs at most \(e^{CV_s}\) in sup norm, because \(|X\log v|\lesssim\beta\); derivative on the finite spin input costs \(O(n)\).

## 3. Spectral truncation preserving the first-order overlap

In the physical Gauss space let \(P_\rho=\mathbf 1_{[\rho,\infty)}(T)\). It is finite rank, commutes with Gauss and parity, and its range consists of smooth sections: \(P_\rho=T(T^{-1}P_\rho)\). The first-order graph regularity is crucial; replacing \(P_\rho\) by a pure norm approximation would not control the overlap. For each individual Haar generator \(X\), \(\|X^3T\|\le e^{CV_s}\): differentiating \(A^{1/2}KA^{1/2}\) in its first argument gives fixed-order derivatives of the left multiplier, with the same bound above; the derivative of \(K\) costs at most \(C(1+\beta)^3\) by Young, since each differentiated central Wilson kernel is its original normalized kernel times a bounded polynomial in derivatives of its exponent. Untouched links integrate to one. Haar derivatives may be taken on the ambient Hilbert space in this norm estimate even though individual \(X\)'s need not preserve Gauss invariance.

It follows that \(\|X^3P_\rho u\|\le e^{CV_s}/\rho\). By the skew-adjoint single-generator spectral interpolation \(\|Xw\|\le\|w\|^{2/3}\|X^3w\|^{1/3}\), we have \(\|\mathcal L_\chi^*P_\rho u\|\le e^{CV_s}\rho^{-1/3}\). Combine this with \(\|(1-P_\rho)u\|,\|(1-P_\rho)v\|\le \rho^{1/2}e^{CV_s}\) from the inverse form:
\[
 \left|\langle u,\mathcal L_\chi v\rangle-\langle P_\rho u,\mathcal L_\chi P_\rho v\rangle\right|
 \le \|(1-P_\rho)u\|\|\mathcal L_\chi v\|
   +\|\mathcal L_\chi^*P_\rho u\|\|(1-P_\rho)v\|
 \le e^{CV_s}(\rho^{1/2}+\rho^{1/6}).
\]
Choose \(\rho=e^{-D V_s}\) with a fixed sufficiently large \(D\). The overlap on the spectral subspace is then at least \(e^{-C'V_s}\). Since \(J_\chi=T\mathcal L_\chi T\), the physical vectors \(T^{-1}P_\rho u,T^{-1}P_\rho v\) give this same overlap before normalization. Their norms are at most \(\rho^{-1}\); normalized matrix element is at least \(\rho^2 e^{-C'V_s}\), and both normalized inverse forms are at most \(\rho^{-1}\). This is an actual padded \(J_\chi\) overlap in the original finite gauge/Fock transfer, not a witness for an isolated \(E\) or \(B\) summand.

## 4. AP Gram normalization and raw envelope comparison

With \(Z=\operatorname{Tr}_{\rm phys}T^N\), at every disjoint clock \(3\le t\le N-3\) the exact native entry
\[
 C(t)=\frac{\|T^{(N-t-2)/2}J_\chi T^{(t-2)/2}\|_{\mathrm{HS}}^2}{N^3 Z}
 \ge\frac{\rho^N e^{-2C'V_s}}{N^3 Z}
 \ge e^{-C V_4}.
\]
The first inequality keeps just both ends in \(P_\rho\); the exponents combine to \(\rho^{N-4}\) in square and the padded overlap adds \(\rho^4\). The second uses \(\|T\|\le e^{CV_s}\) and \(\operatorname{Tr}T\le e^{C V_s\log(1+\beta)}\). The latter follows from full ambient trace \(\operatorname{Tr}K=2^{6V_s}z_\beta^{-3V_s}\), with \(z_\beta=\int e^{-\beta(1-\Re q)}\,dq\asymp\beta^{-3/2}\); restriction to physical space only reduces the positive trace. A lower bound \(Z\ge e^{-CV_4}\) also holds: normalized \(\psi_0\) obeys \(\langle\psi_0,T\psi_0\rangle\ge\|T^{-1/2}\psi_0\|^{-2}\ge e^{-CV_s}\), so retain the maximal eigenvalue in the trace. These bounds preserve the exact ordinary (AP) trace and its unequal arcs; this does not assign a sign to any signed, polarized Ward determinant.

One may restore the original unnormalized temporal Wilson kernel exactly. All \(3V_s\) temporal-spatial plaquette factors per transfer were divided by \(z_\beta\); the original signed raw vacuum is \(Z_{\rm raw}=z_\beta^{3V_4} Z\) in the same canonical fermion normalization. Restore an identical factor on a width-two marked slot for its two kinetic steps. A consistent alternative hopping normalization multiplies vacuum and raw marks by common known volume factors; finite marked convention factors affect only the stated \(e^{O(V_4)}\) comparison. The trace-to-path identity is the native temporal holonomy Haar/physical Gauss projection, not an additional sign assumption.

For the fixed-degree common absolute raw mark envelope \(q\) of the [pair-selection note](WARD_NATIVE_MARK_ENVELOPE_HIGH_COVERAGE_PAIR_SELECTION.md), \(q\le e^{CV_4}\) by finite-dimensional local skew bounds and a polynomial number of finite-degree pin terms. Use the same original real Wilson weight \(e^{-\beta S}\). In axial tree gauge set all nonwrap temporal links to identity, completed by a spatial tree at time zero. Drop all Wilson factors except temporal-spatial plaquettes based at \(0,\dots,N-2\) (each dropped \(e^{-\beta D_p}\le1\)). The retained \(3V_s(N-1)\) factors are consecutive relative spatial links on each fixed spatial-link line. Integrate each line backwards from time \(N-1\) to 1: every conditional integral is exactly \(z_\beta\), even on lines whose time-zero link belongs to the tree. Thus
\[
 Z_q\le e^{CV_4} z_\beta^{3(V_4-V_s)},\qquad
 Z_q/Z_{\rm raw}\le e^{C'V_4}.
\]
The remaining factor \(z_\beta^{-3V_s}\) costs \(O(V_s\log\beta)\) in the exponent, less than \(O(V_4)\). This uses actual native partition and the fixed original envelope, not the conjecture of cancellation-free deconvolution or the unsigned Pfaffian vacuum as denominator.

Consequently \(Z_{\rm raw} C(t)\ge e^{-CV_4} Z_q\) for the **positive full-current Gram**. The earlier disjoint-favorable-pair selection can take \(K=cV_4\): for \(S\le A V_4\log\beta/\beta\), all-pair failure costs \((20A\log\beta/\beta)^{cV_4}\); the original envelope action tail is \(e^{-c' V_4\log\beta}\) for fixed \(A>12\). The raw excluded marked mass is therefore \(e^{-\Omega(V_4\log\beta)}\) even relative to the propagated-current Gram in raw units. This does not justify normalizing a sign-cancelled scalar/determinant by the Gram unless its own original formulation permits it, does not evaluate the signed accepted conditional response, and does not establish B08.3.3 or a continuum gate.
