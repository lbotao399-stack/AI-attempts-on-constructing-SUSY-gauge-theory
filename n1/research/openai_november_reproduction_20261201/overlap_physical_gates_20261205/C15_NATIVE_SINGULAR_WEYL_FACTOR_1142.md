# C15: exact singular same-Weyl Wick sector

This continues C15_NATIVE_MULTIPAIR_WICK_DOMAIN_1112.md in the actual branch of the gauge-conditional ternary block of upstream #408. Keep a real same-Weyl frame with its charge ordering and the original positive-physical-valence marks. No mass is added to the vacuum. Work first with the raw gauge-field polynomial, never dividing by the vacuum Pfaffian on a singular field.

Let \(\Pi_0\) be the orthogonal projector onto the complex kernel of the fine \(D\), \(h=\mathrm{rank}\,\Pi_0\), and \(D^+\) its Moore–Penrose inverse. The normal overlap identities give
\[
 (D^++D^{+\dagger})/2=I-\Pi_0,\qquad
 \gamma_5D^+\gamma_5=D^{+\dagger},\qquad [\Pi_0,\gamma_5]=0 .
\]
Indeed the first follows by dividing the eigenvalue relation \(\Re\lambda=|\lambda|^2\) on the nonzero spectrum and extending by zero. Thus on a given Weyl block the covariance restricted to the nonradical complement is the usual identity contact minus the projected kernel charge contact. Multiplication by the original charge matrix puts both terms in the same skew form and same convention as the regular Wick exponential. The difference to the full identity contact is supported on the radical: its pullback is a two-form in the span of the pulled-back radical one-forms. Here the radical may equivalently be expressed using the charge-compatible orthonormal basis of the Berezin kernel; the \(C\) pairing only changes the corresponding basis and signs, not that span.

At a fixed \(U\), split the Berezin integral into that kernel and its orthogonal complement, using the oriented volume factor of the original integral. The resulting polynomial is
\[
 p_\perp(U)\,W_U(\zeta)\, G_b(\zeta)\,
 \exp(\eta V_U\zeta+\mathsf E_U(\eta)),\qquad
 W_U=\bigwedge_{\alpha=1}^h \ell_\alpha ,
\]
with sign of \(W_U\) set by the original ordered Fourier input. Here \(\ell_\alpha\) is the projection of the \(\alpha\)-th orthonormal radical covector onto the retained mean \(b^{-1/2}Q_b\); \(p_\perp\) is the oriented nonzero-complement Pfaffian, and \(V_U,\mathsf E_U\) are the regular-complement mixed and external terms with the original valence rows. There are no valence terms in the radical wedge, because \(DD_{a\mu}^{-1}\) kills the radical. The point of writing the full standard \(G_b\), including the original noise, is exact: wedging \(W_U\) with any term of positive degree in the missing radical two-form gives zero. Thus wedging before or after restoring that contact gives the identical polynomial. This argument works in either Weyl choice and in the Fourier sign convention of #408; there is no independent choice of sign in the contact restoration.

Consequences:
* With no valence marks the Wick-stripped singular contribution is exactly homogeneous of degree \(h\), not just of degree at least \(h\). If the retained projection has rank less than \(h\), the entire raw polynomial, with or without valence marks, vanishes. This includes a zero mode in the opposite Weyl space.
* Put \(P_{\rm ret}\) for the orthogonal projector onto the undilated fine pullback frame, and \(R\) for the isometric matrix of radical columns in the same covector conventions. The exterior norm of \(W_U\) is exactly \(b^{-h/2}\sqrt{\det(R^*P_{\rm ret} R)}\), by the Gram identity, and in particular at most \(b^{-h/2}\).
* The regular-complement mixed and external bounds of #408 hold by the same spectral estimates on the reduced space, with constants \(L,K\) as before. Multiplying a homogeneous exterior form by a wedge of mixed vectors costs at most the product of their Euclidean norms times the form norm (iterate the operator-norm identity for wedge with one vector). The exterior norm from 1112 thus gives a full positive-valence generating-polynomial bound at a singular \(U\):
\[
 \|G_b^{-1}Z_U\|
 \le |p_\perp(U)|\, b^{-h/2}\sqrt{\det(R^*P_{\rm ret}R)}
            \exp(LS+KS^2/2).
\]
* After coarse conditioning an explicit sufficient extra hypothesis is a bound on the **raw**, gauge-weighted integral of \(|p_\perp|\, b^{-h/2}\sqrt{\det(R^*P_{\rm ret}R)}\,1_{h>0}\) relative to the physical massless partition on the same fiber. The numerator's gauge measure is the original one before multiplication by the vacuum Pfaffian. A vacuum-probability conditional by itself cannot carry this singular measure. Under a verified bound one can add its contribution to the regular polynomial bound, retaining exact \(d^j\) attenuation of degree \(j\) in the next ternary step at the undivided level. This does not yet give the full field logarithm, source-dependent gauge control or score credit.

The checker replays the orientation-independent contact cancellation as an equality of entire raw Grassmann polynomials on exact finite-field fixtures with nonzero mixed and external terms and deliberate rank deficiency. It is a coefficient/sign check, not an estimate of the physical singular integral.

Replay: 65,536 exact coefficient comparisons, with 24 nonzero radical fixtures and 8 deliberate rank-deficient fixtures.
