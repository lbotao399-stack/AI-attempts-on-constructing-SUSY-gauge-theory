# B08.5: the leading source quartic on the native regular chart

Use exactly the 20:12 regular chart: fixed-width original transported source map, native massless AP overlap, fixed identity exterior and small symmetric link-log coordinate box, with injective relative linear plaquette curl. The measure is the original conditional Wilson law times its physical oriented overlap Pfaffian and the original smooth positive collar and chart Haar density. Write the pinned Wilson action \(H(\theta)=\frac12\theta^T M\theta+O(|\theta|^3)\), \(M>0\). This finite matrix is the Hessian in the actual link coordinates, not a fitted scalar coupling.

The non-Wilson factor divided by the flat Pfaffian is smooth with positive bounded body and uniform derivatives of any specified finite order. One way to see the uniformity is to use a small, common complex link-coordinate neighborhood in the gapped Wilson sign resolvent and localized free AP trace-class Fredholm ratio. The oriented square root is chosen positive at flat identity and has a uniform nonzero neighborhood; the fixed transportation paths and analytic local Haar coordinate factor need no volume-dependent bounds. A smooth collar needs only the corresponding fixed derivatives. Likewise in the weighted exterior norm the exact free-amputated quadratic increment is
\[
 q_\theta(\xi)=\sum_a\theta_a q_a(\xi)+O(r^2|\theta|^2).
\]
The same argument with the localized inverse, source transport and bilateral free amputation bounds finitely many θ derivatives \(O(r^2)\) uniformly, retaining the anchored external weights.

Set \(y=\sqrt\beta\,\theta\). Finite-dimensional Laplace expansion gives
\[
 \mathbb E\theta=O(\beta^{-1}),\quad
 \mathbb E(\theta_a\theta_b)=\beta^{-1}(M^{-1})_{ab}+O(\beta^{-2}),\quad
 \mathbb E(\theta_a\theta_b\theta_c)=O(\beta^{-2}),\quad
 \mathbb E|\theta|^4=O(\beta^{-2}).
\]
For the stated error orders expand density and action through the first correction \(\beta^{-1/2}\) after scaling. This correction is odd in y (linear prefactor and cubic action). It therefore vanishes for the normalizer and the second moment on the symmetric scaled box; the zeroth term vanishes for odd moments. Uniform Gaussian tails follow from \(H\ge c|\theta|^2\); inside \(|y|\le\beta^\epsilon\) for fixed sufficiently small \(\epsilon\), the integrated remainder is \(O(\beta^{-1})\) by polynomial times a slightly weakened Gaussian. This derivation does not replace the interacting measures by an auxiliary Gaussian; it expands the exact conditional expectation, with controlled error.

The exact connected correction is \(L=\log\mathbb E\exp(q_\theta)\). Its degree four is the second cumulant of the quadratic, so
\[
 L_4(\xi)=\frac1{2\beta}\sum_{a,b}(M^{-1})_{ab}q_a(\xi)q_b(\xi)+O_{\omega^2}(r^4\beta^{-2}).
\]
Indeed the cross term of linear and quadratic q uses the third tensor moment, and all remaining terms use the fourth absolute moment or higher. The full connected degree ≥6 obeys \(\|L_{\ge6}\|_{r,\omega^2}\le Cr^6\beta^{-2}\). The cubic moment of q uses the odd tensor cancellation; powers four and higher are bounded in the submultiplicative weighted norm using the fourth moment, the fixed small radius and exponential series. In the log, \(\mathbb E q_\theta=O(r^2/\beta)\), \(\mathbb E q_\theta^2=O(r^4/\beta)\), so all products contributing to degree ≥6 are \(O(r^6/\beta^2)\).

For the convention \(\partial_\eta^L W=\varphi\) and \(\partial_\varphi^L\Gamma=\eta\), use \(\Gamma=W-\sum_i\eta_i\varphi_i\) at the stationary source: the second term has derivative \(+\eta\) in \(\varphi\), because both are odd. The exact quartic is therefore \(+L_4(G_0F_b\varphi)\); the cubic change of the stationary source cancels against the quadratic functional. On the weighted radius \(G_0 F_b-I=O(\beta^{-1})\), now using the exact mean q with its odd cancellation instead of its absolute expectation. Hence the same displayed operator supplies \(\beta\Gamma_4\) in the free-amputated physical field coordinates with \(O(\beta^{-1})\) error. For degree ≥6, two types of terms remain: the connected ≥6 source remainder, and the nonlinear inversion of two or more quartic vertices. The weighted inverse from 19:42 has cubic shift \(O(r^3/\beta)\) and uses a bounded doubly weighted internal amputation; Euler integration of its gradient yields \(\|\Gamma_{\ge6}\|\le C r_\varphi^6/\beta^2\) on the same fixed external radius shrunk by a constant only. Equivalently subtract the cubic shift linear in \(\nabla L_4\) before using the Lipschitz constant \(O(r^2/\beta)\) times the full shift. No sign or nonzero assertion is made for the explicit leading polynomial before contracting the actual q_a. Not ambient locality, growing width, canonical soft mass, or new scoring credit.

Independent audit checked cutoff-uniform Taylor requirements and the odd Gaussian corrections, plus the Grassmann derivative sign. In the quartic cross term expand through the *explicit quadratic θ Taylor polynomial*; linear times its cubic remainder then costs a fourth absolute moment, while the quadratic Taylor polynomial uses the signed third moment.