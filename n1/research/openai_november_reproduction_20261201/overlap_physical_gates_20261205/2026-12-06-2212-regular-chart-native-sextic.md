# B08.5: exact leading native sextic and its Legendre contraction

Work on the 20:42 fixed-width regular curl-injective small AP chart, with all original source terms, oriented Pfaffian, smooth collar and Wilson–Haar factors. Use the same bounded weighted exterior coefficient norm. Let \(M_{ab}=\partial_a\partial_b S_W(0)\), \(H_{abc}=\partial_a\partial_b\partial_c S_W(0)\), \(G=M^{-1}\). For the exact conditional free-amputated source increment write
\[
 q_\theta=\theta_a q_a+\tfrac12\theta_a\theta_bq_{ab}+O(r^2|\theta|^3),\qquad
 h_a=\sum_bG_{ab}q_b .
\]
Here q and h are even quadratic Grassmann polynomials; they commute. The matrices and derivatives are of the original physical chart. The output below is a coefficientwise signed algebraic formula, not a positivity claim.

Let \(L=\log\mathbb E e^{q_\theta}\), genuine chart expectation. Then its connected sextic obeys
\[
 \beta^2 L_6 =
       \tfrac12\sum_{a,b}q_{ab}h_a h_b
       -\tfrac16\sum_{a,b,c}H_{abc}h_a h_b h_c
       +O_{\omega^2}(r^6/\beta).
\]
To see this, set \(\lambda=\beta^{-1/2}\), \(\theta=\lambda y\). At leading order y has covariance G. Its first density correction is odd, \(\lambda[\ell_a y_a-H_{abc}y_a y_b y_c/6]\), where \(\ell\) is the logarithmic derivative of the exact non-Wilson amplitude (Haar, collar, flat-relative physical Pfaffian). In the third cumulant of \(q_\theta\), two linear source insertions and one quadratic insert give \(3q_{ab}h_a h_b\) at order \(\lambda^4\) by the two covariance contractions and \(1/2\) in the quadratic Taylor term. Equivalently a Gaussian tilted by the formal linear source has mean h and unchanged covariance; inserting one quadratic source jet contributes \(q_{ab}h_ah_b/2\) to the cubic generating coefficient. The cubic Wilson action correction contributes \(-H_{abc}h_ah_bh_c/6\) to that same coefficient. The linear log-amplitude correction contributes only a linear source generator and cancels from the third cumulant. Degree three in the quadratic source first occurs at order \(\lambda^4\); the \(\lambda^3\) normal term is Gaussian-odd and \(\lambda^5\) is again odd under the simultaneous scaling of chart Taylor terms. The \(O(\lambda^6)\) integrated error follows from the same symmetric-chart Laplace argument with the finite Taylor expansion continued two more orders; exponential Gaussian tails and fixed small chart uniform anchored derivatives retain the indicated weighted norm. All Wick statements here apply to the asymptotic expansion of the true conditional law, not to a replacement regulator.

**Actual Legendre transform.** Denote the true stationary linear input by \(\xi_* =G_0F_b\varphi\) and \(T=B_0^{-1}B B_0^{-T}\) as before, skew in the free-amputated ξ coordinates. Use explicitly \(\Gamma=W-\eta^T\varphi\) for left derivatives. Put \(g=\partial_\xi^L L_4(\xi_*)\). The cubic stationary displacement is \(u=-Tg\); expansion at degree six gives \(L_6(\xi_*)+u^T g+\frac12 u^T T^{-1}u=L_6(\xi_*)+\frac12 g^TTg\). This sign uses odd variables and the ordinary matrix transpose. Direct exterior-algebra substitution checked all 700 degree-six coefficients in 25 deterministic dimension-eight cases over F_1009, with nonzero test coefficients. The replay verifies the stationary sign and coefficient, not the analytic bound.

Thus if \(K_4(\xi)=\frac12 G_{ab}q_aq_b\) and \(T_0\) is the exact free limit of T,
\[
 \beta^2\Gamma_6(\varphi)
  =\left[\tfrac12 q_{ab}h_ah_b-\tfrac16 H_{abc}h_a h_b h_c
      +\tfrac12(\partial^L K_4)^T T_0(\partial^L K_4)\right]_{\xi=\varphi}
     +O_{\omega}(r_\varphi^6/\beta).
\]
The replacement \(\xi_*\to\varphi\) and \(T\to T_0\) costs \(O(\beta^{-1})\) in the required weighted norm because the exact mean q is \(O(\beta^{-1})\), and both sides of every long-range internal T contraction remain anchored. The three terms distinguish the nonlinear overlap/source response, the actual cubic Wilson chart jet, and the reducible stationary amputation driven by two quartic vertices. Cancellation between these terms is possible; no claim of a nonzero sextic without evaluating their original combination. Fixed chart only, no ambient soft mass or new score.

Independent audit confirmed the Grassmann stationary sign, the two leading scaled source terms, and the cancellation of the gauge/Haar linear log-density term in the third cumulant.