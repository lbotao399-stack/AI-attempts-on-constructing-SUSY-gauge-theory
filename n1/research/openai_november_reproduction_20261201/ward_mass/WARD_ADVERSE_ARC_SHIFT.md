# Sharp time-shift envelope for the adverse folded Ward band

Let \(h=N/2-t>0\), \(q=G/|A|\in(0,1)\), \(\omega_*=\operatorname{arctanh}(q)/h\). The negative folded coefficient has magnitude \(|A|(\tanh(h\omega)-q)\) at \(\omega>\omega_*\), on a single dominant spin. At an admissible earlier cut \(t-k\), the two-arc weight ratio to the original clock is
\[
r_k(\omega)=\frac{\cosh(h\omega)}{\cosh((h+k)\omega)} .
\]
For \(0<\alpha\le1\) and \(p=\alpha k/(2h)\),
\[
\sup_{\omega>\omega_*}|c(\omega)|r_k(\omega)^\alpha
\le (|A|-G)e^{-\alpha k\omega_*}\frac{p^p}{(1+p)^{1+p}}=C_\alpha.
\]
Indeed, after setting \(x=\omega-\omega_*\), the expression equals \((|A|-G)e^{-\alpha k\omega_*}e^{-\alpha kx}(1-e^{-2hx})\) times
\((1+e^{-2h\omega})^{\alpha-1}(1+e^{-2(h+k)\omega})^{-\alpha}\le1\). Maximize \(y^p(1-y)\) for \(y=e^{-2hx}\).

Thus the original signed adverse pairing of \(D\) with \(L=\tfrac34\gamma_0(\chi^E-\chi^B)\) has magnitude at most \(C_{1/2}\|M_-D\|_t\|M_-L\|_{t-k}\), or \(C_1\|M_-D\|_{t-k}\|M_-L\|_{t-k}\). All masks and reader coefficients are those of the original cut. The norms here have the folded two-arc weights but do not include \(|c|\). When \(q\) stays fixed and \(t=N/3\), \(k/h<2\); a measure supported at \(\omega=\omega_*+u/h\) for fixed \(u>0\) makes the weight ratio and the normalized adverse coefficient stay nonzero. The clock shift alone therefore does not generate a vanishing \(N\)-gain. If \(1-q\asymp N^{-b}\) and \(k/h\to a>0\), it instead gives \(e^{-\alpha k\omega_*}=N^{-b\alpha a/2+o(1)}\). No such native asymptotic bound on \(q\) is assumed.
