# B08.5: first thermal correction to the native fixed-chart Legendre functional

Use the same fixed finite small curl-injective AP chart and fixed full ternary width b as the stationary source result. Let \(A_\theta=C_c F_{b,U(\theta)}\) be the fixed-history original coarse inverse source matrix, including the specified block contact through \(F_{b,U}\). Let \(a_N(\theta)\) denote the true scalar integration density apart from \(\exp(-\beta S_W(\theta))\): original smooth collar and chart Haar times the *fine* oriented physical Pfaffian, normalized by any fixed positive constant. In particular it is not the Pfaffian of \(A_\theta\) at \(b>1\). Put \(M=S_W''(0)\) in this note.

Scale \(\eta=\sqrt\beta\,j,\ \varphi=\sqrt\beta\,x\), and let \(w_\theta(j)=\frac12 j^TA_\theta^{-1}j\). At the tree joint stationarity let \(\theta_*(x)\) be the unique even nilpotent critical shift with zero body for \(-S_W(\theta)+\tfrac12x^TA_\theta x\), and \(j_*=A_{\theta_*}x\). The first correction at each fixed source degree is
\[
 \begin{split}
 \beta^{-1}\Gamma_\beta(\sqrt\beta\,x)
 &= {\mathcal G}_{\rm tree}(x)+\beta^{-1}{\mathcal G}_{1}(x)
           + O_{\mathrm{anchored},k}(\beta^{-2}),\\
 {\mathcal G}_1(x)
 &=\log\frac{a_N(\theta_*)}{a_N(0)}
  -\frac12\log\det\!\left(B_g(\theta_*,j_*)M^{-1}\right),\\
 B_g(\theta,j)&=S_W''(\theta)-\partial_\theta^2 w_\theta(j)\big|_{\mathrm{fixed}\ j}.
 \end{split}
\]
The bound is degreewise with constants uniform in ambient cutoff at fixed chart and fixed full width; no summed-degree claim. These logarithms are finite nilpotent logarithms about the true positive body. The term of order \(\beta^{-1}\) is a thermal chart correction, not an identification of a continuum Feynman loop.

**Why the Hessian is held at fixed source.** Before the odd Legendre transform the exact integrand is \(a_N(\theta)e^{\beta[-S_W(\theta)+w_\theta(j)]}\). Keep j fixed while shifting θ to its even nilpotent critical point. The coefficientwise stationary proof after a compact bump, true Gaussian Hessian and exact cutoff-independent weighted estimates gives the leading amplitude
\[
 (2\pi/\beta)^{\dim(\theta)/2} a_N(\theta_*(j))\det(B_g(\theta_*(j),j))^{-1/2}
\]
with relative \(O_{\mathrm{anchored},k}(\beta^{-1})\). The first odd term in the scaled Gaussian coordinates integrates to zero. Taking log and dividing by β makes the relative error \(O(\beta^{-2})\); the normalization at j=0 divides by the corresponding \(a_N(0)\det M^{-1/2}\). The bump modification is exponentially small degreewise because the chart action is quadratically coercive, and the original physical measure is never replaced. In the exact odd Legendre transform the \(O(\beta^{-1})\) shift of j makes no contribution at that order from the stationary tree expression. Thus insert only the joint tree source \(j_*\) in the first thermal prefactor. Free-amputated source variables and double anchor weights on every internal inverse give bounded degreewise compositions as in 23:12, with no bound needed on an unweighted microscopic massless propagator.

In particular the Hessian is *not* the physical gauge Hessian of the reduced tree value with x held fixed. At \(j=A_\theta x\), differentiating the inverse with j fixed gives
\[
 \partial_{ab}w_\theta(j)=\tfrac12 x^T
 \big(A_{ab}-A_a A_\theta^{-1}A_b-A_b A_\theta^{-1}A_a\big)x.
\]
The two ordered inverse terms are present in \(B_g\); their Born cancellation in the leading sextic tree value does not justify dropping them in the thermal fluctuation determinant. The identity follows by inverse differentiation and ordinary skew charge transpose; 480 independent matrix entries in deterministic \(4\times4\) skew-matrix mixed-derivative fixtures over F_1009 agreed with the exact expression. At degree two specifically, if \(v_a(x)=\tfrac12 x^T A_a(0)x,\ h=M^{-1}v,\ H=S_W^{(3)}(0)\), and \(\ell=\partial_\theta\log a_N(0)\), the physical \(1/\beta\) contribution is
\[
 [\mathcal G_1]_2=\ell\cdot h-\tfrac12\operatorname{Tr}
        (M^{-1}[H[h]-(\partial_{ab}w)_2(0,A_0x)]) .
\]
The explicit fine vacuum-amplitude term and the exact microscopic/coarse contacts are thus retained. This solves neither the native ambient local soft mass nor any score gate.

Independent audit verified the odd stationary sign, the fixed-source rather than reduced Hessian, the exact normalization by the original vacuum density, and the need for both ordered inverse terms.