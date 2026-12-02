# Compare finite RG histories with a relevant mass direction

A common-shell comparison needs an estimate adapted to a relevant mass, which grows under forward blocking. The [contracting-coordinate test](NESTED_DEPTH_RESIDUAL_CRITERION.md) by itself applies only after a suitable fixed-point formulation. Here is an explicit mixed-boundary version. It is a criterion for **one actual sequence** of maps in retained, consistently normalized coordinates; it does not assert the required Wilson–Majorana chart estimates.

On overlapping shells \(0,\ldots,J\), write \(u_j\) for the single relevant mass coordinate, and \(v_j\) for the controlled irrelevant remainder. Treat the running gauge and wave coordinates as externally matched in this comparison, with any residual they induce included below. In particular do not assume that the gauge direction contracts. Suppose differences between two actual histories in a common chart obey
\[
\begin{aligned}
\Delta u_{j+1}&=a_j\Delta u_j+f_j+r^u_j,\qquad |a_j|\ge\lambda>1,\\
\Delta v_{j+1}&=A_j\Delta v_j+g_j+r^v_j,\qquad \|A_j\|\le\rho<1,\\
|f_j|&\le b_{uu}|\Delta u_j|+b_{uv}\|\Delta v_j\|,\qquad
\|g_j\|\le b_{vu}|\Delta u_j|+b_{vv}\|\Delta v_j\|.
\end{aligned}
\]
Such bounds can be obtained by integrated Jacobians on the admitted overlap: the two histories must actually lie in the same chart or include the chart-change error in \(r\). Products of inverse relevant factors and forward irrelevant factors give the exact one-sided Green representations
\[
\begin{aligned}
|\Delta u_j|&\le\lambda^{-(J-j)}|\Delta u_J|
  +\sum_{k=j}^{J-1}\lambda^{-(k-j+1)}(|f_k|+|r_k^u|),\\
\|\Delta v_j\|&\le\rho^j\|\Delta v_0\|
  +\sum_{k=0}^{j-1}\rho^{j-k-1}(\|g_k\|+\|r_k^v\|).
\end{aligned}
\]
We prescribe the irrelevant coordinate at the UV end and compare the relevant coordinate at the terminal end. This is a comparison estimate for supplied histories, not existence by resetting a mass independently at each shell.

Choose \(0<\alpha<\min(\log\lambda,-\log\rho)\). For bulk error scale \(\epsilon\) and endpoint budgets \(B_0,B_J\), use
\[
w_j=\epsilon+B_0e^{-\alpha j}+B_Je^{-\alpha(J-j)}.
\]
Neighboring weight ratios are bounded by \(e^\alpha\). The weighted one-sided Green row sums are at most \(g_u=(\lambda-e^\alpha)^{-1}\) and \(g_v=e^\alpha/(1-\rho e^\alpha)\). If the \(2\times2\) nonnegative matrix
\[
{\cal B}=\operatorname{diag}(g_u,g_v)(b_{kl})
\]
has spectral radius below one, then the coordinatewise suprema of \((|\Delta u_j|,\|\Delta v_j\|)/w_j\) are bounded by \((I-{\cal B})^{-1}\) applied to the weighted endpoint and residual budgets. For example, take \(|\Delta u_J|\le B_J,\ \|\Delta v_0\|\le B_0\) and \(|r_j^u|,\|r_j^v\|\le w_j\); then the budget vector is at most \((1+g_u,1+g_v)\). The proof is the displayed Green bound and the positive two-component Neumann series. A limiting interpretation deals with zero weights when all input budgets vanish.

This permits an order-one UV mismatch of irrelevant data and an order-one terminal mismatch of the relevant boundary value to decay from their respective ends. To use it for the physical flow, the actual maps must supply the common-shell residual and block derivatives, matched gauge/wave coordinates, and a **relative** terminal calibration of the original Ward readout. If the terminal observable equals \(q(u_J,v_J)\) with \(|\partial_u q|\ge c>0\) and fixed derivative sign on the admitted common terminal chart, its signed residual tolerance translates to a bound on \(|\Delta u_J|\) only after including the actual \(v_J\) and transported source differences. A mere retained mass zero supplies no such calibration. Uniform bounds for each separate finite depth without a common comparison do not suffice.
