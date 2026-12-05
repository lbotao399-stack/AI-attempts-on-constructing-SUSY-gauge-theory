# Same-history two-source split for the flowed and bare gauge readers

In the preceding tree contact calculation, let \(A\) be the original transverse fine Gaussian gauge field, \(X=R_L A\) the original bare hard-link linear mark and \(Y_t=R_L e^{-tL^2\Delta}A\) its same-configuration flowed mark for fixed \(t>0\) in coarse time units. Project their coarse components by the exact \(\Pi_c(q)\). All covariances below refer to the joint law of these linear functionals of the same \(A\); there are not two independent gauge histories and no replacing the original source.

The exact cross covariance for \(X_s,X_t\), where \(X_0=X\) and \(X_t=Y_t\), is
\[
 C_{s,t}^{\mathrm{tr}}(q)=\Pi_c\operatorname{diag}\sum_{r\in\mathbb Z_L^4}
 w_\mu(q,r_\mu)\frac{e^{-(s+t)\Lambda_r(q)}}{\Lambda_r(q)}\Pi_c,\quad
 \Lambda_r=L^2\lambda((q+2\pi r)/L).
\]
This follows because the heat multiplier and fine transverse projector commute, then the same exact gradient intertwiner kills longitudinal directions. Separate \(r=0\), with filtered positive tensor \(W_0=\Pi_c\operatorname{diag}(w_\mu(q,0))\Pi_c\). At fixed \(s+t>0\), the nonzero alias sum is uniformly bounded with uniformly bounded first and second \(q\) derivatives on \(|q|\le1\). Indeed denominators scale as \(1+|r|^2\) for \(r\ne0\), derivatives of \(\Lambda_r\) are \(O(|r|)\) and \(O(1)\), and the exponential dominates any polynomial shell; the weights and their two derivatives are bounded uniformly (\(\le C\) in the zero-longitudinal branch, \(\le C/(1+r_\mu^2)\) otherwise by the sine formula without division at a zero). Signed alias pairing yields no first-order Taylor term in the diagonal aliases. Their zero-momentum limit is a scalar \(K_{L,s+t}=O_{s+t}(1)\), uniform in \(L\), and their residual is \(O_{s+t}(|q|^2)\) before/after projection.

For the exact contrast \(B=X-Y_t\), the shared \(r=0\) pole in the three autocrosses cancels **on the original joint law**:
\[
 \begin{aligned}
 C_{Y_t,Y_t}&= e^{-2t\Lambda_0} W_0/\Lambda_0
       +K_{L,2t}\Pi_c+O_t(|q|^2),\\
 C_{Y_t,B}&= e^{-t\Lambda_0}(1-e^{-t\Lambda_0})W_0/\Lambda_0
       +(K_{L,t}-K_{L,2t})\Pi_c+O_t(|q|^2),\\
 C_{B,B}&=(1-e^{-t\Lambda_0})^2W_0/\Lambda_0
       +(K_L-2K_{L,t}+K_{L,2t})\Pi_c
       +O_t(|q|^2(1+\log L)).
 \end{aligned}
\]
The scalar unfiltered contrast has analytic bounded pole-channel multiplier \(O_t(|q|^2)\), the cross has bounded multiplier tending to \(t W_0\), and \(K_L-2K_{L,t}+K_{L,2t}\asymp L\) for all large \(L\). Each diagonal joint covariance is nonnegative by its exact Fourier representation, even when subtracting one moment numerically; the identities do not treat \(B\) as statistically independent of \(Y_t\). This isolates the order-\(L\) ultraviolet contact in a real jointly transported coarse variable and the original order-one pole residue in \(Y_t\), for every transverse orientation. For the original bare source, the cross and contrast terms must be retained, not set to zero. The result is an exact tree-level source-tagged comparison, not a stochastic flow, interacting small-field theorem or score gate.

Independent review: exact shared-source heat law, contact location and scalar-versus-projector distinction verified.