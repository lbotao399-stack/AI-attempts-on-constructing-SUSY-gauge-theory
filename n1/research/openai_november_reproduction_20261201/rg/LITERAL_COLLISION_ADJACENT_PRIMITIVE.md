# One literal collision coefficient has an adjacent primitive

Take the fixed labelled operator \(O_x=\lambda_x^TC\lambda_x/2\) in the microscopic mass convention \(e^{-S}\). Insert its independent source at fixed co-tuned history. Propagate that label to the common retained chart with the exact complete kernel; this does not differentiate the blocking parameters or replace the operator by a coarse bilinear. Fine translation invariance for this even onsite operator and the true AP partition give exactly
\[
G_j[O_x]=-\frac1{N_j^4}\partial_m\log Z_j(m_j).
\]
The identity uses the original signed partition and the full coincident Berezin scalar, not a separated product or a free subtraction.

For \(-B/\beta_j\le m_j\le0\), the [same-base scalar density estimate](../ward/NEAR_POLE_CONNECTED_SCALAR_DENSITY_CONCENTRATION.md) yields \(|G_j[O_x]+f_{N_j}'(m_j)|\le C\beta_j^{-1/12}\), where \(f_N\) is the flat AP log Pfaffian per site. At finite cutoff \(f_N''\) is uniformly bounded in the relevant fixed small mass interval; the four-dimensional integrable inverse-square estimate controls the small Fourier neighborhood. The Riemann sum for \(f_N'(0)\) tends to the derivative of the free pressure:
\[
 f_\infty'(0)=\frac{6}{(2\pi)^4}\int_{[-\pi,\pi]^4}
       \frac{W(p)}{W(p)^2+\sum_\mu\sin^2p_\mu}\,d^4p,\qquad
       W(p)=\sum_\mu(1-\cos p_\mu).
\]
The numerator and denominator near the origin have the same order, and other sine-zero corners have positive \(W\). Thus \(A_j=G_j[O_x]+f_\infty'(0)\to0\). With the chart preserving this literal labelled coefficient, its entry of the [adjacent cross defect](ADJACENT_MARKED_CROSS_DEFECT.md) is exactly \(A_{j+1}-A_j\). This is one actual vanishing primitive; it needs no summable estimate on the isolated cutoff errors.

The assertion concerns the one-point scalar in its fixed cutoff units at real near-pole masses. It does not give a renormalized nontrivial continuum scalar, its mixed coefficient with a separated Ward row, or an estimate for that separate row. If a physical chart adds its own scaling and mixing, those factors must be controlled before using this primitive there.
