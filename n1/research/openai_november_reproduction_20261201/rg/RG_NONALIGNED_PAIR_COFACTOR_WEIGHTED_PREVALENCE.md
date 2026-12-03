# Nonaligned pair failures in native cofactor units on the shrinking mass strip

For the [exterior-only aligned-field test](RG_NONALIGNED_PIVOT_EFFECTIVE_FIELD_TEST.md) take two adjacent parallel links, sharing exactly one Wilson plaquette. Let \(u=|A|-1,\ v=|B|-1\) for the five frozen staple sums and choose an acceptance threshold \(1<\gamma<16\), accepting \(u,v>0\) and \(uv\ge\gamma\). On accepted pairs the alignment and stiff/loose heatbath estimates have \(\tau\le\gamma^{-1/2}<1\). Also \(u,v\ge\gamma/4\) since each upper bound is four; the requisite effective-field lower thresholds are thus uniform. This is a less restrictive alternative to demanding \(|A|,|B|\ge4\), with a different constant conditional acceptance.

The ten single-active faces all contain the common link axis. On the entire fiber of any exterior their total Wilson deficit is at least
\[
 D_H\ge10-|A|-|B|=8-u-v .
\]
If either lower field is nonpositive, \(D_H\ge4\). Otherwise \((4-u)(4-v)\ge0\) implies \(u+v\le4+uv/4\): on a failure, \(D_H\ge4-\gamma/4\). This tests the exterior only and keeps every signed completion. It needs no local estimates of the Pfaffian on a failed chart.

Use the existing [prescribed-axis reduced-coupling estimate](../majorana_elimination/separated_center_ward_covariance.md) **before** restoring the local Boltzmann penalty. On its angular/centered mass strip \(m\ge-b/\beta,\ b<.77\) within the original bare cap, reduce only the ten indicated Wilson face couplings to \(\lambda\beta\) for fixed \(0<\lambda<1\) and keep every original fermionic link. The integral of the norm \(F_j\) of a complete undivided orthonormal \(2j\)-cofactor in the reduced law, in original signed \(Z_m\) units, is at most \(8(\beta/c_b)^j\lambda^{-15}\). On the failed exterior, restoring the full ten couplings multiplies the density by at most \(e^{-(1-\lambda)\beta(4-\gamma/4)}\). Therefore
\[
 \frac{1}{Z_m}\int_{\rm failed} F_j e^{-\beta E}\,dU
 \le 8(\beta/c_b)^j\lambda^{-15}
     e^{-(1-\lambda)\beta(4-\gamma/4)} .
\]
The corresponding statement for the clipped paired-singular-value product follows directly before taking \(F_j\le(c_b/\beta)^{-j}H_{c_b/\beta}\). For \(\gamma=3/2\), \(\beta=4\log N\), the log-\(N\) exponent is at most \(-29/2\) for a fixed pair or \(-21/2\) after a deterministic \(O(N^4)\) union: take \(N\to\infty\) at fixed \(\lambda\), then \(\lambda\downarrow0\). More generally a deterministic \(O(N^d)\) family has exponent at most \(d-16+\gamma\); choosing \(\gamma\) closer to 1 buys a stronger exponent but weakens the minorization margin. For an adaptive schedule use a protected deterministic union or separately verify its selection law.

This is an absolute bound in the **original native cofactor units**, not merely a pure Wilson typicality statement. It includes \(m=-12/(25\beta)\) but not the fixed \(m=-1/2\) endpoint at large \(N\). It does not control the accepted-chart full marked Pfaffian tilt, prove a lower scale for the actual propagated current, or settle the genuine Ward sign.
