# X3: the free signed asymptotic on the native truncated massless law

Let \(x,y=x+Re_4\) be the literal opposite-chirality marks, \(1\ll R\le \beta^{1/128}\), \(\beta=4\log N\). Let \(T\) be their original crossed cubic (fixed Grassmann ordering and color epsilon at each end), and \(B_b=(D^{-1}-I)1_{[b,1]}(|D|)\) on the regular sea. The projected free massless value is \(T_{\rm free}\). The original normalized massless AP law is \(p_0\); all expectations below use its actual partition.

**Result.** On all admitted cutoffs,
\[
 \mathbb E_0|T(B_{\beta^{-1/8}})-T_{\rm free}|=o(R^{-9}).
\]
With the checked even/odd kinetic bridge, the same holds for \(b=\beta^{-q}\), \(1/8\le q<1913/5760\), and at the limiting exponent with \(b=\beta^{-1913/5760}(1+\log\beta)^s\), \(s>2/3\).

## Weak-curvature box in the unconditioned law

Set \(m=\beta^{-5/64}\), \(\lambda=\beta^{-11/64}\), \(S=Cm^{-1}\log\beta\). Choose an embedded box of radius \(S\) with both marks in its interior at distance at least \(cS\) from its boundary. The original half-beta thermal bound gives \(\mathbb E_0\sum_p |1-U_p|^2\le CV/\beta\). Native AP translation (moving the seam by a unitary sign frame) gives the bound \(C/\beta\) at each chosen plaquette orientation and site. Hence
\[
 p_0(\max_{p\text{ in box}}|1-U_p|>\lambda)
 \le CS^4/(\beta\lambda^2)=O(\beta^{-22/64}(\log\beta)^4).
\]
On the complementary good event, recursively gauge-fix coordinate links on the successive coordinate faces. A remaining direction-\(j\) link differs from its face value by at most \(CS\) plaquette chord defects, by stepping through the earlier coordinates in their exact tree gauges. Thus every interior link is within \(\delta=CS\lambda=O(\beta^{-6/64}\log\beta)\) of identity. Each color epsilon is separately gauge invariant, so this does not replace or move either mark.

## A comparison covariance, not a comparison sea

Use \(G=D_m(U)^{-1}\), \(D_m=D+m(1-D)\), and the flat AP counterpart \(G_f\). Normality and the GW circle give \(\|G\|\le m^{-1}\); locality and exponential conjugation give a weighted inverse bound \(C/m\) at rate \(cm\), uniformly on admitted fields. An AP free Fourier sum in four dimensions gives \(\|G_f e_z\|\le C\) at either mark (the inverse-square sum is bounded). The gapped Wilson sign resolvent identity, between the two actual Wilson operators, gives \(\|(D-D_f)P_{\rm inner}\|\le C(\delta+e^{-cS})\) on a box strictly inside the good box. Indeed the finite-range Wilson difference is \(O(\delta)\) on the box, and the gapped resolvent applied to the inner projection has an exponentially small outer tail; no patched configuration is needed.

Split the free column into inner and outer pieces in \(G-G_f=G(D_m^f-D_m)G_f\). This gives \(\|G e_z\|\le C+C\delta/m+o(1)\), and the left-leg bound follows by normality. Applying the same identity with both bounded legs yields \(O(\delta)\) at the literal crossed block plus exponentially small terms, by choosing the fixed \(C\) in \(S\) large. The opposite-chirality block of \((G-I)/(1-m)\) is the odd part of \(B(1+mB)^{-1}\), namely \(B(1+m^2 B^\dagger B)^{-1}\); denote the resulting comparison kernel by \(B^{(m)}\). The flat massive-to-massless crossed block difference is \(O(m)\) by the same bounded free legs. The massless flat crossed block is \(O(R^{-3})\). Therefore the fixed cubic differs from \(T_{\rm free}\) by \(o(R^{-9})\) on the good event since \((m+\delta)R^3=o(1)\). On the bad event its expected absolute contribution is bounded by \(Cm^{-3}p_0(\mathrm{bad})=O(\beta^{-7/64}(\log\beta)^4)=o(R^{-9})\), plus the free value times the bad probability. Nothing changes the mass in the Pfaffian law.

## Return from the regulator to the sharp floor

Use the native averaged count \(\mathbb E_0 n(s)/V\le C(s^4+\beta^{-1}+V^{-1})\). A band block between the two marks has norm at most its multiplier sup times the geometric mean of the two endpoint diagonal projector traces. Cauchy–Schwarz and translation give the averaged count bound for the smallest band without assuming independence. For sharp cubic terms with a smallest band in \([b,m)\), sum the two larger scales at fixed smallest scale \(s\); this costs \(Cs^{-2}\) besides the \(s^{-1}\) narrow multiplier. The result is \(C[m+(\beta^{-1}+V^{-1})b^{-3}]\). For terms with a massive line below \(m\), use its \([0,m]\) envelope and the global \(C/m\) for each leg, giving \(C[m+(\beta^{-1}+V^{-1})m^{-3}]\). In the difference of the all-hard terms, telescope the cubic and use the exact multiplier difference \(Cm^2/\sigma^3\) on the changed line. The minimum-scale estimate then gives
\[
 Cm^2\sum_{s\ {\rm dyadic}\ge m}s^{-5}(s^4+\beta^{-1}+V^{-1})
 \le C[m+(\beta^{-1}+V^{-1})m^{-3}].
\]
With \(b_0=\beta^{-1/8}\), these three bounds are \(o(R^{-9})\), in absolute expectation. In particular the tightest mass power is \(5/64>9/128\).

For a lower \(b\), apply the [even](x3_native_even_cutoff_kinetic_bridge_0212.md) and [odd](x3_native_odd_cutoff_transfer_bridge_0242.md) native all-soft bridge:
\[
 C[b_0+\beta^{-5/6}b^{-2}
       +(1+\log\beta)^2\beta^{-16/15}b^{-3}+V^{-1}b^{-3}].
\]
The mixed hard cases with \(j=1,2\) soft lines are bounded by the minimum-band count and summing the remaining legs, giving \(C[b_0+(\beta^{-1}+V^{-1})b^{-j}b_0^{-(3-j)}]\). In the stated range all but the three-soft curvature term have a strict power margin at \(R=\beta^{1/128}\). The latter fixes \(q_*=(16/15-9/128)/3\); the log improvement at equality follows by division by \((1+\log\beta)^{3s}\).

This is an ambient regular-sector result at the literal clock. The contribution from smaller nonzero singular values and the mixed exact-zero raw term are separate. Neither is estimated here; no unfiltered X3 sign or score change follows.
