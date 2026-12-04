# Rational Loewner tests for a single padded native mask trace

Use the actual positive spatial midpoint effect E, V the original Ward source amplitude map, W=S V a positively filtered amplitude with the same source strips, where 0≤S≤I on the native Hilbert–Schmidt leg. Keep the original Z_N units, including transport factors and thermal partition ratios exactly as in WARD_HEAVY_NATIVE_ONE_PADDED_PERIOD_MASK.md. The measured matrices are G=V†V at original circumference, B=W†W and D=W†E W at the one padded circumference. No intermediate circumference is required here.

For each source direction with G>0, set ρ=B/G, d=D/G, e=d/ρ if ρ>0. The exact abstract scalar maximum J/G for J=V†EV is the function
\[
 U(\rho,d)=
 \begin{cases}
 1,&\rho=0\ \text{or}\ e\ge\rho,\\
 (\sqrt{\rho e}+\sqrt{(1-\rho)(1-e)})^2,&e<\rho .
 \end{cases}
\]
The same-source overlap has squared cosine at least ρ (since C=W†V≥B), and the scalar extremizer for its smallest overlap is realized by S a projection with W=S V. This is an abstract envelope for physical data, not a change to the physical transfer. Concavity of U on 0≤d≤ρ≤1 follows from the exact block Gram completion: for normalized G=1 take convex combinations of witnesses with B=ρ, D=d and unknown overlap C≥B. Linear PSD constraints on both blocks remain feasible. Thus any interior tangent of this envelope is a universal affine **majorant**, separately in every direction.

Choose u,s,a,b>0 with u²+s²=a²+b²=1 and a<u, and put f=ua+sb. These are a tangent at ρ=u², e=a²:
\[
 A=fb/s>0,\qquad K=\frac{f}{u^2}\left(u/a-s/b\right)>0,\qquad
 H=f\left(a/u-b/s\right)-a^2 K<0.
\]
In fact \(K=\partial_d U\), \(H=\partial_\rho U|_d\), and \(A=U-H\rho-Kd\), by differentiation. One obtains the simultaneous original source estimate
\[
                       J\preceq A G + H B + K D .
\]
For finite certification choose u,s=(n²−j²,2nj)/(n²+j²) and b,a=(m²−k²,2mk)/(m²+k²) with positive rational parameters satisfying a<u. Then A,H,K are rational and the check of a candidate lower retained source Gram is an exact Loewner/determinant comparison (for a two-dimensional E/B span, use two diagonal signs and one 2×2 determinant). Rank defects do not require an inverse. Scanning candidate tangents is safe, and the dense family recovers the exact directional bound in the interior. This is not the claim that one common tangent always reconstructs the full matrix SDP optimum.

For independently certified intervals, use \(A G_+ + H B_- + K (D_{\mathrm{poly},+}+\epsilon B_+)\), where the last term accounts for the positive slice-event enclosure \(D_{\rm true}\preceq D_{\rm poly}+\epsilon B\). To certify \(J\preceq\zeta G\) half-interval safe, compare this matrix with \(\zeta G_-\). Multiple majorants may certify different required directions; they need not share a Loewner infimum. Alternatively, avoid optimization entirely with the useful family \(J\preceq(1+t)D+(1+t^{-1})(G-B)\) for \(t>0\), obtained from \( (V-W)^\dagger(V-W)=G+B-2C\preceq G-B\) and weighted Young. This last family alone may be less sharp; unlike separate extremal ratios it still keeps the matrix geometry.

A real-data target specification: if only uniform scalar guarantees \(B\succeq\rho G\) and \(D\preceq e B\) will be available, the sharp scalar sufficient budget for desired loss \(0<\zeta<1\) is
\[
 \rho\ge1-\zeta,\qquad
 e\le(\sqrt{\rho\zeta}-\sqrt{(1-\rho)(1-\zeta)})^2.
\]
This comes from angular subtraction in the exact upper bound. It immediately tells whether **any** upper error tolerance for the mask trace is possible with the achieved unmasked overlap. In particular a regulator fit cannot repair an inadequate unmasked B/G by a more accurate D read. Exceeding that threshold means this scalar-only certificate fails, not that the true masked loss is large.

Synthetic two-source example, not physical input: \(G=I\), \(B=\operatorname{diag}(.99,.80)\), \(D=\operatorname{diag}(.04,.0001)\). Taking (n,j,m,k)=(44,9,23,1) certifies the simultaneous absolute bound \(J\prec .242 G\) by two exact rational inequalities, while the separate best uniform \(\rho=.80,\ e=4/99\) envelope is \(>.36\). This shows why maintaining correlation between positive mask response and unmasked shortening across E/B is important before feeding a wedge determinant loss test. The included replay gives 162,582 exact rational tangent comparisons including equality anchors, saturated regimes, and this separating matrix fixture. Physical baseline and padded mask matrices remain unmeasured; no Ward sign or score is inferred.
