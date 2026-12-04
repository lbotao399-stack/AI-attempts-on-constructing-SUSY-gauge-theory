# Sharp spectral-tail budget from one physically shortened right arc

Use the original complete coherent source span and transfer, with the same normalization as [the relative midpoint certificate](WARD_NATIVE_ARC_MIDPOINT_RELATIVE_TAIL.md). Rescale \(\|T\|=1\) throughout. Fix \(1\le d\le a\). Let \(A\) be the Gram of \(T^bOT^{a-d}\), and \(G\) the Gram of \(T^bOT^a\), both in the **same** overall units. Neither a change of action nor normalization by a shortened vacuum is implicit. If the bare transfer is rescaled as \(\widetilde T=T/L\), use the common denominator \(Z_N/L^N\) for both raw Grams formed with \(\widetilde T\); relative to unreduced transfer powers, this multiplies the shorter Gram by \(L^{2d}\). If the shorter measurement is quoted with its own vacuum denominator, also restore its original vacuum ratio. Put \(y=T^{2d}\in[0,1]\) on the shortened right leg. The right spectral resolution gives a positive matrix measure with zeroth moment \(A\), first moment \(G\). For the bad spectral interval \(y\le z\), \(0<z<1\), let \(H\) be its propagated tail Gram, namely its contribution to the first moment.

The exact closed two-reading relaxation for the unknown matrix \(H\) is
\[
 0\preceq H\preceq G,\qquad
 H\preceq\frac{z}{1-z}(A-G).
\]
Indeed \(y\,\mathbf1_{y\le z}\le\frac z{1-z}(1-y)\) pointwise. For the converse, put matrix masses
\[
 W_1=G-H,\qquad W_z=H/z,\qquad
 W_0=A-G-\frac{1-z}{z}H
\]
at \(1,z,0\) respectively. The hypotheses are exactly the positivity of these three masses; they give the required total, first moment and spectral tail. No commutation among \(A,G,H\) is required. A compact endpoint atom or equality case belongs to the abstract closed relaxation, not necessarily to the spectrum of a physical Wilson transfer. If the actual bad set is strict rather than including the threshold, the necessity bound still applies; near threshold one may need to distinguish exact attainability from a supremum.

Thus on the support of \(G\) a sufficient source-span relative bound is
\[
 \eta\le \min\!\left\{1,\frac z{1-z}
   \left\|G^{-1/2}\bigl(A-G\bigr)G^{-1/2}\right\|\right\},
 \qquad z=e^{-2dE_*},
\]
where the positive difference is compressed to that support and the inverse handled there. Read this as a certified coefficient that works for every source direction, not as an upper bound on a hypothetical chosen statistic without the original propagated normalization. For a single direction with \(A=a_0,G=g_0\), the maximum feasible \(H\) exactly equals \(\min(g_0,z(a_0-g_0)/(1-z))\). This improves or matches the previous direct Markov bound \(\min(g_0,za_0)\) from the same two readings; in the useful regime \(g_0>za_0\) the improvement is strict. For instance \(A=1.01G,\ z=1/2\) gives a relative tail at most \(0.01\), rather than \(0.505\). The actual \(A-G\) can be very small and is the important extra information already present in the two measurements. Outward interval arithmetic should enclose this difference on the full native source span before using the angular loss certificate.

The companion replay verifies 24,576 exact rational matrix checks (4,036 noncommuting fixtures), including the three-atom completion. No physical shortened Gram or sign bound is evaluated here.
