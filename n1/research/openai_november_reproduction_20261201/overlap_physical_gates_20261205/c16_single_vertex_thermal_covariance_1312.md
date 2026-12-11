# Conditional second-row covariance from single-vertex adjoint thermal updates

2026-12-11 13:12 UTC. A sufficient local test for the conditional covariance premise in the 12:42 quantitative C16 packet argument. No independence across the tree or across coarse cells is assumed, but actual one-vertex conditional minorization is required and not proved here.

In one second-block cell with \(q\) sites and fixed root, write the true normalized row on an input as \(q^{-1/2}(v_0+\sum_{i=1}^{q-1}\operatorname{Ad}(R_i)v_i)\). The \(R_i\) are the actual root-path variables, the \(v_i\) are the frozen first-block site values (with any fixed unitary frames absorbed), and the spin factors are spectators. Let \(\gamma=c/(1+\kappa)\). Suppose every true single-vertex conditional law, given all other vertex variables, the incoming exterior and available past, dominates with mass \(c_0>0\) a genuine centered left or right translate of the normalized SU(2) heatbath density \(e^{\kappa s}\), \(s=\tfrac12\operatorname{Tr}R\), with \(0\le\kappa\le K\) and \(\gamma\le c_0 c_{\rm HB}/(1+K)\). This can be replaced by the direct conditional second-moment statement below. This assumption concerns root-path **vertices** while other vertex frames are held fixed. Varying one underlying edge alone generally changes descendants and would not justify it.

The heatbath law satisfies \(\mathbb E\operatorname{Ad}R=\rho I\), \(\rho=1-\frac43\mathbb E(1-s^2)\); hence for any complex color-spin vector \(v\)
\[
 \inf_w\mathbb E\|\operatorname{Ad}(R)v-w\|^2
 =(1-\rho^2)\|v\|^2\ \ge\ c_{\rm HB}(1+\kappa)^{-1}\|v\|^2 .
\]
The variance is unchanged by translating the law in the group. For large \(\kappa\), substitute \(u=\kappa(1-s)\) in the Haar trace density; its resulting density is proportional to \(e^{-u}\sqrt{u}\sqrt{2-u/\kappa}\) on \([0,2\kappa]\). Fixed subintervals give \(\mathbb E(1-s^2)\gtrsim\kappa^{-1}\) and the gamma bound gives the matching upper estimate. For bounded \(\kappa\), compactness and the nondegenerate Haar density give a positive lower bound. The \(1/\kappa\) rate here is for the full vector norm, not every scalar matrix-entry direction: scalar/symmetric matrix tests can have the smaller \(1/\kappa^2\) variance.

Let \(T=\mathbb E\|v_0+\sum_{i\ne0}\operatorname{Ad}(R_i)v_i\|^2\), in the actual conditioned cell law. Conditioning on every variable but one makes the other sum a fixed offset, so the preceding conditional lower criterion gives \(T\ge\gamma \|v_i\|^2\) for each \(i\ne0\). With \(N_v=\sum_{i\ne0}\|v_i\|^2\), this implies \(N_v\le(q-1)T/\gamma\). The triangle/Cauchy bound also gives \(\|v_0\|^2\le2T+2(q-1)N_v\). Thus
\[
 \mathbb E\|B_C v\|^2=\frac{T}{q}
 \ge \frac{\sum_i\|v_i\|^2}{q\,[2+(2q-1)(q-1)/\gamma]} .
\]
Applying this to every fixed packet input gives precisely the positive conditional operator covariance required for the martingale rank estimate, without comparing the joint law to a product distribution. For fixed \(q\), a lower \(c_0\) and \(K=O(\beta)\) would pay only polynomial loss in \(\beta\). This reduction covers the root-only case as well.

The actual coarse Pfaffian-and-collar conditional vertex law has not been shown to minorize such a translated thermal component. In particular the independent isolated last-edge heatbath law does not prove this for a coordinated incident-edge vertex change under the full retained measure. A chart with absent independent vertex directions, vanishing collar fraction, or persistent protected modes must be budgeted separately. This result supplies no uniform logarithmic tail or next physical-scale admission.
