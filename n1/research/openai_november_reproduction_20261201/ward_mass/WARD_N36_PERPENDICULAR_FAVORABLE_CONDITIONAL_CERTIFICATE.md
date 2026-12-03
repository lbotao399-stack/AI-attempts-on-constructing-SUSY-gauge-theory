# Both original N36 centered Ward signs on a perpendicular three-link conditional

On fixed flat exterior take the spatial links at \((h,\mathbf x,i)=(0,0,1),(11,0,1),(12,0,2)\) fully variable. Use \(N=36\), \(m=-1/2\), actual AP transfer and centered clock \(t=12\), full spatial pin sum with \(N^{-3}\), original coherent sign. Here \(i\) is the oriented spatial direction; unit vectors along 1 and 2 are distinct. All three links lie on different times, and the two adjacent-time links are perpendicular. Thus no plaquette contains two active links: a temporal plaquette contains spatial links in the same direction, while a spatial plaquette lies on one time. The **actual Wilson conditional** is therefore the product of three normalized \(6\beta\) Haar tilts, \(\beta=4\log36\). The full Majorana Pfaffian and marked resolvent do not separate; the calculation retains the coupled sea and valence. No independent-Haar approximation is made to a shared plaquette.

The means in the flat-Pf reference after dividing by the actual pure Wilson gauge mass, prior to signed vacuum division, satisfy
\[
 P_{\rm raw}\in[-4.12,-2.34]10^{-49},\qquad
 \widehat\delta_{\rm raw}\in[.606,1.66]10^{-49},\qquad
 Z_{\rm raw}\in[.97506040,.97506047].
\]
Thus after signed vacuum division the original two-history signs are \(P<0,\ \widehat\delta>0\) (one may use \(P/Z^2\in[-4.34,-2.46]10^{-49}\), \(\widehat\delta/Z^2\in[.637,1.75]10^{-49}\)). This is one genuine fixed-exterior Haar conditional at physical clocks, not the fully unrestricted ensemble or a uniform-in-\(N\) endpoint.

## Marked closure and preserving the cancellation

With \(q_c\) at time 12 in dir. 2 and \(q_s\) at time 11 in dir. 1, the spatially summed stencil keeps the full magnetic profiles at 11/12 and none at 13. Electric clovers have \(+\operatorname{Im}q_c/4\) at 11 (dir. 2), \(-\operatorname{Im}q_s/4\) at 12 (dir. 1), and \(-\operatorname{Im}q_c/4\) at 13 (dir. 2), each at its two spatial endpoints with the corresponding \(\gamma_0\gamma_i\). The active link's own-time electric term cancels. The code uses both magnetic planes at all eight appropriate sites and the same ordered Gamma-source orientation as the earlier original centered replay. No translated or moved clock.

The deterministic directed-guard replay gave these normalized raw cubic spin projections, in \(10^{-25}\):
\[
\begin{array}{c|rr}
 h&G^B_\pm&G^E_\pm\\
11&(25.976805176949,\ 33.470322735968)&(1.639988472444,\ .041394907403)\\
12&(-.395489667179,\ .012215442566)&(9.754843075244,\ 5.418781848896)\\
13&(0,0)&(-.324622859735,\ -.007117080011)
\end{array}
\]
Each entry has absolute error bounded respectively by \(2.15,5.4,1.65,3.5,.60\) in units \(10^{-26}\) for \(E11,B11,E12,B12,E13\), including all higher bridges. Magnetic 13 is identically zero.

Let \(b_\sigma=-G^B_\sigma(11)/2,\ t_\sigma=(G^E_\sigma(13)-G^E_\sigma(11))/2,\ c_\sigma=G^B_\sigma(12)+G^E_\sigma(12)\). The exact native centered cancellation gives \(P=2(b_+t_- - b_-t_+)\); using \(c_1=c_+-c_-, c_2=c_++c_-\), \(\widehat\delta=-2(c_+t_-+c_-t_+)\). Interval evaluation in these variables gives the stated enclosures (unrounded bounds approximately \([-4.109,-2.353]10^{-49}\) and \([.60697,1.6512]10^{-49}\)). Their cubic-only midpoints are \(-3.22479944464965\cdot10^{-49}\) and \(1.11238396585741\cdot10^{-49}\), but the sign claims use the intervals.

## Replay and errors

Run `replay_n36_perpendicular_centered.py`, `verify_n36_perpendicular_centered_ap.py`, and `verify_n36_perpendicular_centered_nodes.py` (NumPy/SciPy and `OPENBLAS_NUM_THREADS=1`), then `verify_n36_perpendicular_centered_budget.js` and `verify_n36_perpendicular_centered_determinants.js` with Node. These are the weighted Chebyshev midpoint replay, outward AP supplier, interval quadrature node check, positive fixed-point error budget, and independent integer assembly of the two determinants. These use the same full \(36^3\) spatial mesh with resummed AP temporal kernel and the same spin covariances as the previous original N36 local and centered certificates. Source grade three integrates \(q_0\) using six axial points at radius 1/4 and the exact common \(E[t r^2L]\) correction; grade one cancels, and all grades at least five have a uniform analytic bound. After source integration each marked polynomial has degree at most nine per sink quaternion. Fix the \(q_c\) axis by simultaneous color covariance, integrate the relative cosine by GL5, then use 250 explicit Chebyshev-II nodes in each original independent radial weight. The true exponent is substituted only in the actual weights; exactness proof truncates the positive shifted \(e^{6\beta(t+1)}\) at degree 480 (argument below 173, relative error \(<4.1\,10^{-82}\)). Resulting radial degree at most 489 is covered by degree 499. Directed node check gives radial relative weight error \(<1.64\,10^{-11}\), quaternion component error \(<4.10\,10^{-14}\), latitude relative weight error \(<1.6\,10^{-15}\), and omitted normalized Wilson mass \(<1.364\,10^{-17}\). The Cheb replay keeps 27,760 nodes.

The full shifted Wilson-Dirac matrix uses the union of the source 24 coordinates and two active sink bonds with 48. The outward AP checks give cross-cluster norms \(<9.22\,10^{-6}\), with error \(<5\,10^{-15}\), and \(\|G_{B_1B_2}\|,\|G_{B_2B_1}\|<.0941\). The same local dress bounds \(x\le2.15,y\le2.75\) follow for both parallel/perpendicular free bond projectors by rotational equivalence of isolated bonds and the off-diagonal Neumann bound. Thus \(\|X_B G_{BA}X_A G_{AB}\|<5.027\,10^{-10}\), rank at most eight, and the genuine vacuum Pfaffian is positive throughout the compact fiber by a homotopy. Actual guarded maximum solve residual \(5.04\,10^{-12}\), LU residual \(6.26\,10^{-12}\), D-assembly \(1.82\,10^{-12}\), and minimum approximate determinant \(>.62\). Together with exact inverse norm \(<2.14\), the operation bounds are \(\|X-\widehat X\|<2\,10^{-9}\) and relative local Pf error \(<2\,10^{-8}\), as in the [parallel centered proof](WARD_N36_FULL_CENTERED_COUPLED_CONDITIONAL_CERTIFICATE.md).

The explicit positive error-budget script computes cubic arithmetic errors \((1.733,4.393,1.298,2.801,.441)\,10^{-26}\) and traced \(\ge5\) bridge bounds \((.333,.852,.248,.536,.084)\,10^{-26}\) in the table's order \(E11,B11,E12,B12,E13\). Its ingredients are the rowwise outward AP projection-free matrices and their errors, the undivided signed cubic with the \(-\tfrac12\mathrm{tr}K\) term, a nonnegative norm product recurrence including all Pf and weight errors, and the positive tail \([M((1-\tau)^{-4}-1-4\tau)+B((1-\tau)^{-5}-1)]\) in \(\tau=\|K\|\). It uses source pin norm .177 and rescale .56 for cubic, full norm .708 for the tail, respective sink pin norms .354 electric/.708 magnetic, rank-two spin trace, and \(N^{-3}\). The exact same finite trace rule bounds weighted quadrature errors within an extra \(10^{-28}\). All error caps are outward slack; do not subtract the tiny tail through a floating evaluation of \((1-\tau)^{-4}-1-4\tau\).

The normalized decoupled vacuum numerical center is the analytic \(E_{6\beta}L_0^2\) times the measured *joint* local sink vacuum mean .9833046251868964, giving .9750604352991012. The actual full vacuum differs by the factor \(\det(I-K)^{1/2}\), within \(2.02\,10^{-9}\) relative to one. Its local Pf and normalized quadrature errors yield the \(Z_{\rm raw}\) interval above. No sea correction is replaced by a gauge factor in the final enclosure.

Since finite conditional partitions and raw responses are continuous in the frozen exterior and the inequalities are strict, the two conditional signs persist on a nonempty open neighborhood of the flat exterior. This gives positive-measure exterior support for the joint signs. It does not price this neighborhood against other exteriors or establish the arbitrary-cutoff integrated sign at \(m=-1/2\).
