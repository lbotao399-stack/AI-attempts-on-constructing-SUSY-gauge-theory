# Full six-link native centered N48 conditional: P negative, determinant orientation negative

The source time is 1, sink center is 17, separation \(N/3=16\), \(N=48,m=-1/2,\beta=4\log48\), and the Mark uses original AP orientation. Choose direction-one bonds at spatial coordinate 0 at times \(0,1,2\) and \(16,17,18\), all fully active. All other links in the exterior, including temporal links in the physical fixed seam convention, are identity. There is no retained q16 or q18 cap, prescribed branch weighting, or external interpolation. The two disconnected active triples have **independent pure gauge conditional** laws, each exactly
\[
 e^{\beta(5q_{-,0}+4q_{c,0}+5q_{+,0}+q_-\cdot q_c+q_+\cdot q_c)}.
\]
The signed fermion weight does not split: its cross correction is retained in every complete marked row and the common vacuum.

At all three sink read times \(h=16,17,18\) use the legitimate full magnetic profiles of each active bond (signed \(F_{1j}\) off-bond corners, \(j=2,3\)) and the literal ordered shared temporal leaves. As earlier, at the left and right endpoint use, respectively,
\[
 F^L_{01}(h)=\operatorname{Im}(q_hq_{h-1}^{-1}+q_{h+1}q_h^{-1})/4,\qquad
 F^R_{01}(h)=\operatorname{Im}(q_{h-1}^{-1}q_h+q_h^{-1}q_{h+1})/4
\]
with the missing \(q_{15},q_{19}\) identity. The source center uses the same literal center formula on its own triple. Both native spin rows \(G_\sigma=\sigma\,\mathrm{tr}(P_\sigma K D^{-1}\bar K)/48^3\) have the actual coherent adjoint \(\bar K\). Keep the original fixed gauge background for all clock reads, not shifting the gauge history along with a derivative. Ten raw signed scalars suffice, two each in order \((G_{17},E_{16},E_{18},G_{16},G_{18})\). The marks are expressed before dividing by their common signed vacuum.

## Factorized directed calculation

The local dressed AP blocks of the two triples coincide identically by time translation: all internal pair distances are 0,1,2 with identical endpoint/spin geometry. Use this identity to share a single local \(X,p\) evaluation at a given quadrature shape (not a sampling restriction that the two physical cluster fields be equal). Independently integrate the A and B precontracted color tensors in each cluster's own identical shape law. The one-bridge term vanishes from the absence of a one-adjoint invariant on either isolated cluster. At degree three use the antisymmetric \(\epsilon_{abc}\) tensors extracted by \(\epsilon/6\) and keep both \(+6\) open inverse and \(+3\) closed sea contact contractions in the established Dirac convention. All ten factorized ordered spin projections reproduce the fixed nonaligned-shape direct cube-color average to \(<10^{-40}\).

Both local tensors use the certified 205-node Chebyshev-II underlying center rule, the first 70 actual weighted nodes plus a directed pruning remainder, and the degree-nine conditional side radial/latitude/azimuth rules. Around the chosen central axis the proper color-invariant tensor coefficient does not depend on the first side azimuth; take the second side's ten exact azimuths. The central first 70 nodes thus have 437,500 common shape evaluations (70×6250). This is not a Cartesian multiplication of two clusters' quadrature evaluations. Relative likelihood shortfall is controlled by the two positive degree-80 shared Taylor factors and degree-240 central exponential Taylor (total polynomial degree≤409); absolute comparison budget follows from \(p<5.3\), \(\|X\|_2<3.83\), \(\|\epsilon X\|_F\le\sqrt2\|X\|_F\), and the complete clover row's norm≤1. Each isolated tensor has Frobenius norm bounded by 160, so truncation and positive-weight pruning cost \(<5\cdot10^{-11}\) in each tensor (same bound on both sides). No QMC sign is used.

Direct 96-bit outward full AP mesh coefficients include the six spatial classes and clocks \(0,1,2,14,15,16,17,18\); all actual crossed blocks stay color-diagonal free covariances used with their signed times. Read 512-bit side radial Gaussian, latitude and azimuth tables and positive center weights from the standard data generator. The proof code uses the same complex Frobenius ball scheme as the full five-link certificate: start compressed AP Fro radii \(2\cdot10^{-13}\), projected hopping radii \(2\cdot10^{-12}\), clover matrix radii \(5\cdot10^{-12}\), with angles and unit spin basis perturbed within those bounds. For each compressed solve, verify the residual and use exact inverse norm <9. For each Pf factor, verify the LU determinant residual and take the positive branch justified by the whole-local-fiber gap, not floating orientation. Use positive weight multiplication and outward group Fro rounding bounds for epsilon contraction GEMMs (2^-37 times product of Fro norms, inner dimension ≤750); the final sparse held-spin tensor contractions use 2^-28 times product of norms. All cross-line covariances are multiplied by 10^6 during the last multilinear contraction and the cubic factor 10^-18 restored before native division by 48³. The both-cluster posterior replay completed exit zero. Per-spin cubic radii of the output row pairs, including deterministic angle/radial errors, are bounded by \((4.55994,1.94390,1.29320,7.34545,3.10470)\cdot10^{-32}\).

## Higher bridges and genuine denominator

The common six-support AP guard gives \(g<7.90\cdot10^{-7}\), \(\|G_{As}\|<.460\), \(\|G_{Bs}\|<6.72\cdot10^{-7}\), and checks separate \(rA,rB,rs\) norms for the five actual complete/electric supports. Both local dress norms ≤3.83, so \(\tau=xyg^2<9.155\cdot10^{-12}\). The rank-24 sink feedback exponent is 12. For \(u=c_B+gx\ell_A\), \(v=c_A+\ell_Byg\), \(M=d+c_Ax\ell_A+\ell_Byu\), \(B=vxgyu\), an absolute higher-mark tail before pin/spin trace, per original isolated factor \(p_Ap_B\), is
\[
 M{78\tau^2\over 1-5\tau}+B{13\tau\over1-7\tau}.
\]
This uses the coefficientwise product \((1-z^2\tau)^{-12}(M+z^2 B/(1-z^2\tau))\). Instead of charging the worst-case pointwise isolated Pf product 28.1, integrate the retained \(p_Ap_B\) in the actual independent positive pure-gauge law: it integrates to \(E[p_A]^2<.954\). That substitution is legitimate **after** bounding the full higher-bridge tail per factor and does not drop the signed sea. Including this exact integrated bound, the spin-rank factor two, pin norms ≤1 and native \(48^{-3}\), the all-radius per-spin ≥5 tail caps for the same five pairs are \((72,64,45,98,57)\cdot10^{-32}\), all replayed with exact integer/rational inequalities.

The two locally integrated Pf factors have the same previously certified positive mean \(0.9764411717664738\) with radius \(3.33\cdot10^{-8}\), since the isolated triples are identical translated supports. The actual common Pf vacuum ratio differs from the pointwise isolated product by signed logarithm of magnitude at most \(12\tau/(1-\tau)<1.10\cdot10^{-10}\), with positivity following from the retained gap and cross-feedback homotopy. Thus the full common conditional \(Z\) is in \([.95343729,.95343744]\) in pure-gauge/flat-Pf units.

## Complete signed conditional rows, no branch mixture

The 10 cubic centers in units \(10^{-29}\), in the row order above and + before −, are
\[
 (-16.0519188,-.436014140,\ 13.3454703,.635614369,\ -2.68463343,-.0972174183,\
 1.74722466,1.54579839,\ -2.90256828,-.0752994905).
\]
Adding the higher bridge caps and decimal truncation gives each spin's actual row radius by pair
\[
 (.078,.067,.047,.107,.061)\cdot10^{-29}.
\]
The original centered electric rows use \(t_\pm=(E_{18,\pm}-E_{16,\pm})/2\). For \(b_\pm=((G_{18,\pm}-E_{18,\pm})-(G_{16,\pm}-E_{16,\pm}))/2\), retain the exact dependencies \(P=2(b_+t_--b_-t_+)\) and \(\widehat\delta=-2(G_{17,+}t_-+G_{17,-}t_+)\). Directed integer interval arithmetic on the integrated spin boxes yields, before the common \(Z^2\) division,
\[
 P\in[-1.43844563460,-.82586907640]\cdot10^{-57},\qquad
 \widehat\delta\in[-2.19576255632,-1.55833589084]\cdot10^{-57}.
\]
This is a **genuine fully active six-link local conditional negative \(P\)**, but gives the **wrong** strict determinant orientation. It is different from the earlier favorable prescribed restricted cap-mixture signs. In particular neither averaging two branch signs nor choosing a mixture weight can replace this simultaneously active native conditional. The signs persist for sufficiently small open exterior neighborhoods by finite-volume polynomial continuity, but no measure-dominance or complementary bound is proved. No unrestricted exterior Haar heavy endpoint, no all-cutoff implication and no score credit.

## Replays and dependencies

Take the last stdout line from `node n48_six_link_guard_20261203.js --table` and pass to `node n48_centered_vac_data_20261203.js`, then pipe that exact JSON into `OPENBLAS_NUM_THREADS=2 python -B -u n48_six_link_tensor_ball_20261203.py` for the directed spin rows. The guard script additionally checks all five finite tails and vacuum log guard. Run `node n48_six_link_signed_interval_20261203.js` for the centered signed interval assembly. The earlier `n48_centered_vac_20261203.py` on the same data supplies the retained **source** isolated Pf integral (its other printed isolated pair mean is not used for this six-link calculation), which is squared here by exact translation. All listed replays exited successfully.


After saving `tensor.log` and `vacuum.log` from the two Python jobs, run `python check_n48_six_link_posterior.py tensor.log vacuum.log`. This independently checks that the numerical enclosures fit the decimal input boxes of the exact wedge code, and that the source vacuum enclosure supplies the integrated factor and common six-link vacuum bounds.
