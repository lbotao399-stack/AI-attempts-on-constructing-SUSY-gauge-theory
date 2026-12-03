# A polynomial AP clock for a radial curvature-weighted odd source

Use the same original near-pole Wilson–Majorana AP history as the [radial curvature packet](ODD_NATIVE_RADIAL_AMPLITUDE_CLOCK.md). Let \(M=|B_L|\) be its scalar gauge multiplier, \(P\) the native [unit axial-tree odd blade](ODD_NATIVE_AXIAL_TREE_AP_CLOCK_SUPPLIER.md) based at the same root, and \(O=MP\). Unlike the one-clock proof, here the spatial curvature packet radius \(L\) and the fermion blade radius \(L_f\) are independent. \(M\) commutes with \(P\), \(P^2=1\), and the exact actual even clock is \(C_O(0)=\mathbb E_{\rm phys}M^2\). All traces keep the original Gauss projection, spin seams and signed partition.

For self-adjoint \(Y,Z\), use the real AP cross form
\[
 C_{YZ}(t)=\operatorname{Re}\operatorname{Tr}_{\rm phys}(T^{N-t}Y T^t Z)/Z_N .
\]
Pair the two coherent eigenstate orientations. Relative to their common positive middle factor, their weight is \(2\cosh((N/2-t)\Delta)\), where \(\Delta\) is the signed logarithmic transfer-energy difference. It decreases from \(t=0\) through \(N/2\), for every transition; equal energies cause no loss. Thus both \(C(t)\) and \(C(0)-C(t)\) are positive semidefinite forms on a real family of self-adjoint marks. Now \(C_{OP}(0)=\mathbb E_{\rm phys}M\) and \(C_P(0)=1\). Cauchy–Schwarz in the two forms gives
\[
 C_O(t)\ \ge\
 \frac{\big[\mathbb E_{\rm phys}M-
       \sqrt{C_O(0)\,(1-C_P(t))}\big]_+^2}{C_P(t)}
\]
whenever \(C_P(t)>0\). The inequality compares the full original AP spectra; it does not replace the kinetic kernel or ask for a square-root commutator of \(M\).

The [fixed transported plaquette limit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md#the-complete-fine-law-on-the-angular-good-event) gives, for each fixed \(L\), convergence of the first and second radial moments of \(\sqrt\beta B_L\) to those of a nondegenerate isotropic three-color centered Gaussian. Uniform moments and the exponentially small excluded signed vacuum apply to the original gauge multipliers; no auxiliary radial distribution is assumed for the finite theory. The limiting ratio of the first radial moment to the square root of the second is \(\sqrt{8/(3\pi)}\), independently of the scalar variance. Diagonalize this fixed-patch result to choose an increasing \(L(N)\le\beta^{1/5}\) for which \(\mathbb E_{\rm phys}M\ge c_*\sqrt{C_O(0)}\) with a uniform \(c_*>0\). The [native variance lower bound](ODD_NATIVE_FISHER_VARIANCE.md) gives \(C_O(0)\ge c/(\beta L(N)^4)\) on the same history. No quantitative growth of the curvature radius \(L(N)\) is assumed.

In contrast, take \(L_f=\beta^\alpha\) for any fixed \(0<\alpha<1/4\). The already proved axial-tree blade has \(C_P(1)\ge1-C/L_f\). The same two-arc weight is convex in real \(t\), so at integer \(0\le t\le N/2\) its successive losses are at most its first loss. In particular \(1-C_P(t)\le Ct/L_f\). Combining the inequalities with sufficiently small \(c_\alpha>0\) yields the polynomial relative clock
\[
 C_O(t)\ge c\,C_O(0)\qquad(0\le t\le c_\alpha\beta^\alpha).
\]
Thus the correlation clock is polynomial even when the curvature-smearing radius is chosen by a slow diagonal limit. This is for the radial-blade source \(MP\), not the one-color linear Clifford contraction. On the intended logarithmic trajectory these clocks still shrink to zero in physical time. The separated \(N/3\) witness and the inclusion of the tuned mass in the native strip are open.
