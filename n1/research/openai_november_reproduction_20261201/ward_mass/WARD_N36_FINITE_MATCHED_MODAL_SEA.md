# finite-angle matched native Ward pair and its complete charged sea (N36)

Keep \(N=36,m=-1/2\) and the actual AP Wilson–Majorana sea. We use the exact one-spatial-bond Cartan geometry, all origin averages, complete signed clover Ward rows, and orientation conventions of WARD_N36_INFINITESIMAL_MODAL_SIGN_OBSTRUCTION.md. For each mode \(j\) let the fundamental link angle at time \(s\) be \(a^{(j)}_s=\epsilon_j\cos(2\pi j s/36)\). The time index \(s\) is periodic for gauge angles; fermions still carry their actual antiperiodic seam. Both profiles are invariant under physical gauge time reflection.

For \(j=1\) set \(\epsilon_1=1/100\) or \(1/8\) exactly. For each case choose the unique \(\epsilon_{17}>0\) in \((0,1/4)\) such that the physical gauge actions agree:
\[
 {\cal E}_{17}(\epsilon_{17})={\cal E}_1(\epsilon_1),\quad
 {\cal E}_j(\epsilon)=\sum_s \left[4(1-\cos a_s^{(j)})+
                                 1-\cos(a_{s+1}^{(j)}-a_s^{(j)})\right].
\]
Uniqueness here follows directly from the sign of \(x\sin(\epsilon x)\) for every nonzero coefficient \(|x|\le2,\ 0<\epsilon<1/4\). The checker uses certified bisection and propagates the entire rational amplitude bracket through all readouts, not a best-fit floating angle. In the first case \(\epsilon_{17}\approx0.0071113967557360186\), action about \(0.0036273235394474273\). In the second \(\epsilon_{17}\approx0.08890372363406660\), action about \(0.5662236146364927\). In the smaller matched pair every actual plaquette has adjoint chord \(<0.029<1/28\): the maxima are bounded by \(2\sin(|\Delta a|)\le 4\epsilon_{17}\) for the high mode temporal faces, \(2\epsilon_1\) for the low mode spatial faces, and \(4\epsilon_1\sin(\pi/36)\) for its temporal faces. The smaller case is therefore inside the enlarged bounded-curvature heavy chart. The comparison is not merely infinitesimal.

The complete neutral marks use the **full** clovers \(E_s=\sin(a_{s+1}-a_s)+\sin(a_s-a_{s-1})\), \(B_s=\sin a_s\). Their original neutral block is exactly flat for all such fields, so use the pre-existing full AP spin Fourier factors and exact trigonometric origin averages with no angle expansion. For both amplitudes the raw divided rows give strict opposite \(P\) with \(\widehat\delta>0\) in both profiles. Before the common \(36^{-6}\), the certified approximations are:

| \(\epsilon_1\) | \(P_1\) | \(P_{17}\) | \(\widehat\delta_1\) | \(\widehat\delta_{17}\) |
|---:|---:|---:|---:|---:|
| \(1/100\) | \(-8.24467460584786\,10^{-23}\) | \(+8.42540016496632\,10^{-24}\) | \(+2.31597025363433\,10^{-22}\) | \(+2.01315500404204\,10^{-22}\) |
| \(1/8\) | \(-2.00129427914547\,10^{-18}\) | \(+2.05206487969398\,10^{-19}\) | \(+5.60017226642540\,10^{-18}\) | \(+4.88181834177213\,10^{-18}\) |

To restore the full sea, use the compressed charged two-spin determinant from WARD_N36_CROSS_ORBIT_SEA_TUBES.md, now with each site's actual adjoint phase \(\exp(\pm2ia_s)\), not the old integer-amplitude powers. Integrate no sea modes out of the finite determinant: the original free AP charged resolvent is sampled at the two endpoints of all 36 possible bond changes. The oriented ratio is the squared modulus of the resulting 72-dimensional complex determinant. The flat path is invertible throughout, since \(\|D_{\rm flat}^{-1}\|\le2\) and the perturbation norm is bounded by \(4\sin(\max|a_s|)\), strictly less than \(1/2\) even at \(\epsilon_1=1/8\).

The outward intervals give \(p_{17}/p_1\simeq1.0000925746193654\) and \(1.0145292377151819\), respectively. At actual \(\beta=4\log36\) the Wilson factor cancels exactly from this equal-action two-atom comparator. Combining the native rows using the exact relative sea weight \(p_{17}/(p_1+p_{17})\) **before taking determinants** gives a negative rather than positive \(P\) in both cases:
\[
\begin{array}{c|rr}
 \epsilon_1 & P_{\rm mix} & \widehat\delta_{\rm mix}\\\hline
 1/100 & -1.224422188959651\,10^{-23} & +2.573802861453505\,10^{-22}\\
 1/8 & -2.881630372145918\,10^{-19} & +6.239381226634592\,10^{-18}
\end{array}
\]
again before \(36^{-6}\). This differs from the positive mixture in the earlier finite reflection-orbit example; equal action and nearly equal sea weights do not settle which mixed rows dominate. For the companion checker, all finite box calculations use directed integer rounding at scale \(10^{48}\); original AP spin mesh, real-angle bisection, and complex charged elimination are independently auditable.

The fields, matching Wilson action, and actual oriented sea are exact. The two-atom weighting is a restricted comparison, not the full Haar integral or a proof at any all-cutoff running law. The strict finite values allow small matched product-Haar tubes by the existing relative density continuity argument, with no lower bound here on their volume in the global measure. No assessed sign gate.
