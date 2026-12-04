# Curvature-only site-local spectral density for the native Wilson transfer

Keep the actual static spatial Wilson–Majorana transfer and on-site pin \(e_x\) of AP_NATIVE_SITE_LOCAL_SPECTRAL_DENSITY, including the native inverse in \(S_U\). Let \(2\le R\le N/4\). Include all faces in the contractible coordinate neighborhood \(\|y-x\|_1\le R+2\), lifted about \(x\), and define
\[
 \kappa_R=\max_{p\text{ in this patch}}\|\operatorname{Ad}(U_p)-I\|.
\]
One can slightly shrink the patch by using only the coordinate side strips below. There is no requirement on exterior links, nor that the original frame be close to identity.

For every site pin and \(0\le u\le1\),
\[
 \langle e_x,{\bf1}_{[-u,u]}(S_U-I)e_x\rangle
 \le C\left(u+N^{-1}+R\kappa_R+\frac{\log(2+R)}R\right)^3 .
\]
The same curvature scale, cubed, bounds the onsite vacuum-projector entry difference to the local-only patched transfer defined in the coordinate frame below. A global weak-link claim or a global mass gap does not follow.

## Exact non-Abelian side strips

For each site \(y\) in the lifted patch, fix the signed coordinate path \(\gamma_y\) from \(x\) taking axis 1, then 2, then 3. In the convention that \(U_{ab}\) acts from the fiber at \(b\) to that at \(a\), let \(G_y=U(\gamma_y)\), the original fundamental \(SU(2)\) path product. The transformed link is exactly \(G_y U_{y,y+e_i}G_{y+e_i}^{-1}\). Extend this site gauge arbitrarily outside the patch without changing the native transfer or the AP convention. To transform \(\gamma_y e_i\) to \(\gamma_{y+e_i}\), slide its last positive \(i\)-step across the later axis blocks, one signed step at a time, then append to the \(i\)-block (cancel its final negative step if \(y_i-x_i<0\)). The number of commutations is \(\sum_{j>i}|y_j-x_j|\le R+1\) for links touching the ball of radius \(R\). Each commutation changes the based path product by a conjugated original single plaquette (possibly inverse); its four vertices stay in the patch because every moved coordinate is either an endpoint or an intermediate monotone coordinate. In the adjoint norm
\[
 \|O_1\cdots O_n-I\|\le \sum_j\|O_j-I\|
\]
for orthogonal \(O_j\), and inverse and conjugation do not change the norm. Thus the link defect of the original \(SU(2)\) field in this gauge is at most \((R+1)\kappa_R\). This is a side strip of width one, not a disk with \(O(R^2)\) plaquettes. Signs of central lifts do not matter in the native adjoint transfer. Inserting this \(\eta\) into the site-local sparse-pencil result gives the claim, with identical central pins transformed covariantly. One can keep the maximum **sum of individual plaquette norms along the side strips** in place of \((R+1)\kappa_R\) if directional data are available.

If a bound \(\kappa_R\le\kappa\) holds throughout admissible radii, taking \(R\) of order \(\sqrt{\log(2/\kappa)/\kappa}\), capped at \(N/4\) and clamped at small radii, gives a deterministic scale at most \(C(\sqrt{\kappa\log(2/\kappa)}+\log(2+N)/N)\) for \(0<\kappa\le1\); use the largest patch when \(\kappa=0\). In the usual fundamental Wilson variable \(V_p=1-\mathrm{ReTr}(U_p)/2\), one has \(\|\operatorname{Ad}(U_p)-I\|^2=4[1-(\mathrm{ReTr}(U_p)/2)^2]\le 8V_p\).

## Positive native mark or signed domination

Let \(\nu\) be the original **positive** mark (or a positive measure dominating the total variation of an original signed mark), with \(\nu(1)\le C_M\). Suppose the actual individual spatial plaquette moments satisfy \(\int V_p\,d\nu\le C_M B\) in this patch. The estimate applies to a fixed-time native transfer readout even if the measure is on whole histories: the calculation fixes the spatial links at that time and does **not** approximate the ordered transfer product in time. With \(a=u+N^{-1}+\log(2+R)/R\), pointwise upper bounds by both \(1\) and \(C(a+R\kappa_R)^3\) give
\[
 \int \langle e_x,{\bf1}_{[-u,u]}(S_U-I)e_x\rangle\,d\nu
 \le C C_M\left(a^3+R^5 B\right).
\]
Indeed \(\min(1,(R\kappa_R)^3)\le R^2\kappa_R^2\) and the sum of plaquette expectations bounds the maximum over \(O(R^3)\) genuine faces. No independence assumption is used. The same bound with \(u=0\) controls the absolute marked difference of corresponding onsite Wick entries after choosing the patch gauge and transforming the pins in both fields. For an original signed mark this is an *absolute error bound*, not signed positivity. For \(\log(2/B)\) small compared to the spatial extent, choose \(R\asymp B^{-1/8}\log(2/B)^{3/8}\), when \(2\le R\le N/4\). The additional scale in the averaged cubic error is then \(O(B^{3/8}\log(2/B)^{15/8})\).

If instead the original positive mark has uniform exponential tails \(\nu(V_p>t)\le C_M C \exp(-ct/B)\), a union bound and layer cake give \(\int(\max_p V_p)^{3/2}d\nu\le C C_M[B\log(2+R)]^{3/2}\). The last error is sharpened to \(C_M[a^3+R^3(B\log(2+R))^{3/2}]\); when \(R\asymp B^{-1/4}\log(2/B)^{1/4}\) is admissible the additional error is \(O(C_M B^{3/4}\log(2/B)^{9/4})\). This is explicitly conditional on those actual single-face tails, not inferred from a first moment or substituted pure gauge law.

Replay checks native path telescoping across signed noncommuting \(SU(2)\) quaternion fixtures, including inverse-step cancellation, precise side-strip sizes and staying in the lifted patch. The result proves neither a microscopic \(N^{-3}\)-scale estimate under logarithmic-coupling gauge disorder nor an integrated graded OS, Ward or score gate.
