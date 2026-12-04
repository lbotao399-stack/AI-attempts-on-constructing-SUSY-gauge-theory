# A certified native heavy AP multi-cluster defect chart at N=36

Keep the original \(36^3\times36\) periodic-space/AP-time Wilson–Majorana operator at \(m=-1/2\), in a flat exterior, with original orientation. This extends [the full adjacent two-link sea](WARD_NATIVE_PAIRED_TWO_LINK_SEA.md) and [the sparse exact chart](WARD_NATIVE_SPARSE_DEFECT_CHART.md). Choose the same spatial direction-1 bond at common \(x_1\) and at two consecutive (nonwrap) physical times, with all nine transverse coordinates \((x_2,x_3)\in\{0,12,24\}^2\). Every one of these 18 spatial links is varied independently over the full \(SU(2)\). This is not a sampled exterior or a replacement of the Ward source by a pin.

## Native partial Fourier resolvent at an actual separation

For one non-temporal transverse axis, integrate its momentum \(p\) last in the flat AP inverse. At fixed other momenta write \(w=\sum_{\nu\ne\mathrm{axis}}(1-\cos p_\nu)\), \(c=1/2+w\), \(S=\sum_{\nu\ne\mathrm{axis}}\sin^2p_\nu\). The denominator of the exact free inverse is \(A-2c\cos p\), \(A=c^2+1+S\), because the scalar Wilson numerator is \(c-\cos p\). On \(w\le3/2\),
\[
 A-\tfrac52 c=(c-\tfrac12)(c-2)+S\ge w(w-\tfrac32)+2w-w^2=w/2 .
\]
Here \(S=2w-\sum_\nu(1-\cos p_\nu)^2\ge2w-w^2\). When \(w\ge3/2\), the first product is nonnegative. Thus \(\Delta=\sqrt{A^2-4c^2}\ge3c/2\ge3/4\), and \(r=(A-\Delta)/(2c)\le1/2\) since \(r+r^{-1}=A/c\). No restriction was imposed on the other momenta, in particular the AP time momenta.

The exact discrete Fourier coefficient in a periodic spatial length \(N\) is \(F_l=(r^l+r^{N-l})/[\Delta(1-r^N)]\), \(0\le l<N\), by periodizing the infinite geometric resolvent. The spin numerator is the part \(c-i\sum_{\nu\ne\mathrm{axis}}\gamma_\nu\sin p_\nu\) times \(F_l\), plus the two neighboring Fourier coefficients from \(-\cos p-i\gamma_{\mathrm{axis}}\sin p\). The latter have orthogonal spin projectors so their combined norm is \(\max(F_{l-1},F_{l+1})\), taking spatial indices modulo \(N\). For \(d=\min(l,N-l)\ge1\), use \(c/\Delta\le2/3,\ (\sum|\sin|)/\Delta\le4\), and distance at \(l\pm1\) at least \(d-1\). The total bound is
\[
 \frac{44}{3(1-2^{-N})}2^{-d}<16\,2^{-d}\quad(N\ge5).
\]
Averaging the remaining momenta with their actual AP phases and original normalized Fourier sum cannot increase the bound. It is therefore an exact bound on the full spin-color site block of \(G_0=D_{\rm flat}^{-1}\) for any separation in another coordinate, including signs across the AP seam. This is not a replacement by a free effective spin projector: the exact inverse is retained in the chart.

## Uniform full-link stability and signed clustered orientation

Use the complete fixed 24-dimensional input/output projector chart of the adjacent-pair donor for each cluster, with orthonormal injections \(I_i,O_i\) and defect coefficient \(V_i\). Let \(V=\bigoplus_i V_i\). The original adjoint hop change has \(\|V_i\|\le2\) even for arbitrary fundamental pair values. Let \(T_{ij}=I_i^\dagger G_0 O_j\). Each diagonal block has the donor's independently evaluated bound \(0.078\) (same physical period and mass); its time/space translated copy has the same norm. For \(i\ne j\) at least one transverse axis has minimal distance 12. There are four endpoint sites per cluster; their blocks have norm \(\le16\,2^{-12}\), hence the block row/column estimate gives \(\|T_{ij}\|\le4\cdot16\,2^{-12}=1/64\). Consequently
\[
 \|T\|<0.078+8/64=0.203,\qquad
 s_{\min}(I+TV)>0.594
\]
for all 18 link values. The exact selected determinant has size at most 216, with no retained box constants. Its full Pfaffian orientation agrees with the flat reference throughout the connected \(SU(2)^{18}\) fiber, by the determinant lemma and native real Pfaffian orientation. A continuously integrated varying-link source may use the fixed polynomial skew-border chart (up to 432 auxiliary rows before source pins) without taking a square root of an individual signed mark. Both claims are for the original *oriented* sea, not its absolute replacement.

There is also a much tighter aggregate normalization comparison. Write \(K=I+TV\), \(K_{\rm diag}=\bigoplus_i(I+T_{ii}V_i)\), \(E=K_{\rm diag}^{-1}(K-K_{\rm diag})\). Then with \(q_0=(250/211)/32\), \(\|E\|\le8q_0<1\) and \(\|E\|_{\rm HS}^2\le9\cdot8\cdot24 q_0^2\). The first trace vanishes because \(E\) has zero diagonal blocks. In the absolutely convergent logarithm expansion, \(|\operatorname{Tr} E^n|\le\|E\|_{\rm HS}^2\|E\|^{n-2}\) for \(n\ge2\). Both all-cluster and isolated native ratios are positive by the two invertibility tests, so
\[
 \left|\log\frac{p(U)/p_{\rm flat}}{\prod_i [p(U_i\text{ only})/p_{\rm flat}]}\right|
 \le \frac{9\cdot8\cdot24\,q_0^2}{4(1-8q_0)} < 0.842 .
\]
The statement is pointwise in all physical links with exact AP orientation. It neither factors the Pfaffian nor estimates probability of the frozen exterior.

## Actual source channels without a new determinant division

With \(I=\bigoplus I_i\) and \(O=\bigoplus O_i\), the exact native resolvent is \(G=G_0-G_0 O V K^{-1}I^\dagger G_0\). This follows by the rectangular determinant/inverse identity for \(D=D_0+OVI^\dagger\). For source pins in the original skew convention use \(M^{-1}=GC^{-1}\), carry the original ordering and original pin coefficients, and multiply by the exact oriented vacuum to reconstruct each raw marked polynomial; alternatively use the skew-bordered chart directly. Replacing only \(K^{-1}\) by \(K_{\rm diag}^{-1}\) gives an error bound on any pin bilinear \(F\,G\,H\):
\[
 \frac{2(250/211)\,\eta}{1-\eta}\,\|F G_0 O\|\,\|I^\dagger G_0 H\|,\qquad \eta=8q_0.
\]
These pin norms can use the same spatial resolvent bound off the active clusters, or be computed exactly by the original selected solves. Retaining Neumann terms through order \(m\) replaces \(\eta\) in the numerator by \(\eta^{m+1}\). Same-clock comparison may therefore refine an actual selected cofactor to arbitrary absolute precision on this whole 18-link family while keeping the full original sea and AP seam; no claim about the true propagated relative scale or exterior-gauge averaged sign is made.

## An open original-Wilson exterior tube, not only a point fixture

Allow every unmarked link to have adjoint operator chord at most \(1/160\) from identity in the specified gauge/frame. For the anchor restore the active links to identity and keep those actual healthy links. Then \(\|D_{\rm anc}-D_0\|\le8/160=1/20\), and \(\|G_{\rm anc}-G_0\|\le (1/20)/[(1/2)(1/2-1/20)]=2/9\) by the exact inverse identity. Projecting to the *whole* selected field-independent chart, not paying this error per cluster, proves \(s_{\min}(I+T_{\rm anc}V)>1-2(.203+2/9)>0.149\). The oriented Pfaffian stays positive by the native anchor continuation and connected variation of the arbitrary active links (or by deforming the healthy links back to the flat exterior). This explicitly gives an open exterior of the actual Wilson law for the full 18-link chart; the tighter factored bound \(0.842\) above was proved for the flat exterior only. As one concrete lower bound on the positive proposal's mass, restrict each healthy fundamental quaternion to chord \(r=1/400\), which implies adjoint chord at most \(2r<1/160\). Haar gives at least \(r^3/48\) per prescribed link. A plaquette missing all 18 active links has deficit at most \(8r^2\) by quaternion product triangle inequality; at most \(108\) others cost deficit at most two. In the original positive Wilson gauge law (normalizer at most one in deficit convention), this tube has mass at least
\[
 (r^3/48)^{4N^4-18}\exp[-\beta(216+48r^2N^4)].
\]
The lower bound is exponentially small. It does not estimate the fraction of a marked signed signal on this event or control its complement.

[Exact rational geometric resolvent, margin, and separated-cluster replay](check_ward_native_nine_pair_chart.mjs).
