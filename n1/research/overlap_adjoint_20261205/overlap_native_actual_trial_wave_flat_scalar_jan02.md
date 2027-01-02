# Same-wave extracted flat scalar versus zero-wave internal comparison

This is a concrete correction to the preliminary variable scalar adapter. The original source
n1/research/dot_actual_A0_common_lift_strip_and_physical_read_sources_20270101/U13/ActualOldHistorySymLiteralTrialFlatContourRead432.lean
explicitly distinguishes the two flat comparisons. In the actual internal Gram residual, the free comparison remains at wave zero (and the same contour argument). For the *extracted scalar relative logarithm*, the physical flat contour uses the same trial wave z as the actual interacting contour. Its prior graph labels remain, at zero numerical coefficient. The actual old physical held source `ActualOldHistorySymmetricHeldFromRHS432` sets its L and L0 at the same wave, and pairs their original shapes.

The updated variable scalar adapter now uses ordinaryMaskedVariableTrialFlatContour with this same physical z. It leaves ordinaryMaskedVariableFlatContour at zero wave for stationary calculation z=0, and keeps the internal actual paired free compression product and output graph subtraction at their original zero wave. The direct stationary numerical emitter is at z=0 and unchanged.

## Nonzero difference on the actual flat source

In the exact flat original occupied wave of `overlap_occupied_wave_dec24.md` §2, the multiplier is the scalar \(e^{z\dim G_+/2}\) times the exterior action of \(e^{-z A_0}\), where \(A_0=P_+-1/2\). Therefore
\[
 \left.\partial_z\log\lambda_z(1,1)\right|_{z=0}
 = \dim G_+/2-\operatorname{Tr}(H A_0 H)
 = \operatorname{Tr}(H P_-)
\]
on the same physical flat band of rank \(\dim G_+\), with the same paired determinant. The second identity uses \(H^2=H\) and the exact rank. This trace is nonnegative, and positive on physical sufficiently fine four-AP meshes: the actual smooth band is continuous and has \(H(0)=P_-\) by Bands(4), and the physical mesh has momenta arbitrarily close to zero as its side increases. Thus the derivative of this total flat scalar is strictly positive on the relevant large finite physical torus. It is not a field-independent zero by symmetry.

One can see the effect exactly in the periodic *reference* zero-momentum cell (not a physical periodic massless partition function). At p=0 the original centered J−1 box column has only its principal fine alias: all nonprincipal aliases vanish by the box geometric sum. P and H in the principal fine/coarse block are the negative-chirality projections. In the actual native augmented maps AF and AG the occupied fine principal minus maps to coarse minus through \(e^{z/2} S\), and the complementary coarse plus maps to fine plus through \(e^{z/2} S^\dagger\). The column's nonzero flat normalization is fixed. The remaining nonprincipal fine blocks are independent of z. There are six color-spin components in each of those two principal maps, giving a paired determinant ratio
\[
  \lambda_z(1,1)/\lambda_0(1,1) = (e^{z/2})^{12}=e^{6z}
\]
in that one cell. For example choosing the rational \(e^{z/2}=1001/1000\) yields a strictly nonunit exact ratio and the Gram half-log agrees with the paired determinant. This finite cell uses the real positive reference Gram, not the physical overlap inverse. The analytic derivative argument above separately shows the actual AP scalar difference.

## Exact pressure accounting

Write \(L_z(U)=\log\lambda_z(U)\) on the same admitted real positive reference and its allowed complex continuation. The direct scalar path ledger contains the relative difference \(L_z(U)-L_z(1)\) and the original stationary \(I_{out}-I_{in}\) and \(+u_f S_{cl}\) terms. The field-independent common normalization of Reset(7) is
\[
 u_s-u_{s+1}=-|E_s|\log Z_{\beta\alpha}
 +N_{nt}\log[(2\pi/\beta)^{3/2}j(0)]
 -\tfrac12\log\det A^\flat
 +L_z(1)+\sum_i c_i .
\]
The original Wave(5) proof explicitly extracts \(L_z(1)-L_0(1)\) from the trace expansion. Thus this common scalar and same-wave relative term restore the original physical logarithm \(L_z(U)\) exactly once. If an implementation instead elected to use \(L_z(U)-L_0(1)\), its common scalar would have to contain only \(L_0(1)\) rather than \(L_z(1)\), or subtract the exact additional difference once from the regular ledger with the corresponding original failed-indicator attachments. Mixing the zero-wave relative term and the same-wave common scalar double-counts this genuine difference. No source-specific charged normalization is changed. The correction selects the actual original same-wave convention, not a different fitted pressure.

The accompanying exact rational diagnostic checks the principal paired scalar and its Gram relation plus the two algebraically equivalent normalization splits. The direct variable source files are candidates pending strict native replay. Their same-wave physical scalar wrapper supersedes the earlier zero-wave physical comparator. No new grade is claimed.
