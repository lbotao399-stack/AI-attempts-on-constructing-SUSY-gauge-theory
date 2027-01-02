# Actual master positive price transport

The corrected source uses the physical chart family (B_\sigma(z)), the master-to-physical-zero read map (M), and the physical-zero-to-(z) read agreement (H_z). In this note (z=0) means the **actual zero coordinate in the selected Used chart**, not a flat physical field. All fields, the original assigned mask and the same fitted wave are held as in the current physical master.

## 1. Actual composed read

In `ActualExplicitMasterNumericReentryJan02.lean`, the definition `actualExplicitMasterComposedReadJan02` has shape `(M.shape i j).trans (H.shape i j)`. Thus every master retained label (p) has physical-zero label (p_0=M(p)), physical-(z) label (p_z=H_z(p_0)). No third map is chosen for the positive price. A read-free master coefficient is not used as a physical value. The finite resolved subtypes remain those of the original fixed master keep.

The literal finite price `actualExplicitFiniteColorWeightedPriceJan02` is a physical positive block price at the mapped path label multiplied by the original master weight. Hence if the current block price is the exact transport of the physical-zero block price along (H_z), the finite price is exactly unchanged. There is no factor-three price or duplicate lift. The companion source proves the pullback theorem directly.

## 2. Shape identity for actual incoming graph

The original tracked `ActualStationaryGraphHeldReadAgreement432`, functions `spinReality`, `spinSpatial`, `channelPush`, are important: channel push is NOT merely an unchanged coefficient. In the improper channel it carries the adjoint and the minus sign, and spin-reality and spatial rotation introduce two retained spin indices each. Their **structural maps** preserve those indices. In each proper/improper branch, the only nontrivial inner map acts on the actual degree-bank label. The explicit candidate `explicitDegreeRead` has shape refl. Therefore `explicitDegreeAverageRead`, which preserves both the translation and the signed axis channel by sigmaCongrRight, sends every complete label to itself. For prior none the path type is empty; for some first/second, split the sum and apply the preceding statement. The incoming centered old-chart reindex only changes the index arguments, not the path. Consequently `explicitIncomingBankRead(...).liftIso` is the actual `explicitIncomingLiftIso` (the latter is refl after eliminating the prior option).

This is equality of *maps on complete dependent labels*, not merely equality of their types. The same proof includes AP winding labels, since these are stored in the actual route and no read shape strips them. It neither proves a new actual numerical channel-push formula nor compares different selected histories.

## 3. Grouped particle/hole and compression residual

The current corrected code `ActualCorrectedSymWickReadLiftIsoJan02` already proves
`actualCorrectedSymParticleReadLiftIsoJan02`,
`actualCorrectedSymHoleReadLiftIsoJan02`, and
`actualCorrectedSymResidualReadLiftIsoJan02`. These identify the raw physical read maps with the BetweenIso built from the actual incoming (G) lift map. After §2, their right sides are precisely the master's wParticleChartIso/wHoleChartIso/wEChartIso.

For the sharp ends, `actualCorrectedSymLiteralSharpWickAgreementJan02` is an add of free agreement and grouped end agreement. The original tracked `actualOldGroupedEndReadAgreement432` explicitly sets shape := hraw.shape. The original literal free particle/hole read maps have shape refl. Thus the **sharp** physical map is
\[
H_{z,Ep}=\mathrm{refl}_{freeEp}\oplus u_{particle}(z),\qquad
H_{z,Eh}=\mathrm{refl}_{freeEh}\oplus u_{hole}(z).
\]
The raw/flat evaluator and its complete signed coefficient square are separate proofs; the grouped label remains the actual raw label, not a Cartesian product with a second flat label. The compression residual is also a grouped primitive with the raw product's path type, so its actual map is wEChartIso.

At the same physical chart and same field at (z=0), all primitive maps above are identity on the complete paths. More explicitly: check graph prior as in §2, P/H labels and raw smooth/corrector maps are identity; every add, product, row, adjoint, scale and series map acts on the original constructor, and the recursion over each actual numbered power preserves its exponent and every dependent intermediate vertex. This proves identity for the zero-to-zero map by induction on the **actual numbered finite expression**; do not use unqualified definitional refl on a variable power.

## 4. Positive prices

For a fixed base path (p_0), the actual static block price's definition
`actualStaticBlockMajorantJan02` evaluates the one-label supremum at the inverse image under (u_z); hence
\[
P_z(u_zp_0)=\sup_{z'}\|c_{z'}(u_{z'}p_0)\|=P_0(p_0)
\]
by the identity of (u_0). This also shows why a map merely of the same cardinality would not work. At the sharp end split the exact sum label and apply this equality to the selected free or grouped path. The raw particle/hole chart lift is used only on the grouped branch, not on the free branch. For residual (E) apply directly. P0/P1/H/Gin entrywise positive envelope weights are unchanged on their corresponding labels: the complete unchanged historical coefficient/route label, not the physical transport value, enters that envelope; same signed/spin/channel choices and weight are retained. The other S/A/free labels have literal identity shape. Compose the agreements by the original priceAgree_{add,mul,adj,pow,series,row,left,right,scale} algebra. This proves positive transport on all nine by the corresponding actual physical Wick expression.

The resulting exact finite price pullback of §1 is the input to the static cW written at physical zero. It does not claim any aggregate row/column bound from individual finite suprema. The actual analytic all-depth G/I/Υ and root cap remain separate. No new numerical physical law, no additional color summation or independent Gaussian, and no score credit.
