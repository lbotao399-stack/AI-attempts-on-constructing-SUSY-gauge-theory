# Same-mass conditional Ward zero with a strictly positive native determinant

At the original \(N=36,\beta=4\log36\) four-link full Haar conditional, the active source clocks \(0,11\), coupled spectators \(5,6\), all AP orientations, free-sea convention, and seven undivided original signed rows are unchanged. All other links are frozen to identity for the exact numerical measurement. Use the original independently integrated signed forms \(P,\widehat\delta\). This packet certifies their **common-mass** relation, not independent endpoint margins.

The final bracket is
\[
 a=-2925871/10^9,\qquad b=-2925868/10^9,\qquad b-a=3\cdot10^{-9}.
\]
The **complete** independently folded raw rows at its endpoints certify
\[
 P(a)\in(-3.976116,-3.976115)10^{-52},\qquad
 P(b)\in(7.045321,7.045322)10^{-52}.
\]
Two additional exact masses \(m=-2/683,-1/342\) are used as interpolation nodes; they also separately straddle \(P=0\) (approximately \(-8.7723463\cdot10^{-49}\) and \(+6.9555819\cdot10^{-49}\)). They are not treated as sufficient evidence for a determinant sign between them.

Use all nine exact native mass records (four new records here and the prior five positive/light/bracket records). The verified physical AP spectral sums at 123,462 spatial/temporal fibers give a uniform complex absolute bound \(10^9\) for each raw original source row and \(10^{12}\) for the vacuum, on the disk specified in WARD_NATIVE_FOUR_LINK_DELTA_CONTOUR_CERTIFICATE. A residue interpolation remainder is bounded using the actual nine distances and the exact Bernstein nodal polynomial. The certified raw per-row remainder is below \(8\cdot10^{-28}\). Bernstein lower enclosures of \(I_0,-I_1,I_4,-I_5\) are, respectively, above \(3.87270,3.45264,1.32980,1.21091\) times \(10^{-22}\). Thus the original determinant obeys
\[
 \boxed{\widehat\delta(m)>1.85618\cdot10^{-43}\quad(a\le m\le b)}
\]
in the raw free-sea units. A separately written exact rational check uses a shifted Lagrange interval enclosure and the unoptimized product-distance remainder (about \(2.87612\cdot10^{-27}\)), independently returning a lower bound \(>1.85614\cdot10^{-43}\). This does not assume that the interpolant equals the true Ward row. As a negative control, the seven-node version on the wider \([-2/683,-1/342]\) does not certify a margin with this majorant.

The original absolute-mark normalizer \(a_{\rm abs}(m)\) is finite and positive, by the nonzero all-identity vacuum, continuity, and true Wilson full support. If the existing row weights \(10^{13}\) on each of the six source rows and one on vacuum are used, the same analytic envelope gives \(a_{\rm abs}\le 6\cdot10^{22}+10^{12}\); hence the actual normalized determinant is \(>5.1\cdot10^{-89}\) throughout the bracket (a deliberately coarse floor). The factor \(a_{\rm abs}^{-2}\) is used only for this normalized statement, never replaced by the vacuum value. Consequently the genuinely normalized conditional \(P\) has at least one root in this interval, and its original normalized determinant is nonzero **at the same mass**. No uniqueness claim is needed.

## What persists when allowing other links to move

On a fixed finite cutoff the native full rows, now including every newly active exterior source coefficient, are continuous jointly in the real mass and the exterior (use the undivided bordered polynomial, positive free AP reference, and the actual continuous positive conditional Wilson density). Compactness of \([a,b]\) and the strict four row margins and endpoint \(P\) signs give an open neighborhood of the identity exterior with this property for every conditioned exterior. More strongly, shrink it to ensure uniform proximity of the complete raw row vector to the computed one. Then the two strict endpoint \(P\) signs and four complete bracket-wide row signs persist when first averaging the **raw vector** over any mass-independent probability supported in the neighborhood. This includes the original restricted pure-Wilson exterior weighting of this open set, which has positive Haar and Wilson measure. Taking a product within the same random history instead would not follow. The construction gives no useful quantitative mass of that neighborhood or bound on its complement, and it does not prove the unrestricted Haar or tuned-critical-sequence gate.

The 48 new source cases used 58,944 actual AP cofactor solves and 1,008 physical off-grid output comparisons. Together with the five earlier pinned masses this certificate uses 108 verified case records (132,624 solves, 2,268 off-grid comparisons). Exact aggregate and spectral replay codes are included; no score is added.

## Inputs for exact replay

Pass the following nine physical JSONL paths to `check_ward_native_four_link_common_mass_certificate.mjs`. The four new datasets use the same existing case runner `check_ward_native_four_link_bare_mass_case.mjs`.
- WARD_NATIVE_FOUR_LINK_LIGHT_MINUS.jsonl, WARD_NATIVE_FOUR_LINK_LIGHT_PLUS.jsonl, WARD_NATIVE_FOUR_LINK_NEAR_LIGHT.jsonl
- WARD_NATIVE_FOUR_LINK_M340.jsonl, WARD_NATIVE_FOUR_LINK_M350.jsonl
- WARD_NATIVE_FOUR_LINK_M2D683.jsonl, WARD_NATIVE_FOUR_LINK_M342.jsonl
- WARD_NATIVE_FOUR_LINK_ULTRA_LEFT.jsonl, WARD_NATIVE_FOUR_LINK_ULTRA_RIGHT.jsonl
