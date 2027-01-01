# Actual full Gram and all original own-window inverse decay, common metric shell

Pinned public exact native source in n1/research/u03_actual_native_window_delta432_20261230:
- OriginalActualSelectedResolventSplit851.lean blob a0b66d16eeec5affbc01feef951ea584ac9c8a2e, actualResolventCutoffEntry.
- OriginalActualPrincipalWeightedDefect851.lean blob 6e12df3c6e5213f6f29aca4c7de1151fa22ab030, actualWeightedDefectRow, actualAllWindowWeightedDefectRows.
- OriginalActualPrincipalGramSpectral851.lean, actualPrincipalBounds; OriginalActualPhysicalWindowResidual851.lean blob 73b298f7c6d76f2ef6362abe887da94feffa4a95.
- n1/research/u03_actual_native_owner_delta432_20261230/OriginalActualNativeInverseShell851.lean, actualNativeMetricShell, literal torus position plus finite orientation injection.

Use genuine full padded actual selected A with mI≤A≤MI, 0<m<M. Assume actual full weighted s0 row cap B_A, s0>0, for true symmetric nonnegative physical metric d satisfying triangle and zero diagonal. Then original actualWeightedDefectRow gives proof-only resolvent T=(MI−A)/(M+u) weighted row cap B=1+B_A/M≥1 (u≥0); actualAllWindowWeightedDefectRows gives same bound on every actual own principal window, and actualPrincipalBounds gives same coercivity. This is the SAME signed matrix series for full inverse U=A⁻¹ and each actual patch inverse (A_P+uI)⁻¹, no absolute-path smallness assumption.

Use exact original native OriginalActualResolventExponential851.lean blob 9965134e034bffef8c78bbeb41db2a6053bd4f3f, actualResolventUniformExp (do not reconstruct a replacement split). Its exact constants for q=(M−m)/M∈(0,1), W=1+B_A/M, 
α=splitAlpha s0 W=s0/[4(1+log W)], 
a=splitRate s0 W q=min(s0/2,−α log q)>0 (actualSplitRatePositive),
K0=M⁻¹ splitConstant s0 W q=M⁻¹[W(1+4α/s0)+(1−q)⁻¹].
The original actualOptimizedSplit chooses n=ceil(αd) (not a different truncation), and actualResolventUniformExp gives |inverse_ij|≤K0 exp(−a d(i,j)) both full and on every true original principal patch via actualPrincipalBounds and actualWindowWeightedRow. The shift u≥0 only decreases (M+u)^−1; use u=0 for literal ratio. No finite volume, window radius, or number of channels enters K0 except the genuine uniform m,M,B_A.

The literal actual R̃_{j i} is that actual inverse entry in window of i, zero outside. Thus the SAME K0 exp(−a d(j,i)) holds pointwise on the full padded global array R̃. This is not assuming row symmetry of R̃, and each row may traverse many different windows. The physical metric shell of the ORIGINAL global slot set G yields the full row AND column cap at any s<a:
K(s)=K0 exp[(a−s)b/L] nativeShellConstant((a−s)/L)
if actual native physical anchor distance≤L d+b with genuine injective anchor×orientation and L>0 (for columns use symmetry of d). No sum over patches, no volume or window-count multiplier. In particular choose s=a/4 so 2s<a and K(s),K(2s) are finite common actual caps. For the earlier ratio defect proof use s=4ρ, choose ρ≤a/16 and 8ρ<a, also 8ρ≤s0 (true a≤s0/2). Then original A primitive cap at 8ρ follows from its actual s0 weighted cap. Original D, E and linear residual decay follows on the same literal A,O,j from earlier native sources; actual hmargin and true Gram weighted cap/coercivity remain genuine source requirements. Shrinking s does not alter selected coordinates, windows, graph, or normalized law.

This establishes the mathematical cutoff-to-shell reentry, no independent K,Rtilde weight premise. Literal primitive selected Gram weighted cap and spectral coercivity, true same O physical radius/margin and actual offset geometry are separate. Source-only mathematical scope; native tactic replay absent.
