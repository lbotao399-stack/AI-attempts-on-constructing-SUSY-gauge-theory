# Actual numbered RawShort and MeanShort radial zero and first derivative

Scope: current explicit master `actualExplicitMasterRawShortClassRadialEnergyJan02` and `actualExplicitMasterMeanShortClassRadialEnergyJan02`, on its original nonzero protected short branch. This is a physical source derivation of the two Taylor-zero inputs, not a uniform degree-three through degree-five bound or a native elaboration receipt.

## Exact field path

Use the same A_sigma, P, Fargs, Cargs, localRows, ell, w, v and signed channel h as the master. The literal source is ActualCorrectedFreshShortRadialGermJan02. On every e in Cargs the zero radial field is g(e.start)^(-1) g(e.end); each stored reverse link is its inverse. A complete plaquette or connector in the read hull therefore telescopes, including the actual gauge rotations, and the fine centered replica of this restricted pure gauge is again pure gauge on the copied closure. For every e in P.raw the radial fine field is the same replica multiplied by exp(s ell_e) if e is an argument and by 1 otherwise. All of these finitely many links differ from their s=0 values by O(|s|) in the fixed finite-dimensional compact representation. The exact Qmove and Qcopy source is B7ActualOldAnalyticMinQ432 (normalized average of the rooted minimizing connectors, not an unrelated tagged predictor). At the pure gauge zero, every rooted connector has the same coarse transported value: the two endpoint minimizing frames and the length-L fine transport telescope with the coarse crossing. The average is that unit group value because the actual sampling weights sum to one. Its germ is consequently nonzero, and normalization is smooth. This gives
[
  V_s Q_{m move}(s)^{-1}=1+O(|s|),qquad
  V_s Q_{m copy}(s)^{-1}=1+O(|s|).
]
This statement uses the original complete endpoint minimizing sample read closure for each actual contributing bond, including the fixed reference frame convention. If a Qmove endpoint minimizing read lies outside the actual P.raw/replica closure, the assertion does not follow.

Likewise each physical fine/coarse face contributing to the current row has chord O(|s|) and all three curvature components O(|s|). This uses the actual positive/negative signed path transport and complete read closure; it is not necessary to assume the entire configuration is pure gauge. Outside Cargs and P.raw the radial definitions retain original fields.

## The literal six-row contraction, not a new potential

The source `OriginalActualPhysicalRowsBuild851.physicalRows` sets r,n,rc to these chords, and sets fine and coarse primary entries to sqrt(cd), sqrt(cdc) times the corresponding physical curvature. Secondary entries are the actual ell and ellc times those curvatures. Noise is sqrt(kappa) times curvature of VQ^-1. In the protected fixed-cut chart, all ell, ellc, M, N and defectMatrix entries relevant to this ticket remain bounded; their exact fixed selected source denominators are bounded away from zero locally. Thus each contributing fine/noise/coarse entry is O(|s|); each actual pull M*coarse, complementary N*coarse, M^T*eAll, defectMatrix*coarse in the row is also O(|s|). Here the requisite complete support is that of the corresponding matrix row or column, including all possible path terms before cancellation. A proof using only the direct face or the numerical nonzero entries at s=1 is insufficient.

The six formulas in `B7ActualOldAnalyticShortSixRow432.actualOldAnalyticRawValue432` are exactly:
* fine: cd*r^2/2 + sum secondary fine^2/2 - sum pull*fine + sum pull^2/2;
* noise: kappa*n^2/2 - sum pull*noise + sum pull^2/2;
* coarse: coarse squared norm/2 - cdc*rc^2/2 - sum secondary coarse^2/2;
* mismatch: sum coarse*(M^T eAll - coarse);
* complement: (N*coarse)^2/2;
* defect: sum coarse*(defectMatrix*coarse)/2.

Each is O(s^2) and exactly zero at s=0. No complement linear cancellation or second-order mismatch cancellation is required just for these two Taylor zeros. In particular this argument does NOT erase the actual degree-two cut mismatch. The chord itself need not be differentiable at zero: squared chord and its O(|s|) bound suffice.

## Selected affine subtraction and positive mean

For RawShort, the master literal current is Rr.L*(s ell) + Rr.f. For every true selected local row, Rr.f is sqrt(1/384) times the original copied physical fine/noise minus its copied pull; these are O(|s|) by the preceding argument on Ubar(V_s), Qcopy(V_s). All selected row L entries on this finite germ are locally bounded. Thus the actual selected current is O(|s|), and the exact matching negative current square in `B7ActualOldAnalyticPairedRawEnergy432` is O(s^2), including every selected color/fine branch and zero inactive branch. The original w h is constant in s, not a new factor. The ticket's complete grouped RawShort energy vanishes to order two.

For MeanShort the master does not use s times the endpoint mean. It recomputes the actual selected own-window mean from Rr. The exact `actualHeldCoordinate A.w Rr 0 0` reads w.mean Rr at the true coordinate and zero off that location image. Its actual affine driving vector is linear in the selected f values, with coefficients bounded near s=0. The stationary selected Gram/precision on this fixed window is invertible at zero, by the genuine protected nohole reference and original positive Gram lower bound, hence its local inverse is bounded. The complete touching-row roster is essential: no unscaled original f row outside localRows may contribute to this mean. Consequently the own-window mean, then Rr.L*mean+Rr.f, are O(|s|). Its positive square/2 is O(s^2) and zero at zero. This is for the original numbered MeanShort, including its inactive zero branch.

## Actual Taylor receipt

For either kind f above, f(0)=0 and for all sufficiently small nonzero real s, |(f(s)-f(0))/s| <= C |s|. The limit is zero; in particular the real derivative of the complex-valued physical row is zero. With `actualOldShortTaylor432` this gives h0 and h1 (orders 0 and 1, both factorials equal to one). Both are exactly the inputs of `actualCorrectedRadialClassicalMayerOneJan02`. The original grades retain T3, T4 and T2+R4 respectively, and share one outer endpoint profile and one Mayer. The proof does not differentiate the piecewise cut selector or the endpoint profile.

Missing actual native binding: the above uses (i) complete chosen minimizer/plaquette/matrix source closure in the genuine no-frozen short hull at radial zero, (ii) the exact common gauge convention for those minimizing samples, (iii) the actual fixed-cut finite row bounded denominators and the same positive stationary window at zero, and (iv) complete selected touching-row read on that mean. These are geometric and analytic source receipts, not a new assumption of physical mass gap. They must be supplied by the actual master and not inferred from the syntactic definition of its radial functions. The argument produces the two vanishing inputs once those particular same-label receipts are present. It does not close the uniform Taylor coefficient price or the weighted all-role root fit.
