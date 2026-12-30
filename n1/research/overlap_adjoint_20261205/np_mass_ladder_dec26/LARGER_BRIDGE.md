# Actual larger 4³×6 adjoint overlap determinant bridge
Research-only, volume384, N=4608, periodic SU2 gauge, all-axis AP adjoint fermions, beta6, same augmented convolution collar. No stationary expectation, physical coefficient, continuum or score claim.

Cloud resource precheck: approximately 4.2 GiB available (of 9.97 GiB), 9 CPUs; only one dense spectral solve at a time, 2 BLAS threads. Avoid unnecessary initial spectral decomposition by using exact analytic commuting toron spectrum; validate independently on smaller actual dense fixture.

For flat U_mu=exp(i h_mu σ3 / L_mu), adjoint color weights c=-2,0,2, AP momenta p_mu=(2k+1)π/L_mu, shifted q_mu=p_mu+c h_mu/L_mu. Wilson kernel spectral sign diagonalizes in momentum/color,
    W=3−Σ cos q, ω=sqrt(W²+Σ sin²q), A=D†D=(1+W/ω)/2 (four spin slots).
Thus exact initial eigenvalues and positive mass Pf determinant formula (previous note) are explicit. Independent site SU2 scrambling conjugates H and preserves its spectrum exactly; U,V gauge covariance and flat P=I. Actual floating implementation has only roundoff plaquette defect checked <1e−12; no interval certificate. Smaller independent actual dense 2³×6 scrambled flat fixture with h=[.9,1.1,1.3,1.2]: analytic vs dense 576 squared singular values maximum abs discrepancy4.28e−15, H gap1.03749, index0. This validation targets the actual literal convention, not a different operator.

Independent start seed944861 at m=.3, h=[.9,1.1,1.3,1.2] full commuting holonomy. Initial adjoint traces [.181865,−.059001,−.237926,−.158262], A_min .0513858. Fixed 1600 gauge-only proposals using previous joint U,V toron move p=.025, full angle .25; full deterministic spectral MH correction at chosen positive mass. The candidate dense H is eigendecomposed once. Positive H projector gives A_+=P_++ and A_-=I−P_-- (compute two chirality-block spectra for log Pf); retain projector to compute literal centered D inverse on two origins' 24 columns for separated bare JΛ and derivative and oldKS (same definitions/pins as ANOMALY_READERS.md). No second full eigensolve for reader. Independent atlas of 10 profiles: two origins (0,0,0,0),(1,1,1,1), displacements (1,1,0,0),(1,0,1,1),(0,1,1,2),(2,1,0,1),(1,1,1,3); each derivative ± shift separated and uses periodic bilinear. No near-kernel inversion if A_min<1e−6.

    python -B larger_bridge.py --seed 944861 --mass .3 --holonomy .9,1.1,1.3,1.2 >larger_944861.jsonl

Initial spectral conditional Gaussian relative variance (not gauge ESS): .2→0 .17475; .3→0 .66635; .3→.2 .12638; .4→.3 .14411; .8→.4 9.86105. Larger volume and near-low-mode state increase conditional noise; actual determinant spectral ratio is deterministic. No uniform bound over gauge support.

## First completed actual larger run
Seed944861 whole spectral MH accepted logratio+.3239573; 25/37 provisional collective accepted (25/28 aligned), actual adjoint holonomy [.181865,−.059001,−.237926,−.158262]→[.798705,−.056619,−.325189,−.103822], true first-coordinate motion .61684. Hgap1.00675, index0, A_min .105425, max plaquette chord .00245282<1/120. Runtime146.50s actual gauge+spectral decision, reader completed151.83s. Centered solve relative residual3.974e−16, same-chiral error1.969e−15. Ten separated bare profiles concatenated norms JΛ 2.39284e−7, derivative .02965091948, oldKS1.34379e−7; individual JΛ norms2.83e−8–1.43e−7. Train raw complex scalar on origin y0 5 profiles, heldout y1 5: train residual .79419, transfer 1.38238, best all ten .9997094. This is larger-volume raw mismatch, not physical Ward violation. Archive CRC/nonpickle/support, gauge holonomy and proposed log Pf ratio independently verified; accepted candidate same as retained. First archival script revision did not store proposed U/V a second time (identical to the accepted state); final script includes explicit proposal arrays for all runs.

Flat start independent AP Fourier propagator baseline uses color projectors of common Cartan with eigenvectors (1,±i,0)/sqrt2 and neutral third, shifted q=p+c h/L. Compared all actual dense 2^4 flat site pair blocks, max abs difference8.89e−16. At actual 4³×6 flat configurations curvature vanishes exactly in ideal arithmetic; JΛ=0. Analytic opposite-chiral scalar derivative profile norm .02887567 for first start, .02865708 for second. First actual gauge block derivative norm increased to .02965092 (norm only, no physical signal). Full analytic profiles in larger_flat_readers.jsonl.

    python -B flat_larger_reader.py >larger_flat_readers.jsonl

Second independent heldout seed944862 m=.2, h=[1.5,.5,.9,.3] and independent site gauge scramble, same fixed 1600 proposals. Initial adjoint [−.326662,.693535,.181865,.883557], squared min spectral value .1510418.

    python -B larger_bridge.py --seed 944862 --mass .2 --holonomy 1.5,.5,.9,.3 >larger_944862.jsonl

## Independent holdout result and actual replica exchange
Seed944862 m=.2: 24/32 provisional collective accepts (24/25 aligned), whole determinant MH correctly rejected: logratio −.63128462, logu −.22045003. Runtime129.26s. Actual retained final state is exactly repeated initial U,V,A. Proposed interacting but rejected state raw U,V,A are archived separately; candidate holonomy [−.229134,.275165,−.042282,.028981] vs initial [−.326662,.693535,.181865,.883557], candidate squared min spectrum .0640991. This is NOT retained gauge motion. Candidate Hgap1.004751, index0. Retained plaquette chord1.15e−15 flat. Same proposed pair counterfactual spectral log ratios at .3, .4, .8 are −.35415,−.16173,+.04559 respectively; these are not additional chain transitions. Actual retained flat JΛ zero and analytic derivative norm .02865708; no expensive interacting reader calculated on rejected configuration.

Both archives independently checked CRC/no pickle, full numeric support, actual holonomy marks, proposed spectral log ratios and repeated accepted/rejected arrays. A separate actual swap on the two retained states (.3 then .2 slots) seed944863 has logratio−.08848860, logu−1.85809910, accepted, so nonflat first retained state now occupies .2 slot. Swap conditional probability .4778923, one observed acceptance, no stationary estimate. Exchange archive retains both configs and exact before/after event IDs.

    python -B larger_compare.py >larger_compare.jsonl

Conditional two-state assignment massless arithmetic using actual interacting reader plus exact flat scalar baseline (flat JΛ identically0, flat oldKS identically0): at .3 conditional denominator4.37244e−6, interacting/flat normalized reweight [.467989,.532011], JΛ norm1.11982e−7, derivative .02903047, absolute raw alignment cosine .0267892. At .2 denominator .0036618834, weights [.446034,.553966], JΛ norm1.06729e−7, derivative .02900928, cosine .0269017. These one-set statistics are not estimates of normalized physical r. No claim of independent stationary holdout; only one whole larger gauge transition retained, and one exact swap.

Second initial independent raw start archived despite outer rejection; exact candidate spectral correction and no fake updating preserved. Larger dense cost 129–146s per block, feasible at this geometry, but not a claim dense 6^4 practical.

Independent root archive readback: all three larger 4608-coordinate NPZ files validate CRC and load with allow_pickle=False, every array numeric. Rejected seed944862 explicitly retains repeated original U/V/A and distinct proposal U/V/A; exchange array event IDs preserve reordering. No stationary inference.
