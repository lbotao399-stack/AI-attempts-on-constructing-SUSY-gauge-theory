# B08 matched-prefix P sign from actual Wilson/Pf source-density refinement
Use the identical original N36 beta8 AP R24 prefix of proof.md: u∈[.39,.40], two independent full Haar SU2 links at t2,t4 and their exact physical reflected partners at t22,t20, unchanged original source/order, physical bare interval. Pin #53 9862aa2a5fe6493ebf35960501100dab6570dc5f ward_sample.py L67–132 and stage41 Eq.6–13. Partition for both orientations positive and identical under physical mapping. This receipt refines ONLY conditional first-moment enclosures and does not repurpose expected corrections for same-replica covariance.

The actual remote links have disjoint plaquette neighborhoods of six original identity plaquettes apiece. Under true Wilson density their relative action contributes ∏ e^{−48(1−q0_i)}. Let v_i=1−q0_i² and z=max(v1,v2); Haar marginal in q0 is constant ×sqrt(1−q0²) on [−1,1], independent before Pf. Q is the exact two-link chiral perturbation, ||Q||≤2sqrt(z), rank≤24, ||Q||_F²≤32(v1+v2). Original background is Cartan, so its Green blocks are color diagonal by neutral/transverse sectors. In the same neutral block the first-order link insertion satisfies ||Q_nn||≤2z since Ad(q)zz−1=−2(qx²+qy²). With g=.31>||G_BB|| and polarization on both external sides, the exact neutral resolvent correction obeys
 ||δG_nn||≤||G_XB|| ||G_B0|| [2z+4gz/(1−2g sqrt(z))].
No fake U(1) angular restriction; only the external color projection is inherited from actual native sources.

The exact original relative Pf λ=sqrt(det(I+G_BB Q)) is positive on this support (native AP gap, continuous heavy orientation) and can be bounded by the convergent matrix trace-log, ||GQ||≤.62. The four free nearest-neighbor directed propagation spin blocks have norm<.15; by trace of rank-2 chiral projectors and tr_color(Ad(q)−I)=−4v_i, the absolute free linear term in log λ is ≤8*.15(v1+v2). For full outward-calibrated G_BB, its difference from the free block has norm<1.2e−7 uniformly by the native Schur estimates gBI/gIB. The resulting trace-linear remainder follows from rank ≤24 and Q operator norm ≤2, hence is <5e−6. Higher trace-log orders bound ≤||GQ||_F²/[4(1−||GQ||)]≤[32*.31²/(4(1−.62))](v1+v2) after including Pf half. Summing gives |log λ|≤4(v1+v2)+5e−6. These are valid independently on both actual reflected/baseline orientations and all u,m.

density_cert.py evaluates a rigorous radial envelope of the normalized expectation: for numerator use product of original radial Wilson measures tilted upward by +4v (and factor exp(5e−6)), denom tilted downward by −4v (factor exp(−5e−6)). No claim radial factorization of actual Pf; inequalities are pointwise bounding it. Monotone cells (4000 over q0≥0, q0<0 one total conservative tail) and directed decimal arithmetic enclose sqrt/exp by one neighboring ulp of correctly rounded values. Max z in the independent upper envelope is explicitly counted by disjoint square and off-diagonal pairs. The normalized expectation of [2z+4g z/(1−2g√z)] <1.02. Thus expected neutral corrections <5.202e−10 forward and <1.471e−9 reflected, uniform u and m. Green factors and locality asserted by remote.py in both orientations. Using stored larger caps, inferred exact normalized moments require no sampling.

refined.py uses actual native neutral AP mass-derivative Fourier coefficients at m0 to transport each coefficient uniformly, instead of adding eta times crude max: radius ≤1e−9+eta(|slope|+1e−7)+eta²*18³ (free norm≤18 and exact second derivative 2G³). Finite central and derivative errors from paired-deriv proof (rational trig, inverse symbol gap, folded pairwise sums) are retained. Exact fractional cell rounding for clover and spin avoids adding signs from two independently rounded ratios; use 160 u cells. Enclose each first moment then combine with true reflected pair weight and integrate u with its actual unknown positive normalized marginal, and only then form P,D. Uniform outward intervals:
 tau2_even ∈[1.85959e−8,7.91380e−8],
 R1_even ∈[−1.15747e−5,−1.03936e−5].
 P∈[1.15490e−13,9.93782e−13], D∈[2.03343e−10,2.55071e−10].
Entire paired prefix therefore has strictly positive P even though unpaired original prefix has strictly negative P under its genuine signed law. This is an outside-source mixture sensitivity, not a mass sign-change, not full ambient Haar conclusion, and not a claimed acceptance gain. No same-replica mixed second moment is implied by expected correction cap.

Replay:
 export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
 /usr/bin/python3 density_cert.py
 env -u B08_M -u B08_REFLECTED B08_U=79/200 "$HOME/miniconda3/bin/python" remote.py
 env -u B08_M B08_REFLECTED=yes B08_U=79/200 "$HOME/miniconda3/bin/python" remote.py
 env -u B08_M -u B08_U -u B08_REFLECTED "$HOME/miniconda3/bin/python" refined.py >newf.out
 env -u B08_M -u B08_U B08_REFLECTED=yes "$HOME/miniconda3/bin/python" refined.py >newr.out
 /usr/bin/python3 ref_orbit.py
No GPU, sampled fields or Git write.
