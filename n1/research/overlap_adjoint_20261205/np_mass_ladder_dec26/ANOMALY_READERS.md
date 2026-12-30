# Literal finite bare anomaly-current and opposite-chiral derivatives
Finite all-axis AP 4^4 overlap data, beta6, selected four final configurations IDs10,9,11,8 from joint_four_944831.npz (SHA256 2e3c2fcf6f6b8275705de8db460bc9465c330a6fb27f986a4822219c9e0d7dd0). No fitted renormalized currents, no stationary inference, no physical r, no continuum or score conclusion.

## Source and target conventions
Pinned local Git blobs:
- overlap_supercharge_algebra_dec25.md blob5d6e73239bb2937d3225e85794f27910c7446791, Eq3 (t Fierz), Eq14,17,33.
- overlap_physical_charges_dec25.md blob3748d6370edb846beba2f360eb611057151418b2, Eq1,3,4 and S definition.
- overlap_short_distance_dec25.md blobd15ad761d9ce7ffdf0b246d21c0c47e56441c27b, Eq4 free functional.
- overlap_supercharge_action_dec25.md blob407b0cef3ceed85256150d3a01715276e270ec4a, B1/B2 channel and explicit Q0 B1.

Use literal gamma matrices G and charge inverse C^-1=JS Γ from previous pilot; plus spinor indices 0,1 (denoted +,-), dotted 2,3. t_mu=γ_mu C^-1. ε_{+-}=+1 in plus block; dotted block minus. F_p are same raw four-leaf clover components divided by g=2/sqrt(beta), a=1, as previous reader. γ(F)=Σ_{μ<ν}F_{μν}γ_μγ_ν. Bare S_{μα}=(γ(F)γ_μ X)_α; J proxy S_{- dotβ -}=Σ_mu t_mu[-,dotβ]S_{μ,-}. The two plus scalar words are φ0=B1=X_0·X_1, barφ0=B2=X_2·X_3, dot is color. Bare Λ0+ is Q0_+ B1 =2[(γ(F)C^-1)_{00}·X_1−(γ(F)C^-1)_{01}·X_0], with c1=2 from Charges Eq1,3. Minus from the odd derivation, not an arbitrary phase. This is a chosen bare proxy, not normalized Λ. Current uses minus-chirality X (charge−1), Λ plus (+1); B2B1 total neutral mod4. Same-chiral local contacts vanish at nonsingular massless D with literal centered propagator. For exact fitted conserved fields and a q_+-invariant expectation, Eq33 formally yields q_+ J_{-dotβ-}=(2ra/3)ε_{+-} ∂_{-dotβ}barφ. Since q_+ is odd, 0=〈q_+(Jφ)〉=〈(qJ)φ〉−〈JΛ〉 gives conditional physical reader equality. This comparison does not establish q-invariant vacuum or fit either field, and no finite bare equality is assumed.

## Numerical readers and separated profiles
Compute H literal AP overlap, positive spectral projector P_+(H), D=(I−Γ)/2+Γ P_+(H), then centered propagator P_X=−D^-1 C^-1+C^-1. Dense sign eigenspectrum and simultaneous linear solve for all spin-color columns of two fixed origins y=(0,0,0,0),(1,1,1,1). Four displacements per origin:
(1,1,0,0), (1,0,1,1), (0,1,1,2), (2,1,0,1).
Every x, x±e_mu differs from y. All bilinears periodic; spin propagator AP in reference sites with no x/y wrap in selected primary pairs. Derivative stencils can cross boundary only on periodic scalar B2. Eight profile pairs kept separate (no translation-equilibrium claim). For each evaluate literal ordered Jproxy(x)Λ0+(y) with raw row matrices, and B21(x,y)=〈B2(x)B1(y)〉. Wick order (x2a,x3a,y0b,y1b) gives
  B21=Σ_ab [−P_{x2a,y0b}P_{x3a,y1b}+P_{x2a,y1b}P_{x3a,y0b}],
local same-chiral term zero by centered GW. ∂_mu B21 symmetric ± one-slot difference; spinor derivative Σ_mu t_mu[-,dotβ]∂_mu. No contact x=y, no division by near-zero spectrum; all selected min A>1e−6. Compare previous distinct bare K–S reader at same x/y: K row uses (C^-1 γ(F))_{00} X_0, eight S components at y. Not equal Λ or current-channel numerator.

Gauge covariance: for adjoint site rotations O=diag(1_spin⊗R(g_x)), H(U^g)=O H(U) O^T, Γ commutes O, spectral sign, D and P_X transform by same conjugation (C^-1 spin-only). All curvature coefficients transform R(g_x), row singlets contract color indices and are gauge invariant. Verify sparse H conjugation on random site Haar frames, independently rebuild curvature row stencils and transform P_X blocks by exact covariance (not a second eigensolve). Numeric floating defects recorded, not interval-certified.

Exact symbolic benchmark check_anomaly_free.py computes continuum Wick contractions with free P_X(z)=−κ γ·z C^-1/|z|⁴ and Maxwell covariance κ'/|z|². F-F Hessian numerator uses ∂x∂y=−∂x∂x. Both JΛ numerators identically zero for all noncoincident z as exact polynomials. B21=−3κ²/|z|⁶ and derivative +18κ² t_{-dotβ}·z/|z|⁸ in raw field order; no reflection phase. Exact Fierz sign checked. Independent check_anomaly_literal_free.py compares all AP 2^4 site-pair blocks to P_X(p)=+iγ·sin(p) C^-1/(ω+W), W=3−Σcos p, ω=sqrt(W²+Σsin²p), maximum discrepancy6.99e−15; same-chirality and skew checks pass. Continuum zero is a free theoretical benchmark, not a statement that finite raw lattice observable vanishes at nontrivial U.

    python -B check_anomaly_free.py
    python -B check_anomaly_literal_free.py
    python -B anomaly_readers.py --gauge-check >anomaly_readers_4final.jsonl

## Massless reweight
At each actual configuration exact-real determinant ratio Pf0/Pfm from the archived A spectrum; output log weights for all four masses. On final unordered set, exact conditional permutation probabilities π proportional exp(Σ_i log Pf_mi(Uπ(i))) induce normalized state weights p_i(a)Pf0(U_a)/Pf_mi(U_a) for each rung i. Apply to each bare JΛ numerator, derivative reader, scalar B21 and old K–S before comparison. This evaluates the exact conditional massless estimator arithmetic on a *single retained set*, not stationary expectations. We report vector norms and absolute cosine across profiles, no fake fit of physical r or uncertainty. Ratio of finite sums generally biased even with equilibrium; actual chain does not establish equilibrium. No source mixing/normalization or Eq33 Ward invariance inferred.

## Actual finite results
All four states, two origins and four displacements (32 ordered pairs total) executed. Dense solve relative residual≤4.11e−16, exact-centered same-chirality numerical defect≤2.23e−15. Each gauge covariance audit H defect≤2.67e−15, raw JΛ covariance discrepancy≤1.06e−19, derivative discrepancy≤8.68e−18, previous K–S discrepancy≤2.78e−20. Exact continuum symbolic checks PASS; AP momentum all-pair benchmark PASS. Observed per-profile vector norm ranges:
| config id | JΛ (2 comp) | derivative (2 comp) | old K–S (8 comp) |
|--|--|--|--|
|10|2.52e−8–1.80e−7|2.58e−4–.01958|1.57e−8–9.16e−8|
|9|7.17e−8–6.92e−7|3.17e−4–.02052|4.69e−8–2.93e−7|
|11|1.82e−7–4.10e−7|4.19e−4–.02030|1.06e−7–3.37e−7|
|8|1.33e−7–8.95e−7|2.30e−4–.02111|7.16e−8–4.71e−7|

    python -B anomaly_report.py >anomaly_reweighted_4final.jsonl

Exact-real conditional assignment massless weighted profile vector concatenation:
| rung | JΛ norm | derivative norm | old K–S norm | abs complex cosine JΛ vs derivative | raw norm ratio |
|--|--|--|--|--|--|
|.2|4.6101e−7|.02885654|2.1188e−7|.66181|1.59760e−5|
|.3|4.4841e−7|.02885516|2.0644e−7|.68047|1.55401e−5|
|.4|4.4284e−7|.02886504|2.0477e−7|.69324|1.53419e−5|
|.8|4.3684e−7|.02887445|2.0364e−7|.70084|1.51290e−5|

The old K–S vector is a different bare reader with eight components; its norm is given only as numerical scale comparison. JΛ and derivative are not collinear across the sampled bare profiles. A nonzero bare lattice component does not determine the scalar anomaly coefficient; the free separated benchmark vanishes in continuum, but finite lattice and bare field effects remain. No physical ratio fit, continuum extrapolation, precision estimate, or claims on quantum/perturbative/nonperturbative correction. The full individual complex profiles and weights retained in JSONL.
