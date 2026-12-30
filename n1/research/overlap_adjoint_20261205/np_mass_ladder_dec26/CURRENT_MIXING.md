# Exact H4 current-mixing rank and finite held-out raw anomaly diagnostics
Research-only on archived all-axis AP 4^4 adjoint overlap, beta6, same literal centered propagator/clover basis as ANOMALY_READERS.md. No fitted fields, current matching, stationarity, physical r, score or continuum claim.

## 1. Allowed basis and exact representation obstruction
Pinned Original current Eq7, overlap_supercurrent_separated_dec25.md blob c7243f773b7215c5e43a3654569860108ad099b8: S_mu=γ(F)γ_mu X, T_mu=Σν F_muν γ_ν X. The physical-current-line note §1, overlap_physical_current_line_dec26.md blob 033ce6d20691f5d7dcf0cb69eda3142b63755f15, specifies the covariant two-dimensional space S,T with the same mixing matrix on every direction and spin index. This is the allowed H4 space, not arbitrary profile-dependent linear combinations. Short distance Thm4, blob d15ad761d9ce7ffdf0b246d21c0c47e56441c27b, says fitted conserved current becomes S in free limit, T coefficient tends to zero. Here only bare proxies are examined.

With Γ=γ(F)=Σ_{a<b}F_ab γ_aγ_b, [Γ,γ_mu]=−2ΣνF_muνγν. Hence T_mu=−S_mu/2+γ_muΓX/2. Project vector component with t^mu_{βdotβ}= (γ_mu C^-1)_{βdotβ}, as in Algebra Eq3. Clifford Fierz contraction makes the second term antisymmetric in undotted α,β. In exact component algebra:
    S_{βdotβ α}=S_{αdotβ β},
    T_{(β|dotβ|α)}=−S_{βdotβ α}/2,
    T_{[β|dotβ|α]}=ε_{αβ} barΛ^raw_dotβ/2.
Here barΛ^raw=2[(γ(F)C^-1)_{dotβ,2} X_3−(γ(F)C^-1)_{dotβ,3}X_2] in raw 0-based labels, fixed c1=2 and odd derivation sign. Also Σ γ_mu S_mu=0, Σ γ_mu T_mu=2γ(F)X. These are exact identities in the four-dimensional spin basis, checked symbolically for every plane/spin coefficient, no continuum or free eom needed.

In particular selected repeated spin J_{-dotβ-} has T=−S/2 **pointwise as raw rows**, for any curvature, gauge field or propagator. Thus rank of design [SΛ,TΛ] is exactly one wherever SΛ nonzero. A nonzero allowed current uS S+uT T gives (uS−uT/2)S on this channel, so mixing cannot change profile direction, only overall scale. The null choice uS−uT/2=0 loses the chosen current component and is not a nonzero-proportionality diagnostic; do not count zero signal as a successful fit. The antisymmetric trace component, distinct from this reader, can sense T; transporting true normalized r requires fitted J/Λ/φ, which has not been done. No extra arbitrary covariant-component or per-profile fitting allowed.

Exact free sign benchmark from Charges Eq3/4 and Algebra Eq14: using common κ=κ' and c1=2 conventions of the prior free benchmark, symbolic Wick polynomials give barΛ^raw_dot(x) Λ^raw_+(y)=+16 ∂_{+dot}(B2(x)B1(y)). With B2B1=−3κ²/|z|^6, positive coefficient16 matches c0=a^free, sign from odd derivation and literal ordered center. SΛ repeated channel vanishes identically in continuum free theory; so TΛ repeated channel also vanishes identically. Antisymmetric T is ε barΛ/2, not independently normalized. Exact symbolic test check_current_mixing.py.

## 2. Constrained train/test diagnostic
Training state set is previous final unordered four configs IDs10,9,11,8; exact conditional massless assignment weights for each rung as described previously. Profiles at y=(0,0,0,0), four displacements, train; y=(1,1,1,1) same four displacements is within-set heldout. Fit one most-permissive complex scalar c=(D†S)/(D†D) to SΛ≈c D (D here means opposite-chiral scalar spinor derivative vector, not Dirac operator); report normalized residual ||S−cD||/||S||. This is not a fit to physical r. Real c fit shown for comparison, no arbitrary phase correction. Rank-[S,T] matrix singular values and optimal projection residual across profiles also reported. For any nonzero scale a, residual of aS after optimal scalar comparison to D divided by ||aS|| is invariant; allowing both S,T coefficients cannot improve it.

Heldout state set = archive initial configuration IDs0,1,2,3, distinct from training IDs but related histories (not statistically independent). Evaluate both S and T rows directly on actual U, literal centered P, with same 8 profiles, plus extra displacements (1,0,0,2),(0,2,1,1),(2,0,1,0),(1,2,1,1) for each origin, 16 total/state. All derivative neighbors separated. Conditional massless weights recomputed for this distinct unordered state set; no cross-set partition normalization or equilibrium claim. Transfer fitted c from final train to initial old offsets and new offsets without refitting. Compare best scalar fits on heldout set only as diagnostic.

    python -B check_current_mixing.py
    python -B mixing_readers.py >mixing_heldout_4initial.jsonl
    python -B mixing_report.py >mixing_rank_validation.jsonl

## 3. Executed held-out validation
All four distinct archive initial states and 16 separated ordered profiles each (64 total) executed. Direct T rows evaluated separately from S; TΛ+SΛ/2 exactly zero in recorded floating operations at every profile. Centered solve residual≤4.88e−16, same-chiral defect≤2.00e−15. Exact symbolic identities and free normalization check PASS. For conditional massless reweighted vectors at all four rungs, train/final/initial design [SΛ,TΛ] rank one, second-to-first singular ratio≤1.94e−16. Table entries are relative residuals, all computed with globally fitted single complex scalar (most permissive phase), not statistical deviations:
| rung | train final y0 | heldout final y1 | best refit final all | transferred initial old offsets | transferred initial new offsets | transferred initial all | best refit initial all | best refit initial new |
|--|--|--|--|--|--|--|--|--|
|.2|.69189|1.06259|.74967|1.07872|1.00360|1.05046|.95136|.98299|
|.3|.70131|.92540|.73278|1.05925|1.00682|1.03981|.94726|.98330|
|.4|.70777|.83220|.72071|1.03987|1.00936|1.02864|.94420|.98335|
|.8|.71134|.77375|.71332|1.02316|1.01128|1.01880|.94182|.98294|

Relative residual >1 means transferred scalar prediction performs worse than the identically zero prediction on that dataset (not a statistical test). Since permitted S/T symmetric mixing spans the same one-dimensional direction, even unconstrained complex two-coefficient mixing cannot reduce these best direction residuals. A fit that simply drives the current coefficient to zero is not an explanation. The observed bare profile mismatch therefore cannot be fixed by *this current mixing alone*. It does not refute Eq33: exact physical chiral scalars may be nontrivial combinations of raw B1/B2, physical odd partners require appropriate operator mixing and normalization, finite lattice irrelevant terms and derivative differences may matter, and transient gauge samples fail to establish stationary expectation or Ward invariance. No conclusion that true r exists numerically or differs from one loop.

Full complex profiles direct S/T and derivative in mixing_heldout_4initial.jsonl; reweight/rank/train/test metrics in mixing_rank_validation.jsonl. Source proof exact symbolic check_current_mixing.py.

Independent root replay: check_anomaly_free.py PASS exact symbolic free currents; check_anomaly_literal_free.py PASS 256 AP Fourier site pairs max centered error6.99e−15; check_current_mixing.py PASS exact rank-one S/T symmetric channel, antisymmetric barΛ relation and free barΛΛ=16∂B21. No independent equilibrium.
