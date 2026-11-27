# Original symmetric Ward source receipt, and a native non-PSD control
Binding: N36 thermal AP original full-χ, t=12, θ=0, fixed bare β_W=4, true temporal-origin/R stationary native shapes and positive Haar selected A_stat from prior ORIGINS/PORTS proofs. These are same-chart diagnostic mass bounds, not physical terminal β0 or a global signed population sign.

## Exactly what remains after source-order cancellation
For each projection P_i=C or Cγ0, carry the **signed raw** first-moment matrix before any partition normalization, with both rows/columns ordered (χ, dT=∂0^c T0, dS=∂0^c S0):
 
```
K_i(t) = [[ c_i,       tau_i,     s_i   ],
          [ tau_i,     TT_i,      TS_i  ],
          [ s_i,       TS_i,      SS_i  ]].
```
On a truly full-spacetime-translation and proper-R invariant domain, stationarity and Grassmann exchange yield M_AB(−t)=−M_BA(t)^T with thermal cover coordinates; C antisymmetric and Cγ0 symmetric give projection signs (+,−). Proper R supplies these same projection signs for a fixed ordering, including both divergences as spinors. Hence both K_i(t) equal their transposes separately; neither is required to be a Hermitian positive spectral Gram. The antisymmetric source-order difference is exactly zero for raw moments even through Pf zeros and with signed exterior weights. This is not an independent duplicated estimator. It does not turn the χ–current symmetric mixed terms to zero. It is not asserted for an unmatched spatial source or nonclosed chosen exterior.

Only two χ columns, six raw values {c1,c2,tau1,tau2,s1,s2} plus same-domain signed Z, enter (P_{raw}=s2*tau1−s1*tau2), (D_{raw}=c1*tau2−c2*tau1). Divide each by Z² only if the actual signed Z interval excludes zero. TT,TS,SS appear in each projection as 3 additional independent diagnostics; they enter neither Ward determinant and need not be collected to evaluate this source criterion. Symmetry only licenses combining known enclosures for the same exact signed raw entry; intersect them with provenance, reject if disjoint. Do not manufacture claims of proof from the supplied flag or combine separately normalised source data. `receipt.py` is conditional arithmetic, not a validator of the asserted external source deck or stationarity itself.

## Full native executed matrix and controlled indefinite principal minor
The checker pins the N36 temporal stationary benchmark and independently enumerates the ordered 3×3 source/sink pairs. Component rows are electric/magnetic Clifford monomials χ:(γ0γ1,γ1γ2), dT at offsets ±1:(γ1,0), dS at offsets ±1:(−γ1,γ0γ1γ2) with derivative weights ±1/2. For each source offset j and sink offset i the true separation is d=t+i−j in {10,…,14}; no unphysical time wrap or coincident contact is inserted. The full neutral AP kernel is y0(d)I+y1(d)γ0 and source charge-conjugated transpose of a k-gamma monomial contributes (−1)^{k(k+1)/2}. Original electric clover covariance is actual cyclic E_d; magnetic covariance is 4×actual relative-center transfer C_d. Electric–magnetic cross traces vanish by Clifford support. The checker computes both projections and both ordered versions of all entries independently, intersects the equal entries, and compares the six χ-column entries to the prior independently directed formula. Returns zero/minus/plus and continuous mass-tube receipts. Values are normalized by the common selected finite law's positive mass; the absolute signed raw scale of that selected orbit was not measured or equated to Haar.

At m=0 the C-projection (χ,dT) principal block is exactly
```
[[0, 4/75],
 [4/75, 0]],
```
so determinant = −16/5625. It is indefinite regardless of common sign convention or nonzero positive normalization. This is native, not a synthetic counterexample imposed on the matrices. It also survives in a true positive-measure stationary restricted ensemble: extend PORTS to the derivative source by triangle in its two original times; no extra support factor (absolute weights 1/2+1/2), and all 18 original normalized marks have the same ≤7.093e−8 error to the frozen center-profile averages. In this stationary cell the exact uniform-center versus center-integrated mismatch is ≤2^-1000 also for all 18 entries (same even characters, all reference row norms bound trace magnitudes <12). With outward interval error, the C principal determinant has upper <−0.00284443687954. Therefore even PSD on every positive-Pf invariant restriction is false and cannot be a general signed complement gate. This is not a statement about the unknown actual A_stat^c matrix's individual eigenvalues. Thermal reflection positivity controls a different reflected/conjugated source pairing, not this projected same-lag raw matrix.

Regression accepts only the six needed χ-column values when diagnostic blocks absent, refuses contradictory reciprocal enclosures, and retains raw invariants when signed Z touches zero (normalized outputs unknown). Replay `python3 -W error -B check.py > symm.json`, ~0.06s arithmetic CPU. No new solve, sampling, GPU or Git.
