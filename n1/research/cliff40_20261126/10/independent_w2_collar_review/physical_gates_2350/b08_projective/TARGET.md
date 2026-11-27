# Joint projective exterior target with signed exact center-character bins
Scope: original native N36 AP fixed bare β_W=4, t=12/full χ, same β and mass chart [−1/20155392,+1/20155392] as the pinned actual two-orbit selected base (equal-count U/RU finite fixture, not a measured part of ambient Haar). No production/GPU/Git/sampling.

## One joint target, not independently normalized components
Write base raw mass Z_A>0 and rows a_r=Z_A μ_A,r. Let b_Z,b_r be the unknown EXTERIOR sums with the same normalization, source and common positive reference units; do not assume any sign or identify b_Z with unsigned gauge volume. Define
```
ζ = b_Z/Z_A,
e_r = (b_r−μ_A,r b_Z)/Z_A,
μ_total,r = μ_A,r + e_r/(1+ζ).
```
Thus (1+ζ>0) protects the actual total partition. A huge positive exterior contribution proportional to (Z_A,a) is harmless, because e=0 exactly. Separate absolute limits on b_Z and b_r would wrongly reject it. In contrast, a sensitive moment error can fail even when its isolated component determinant is acceptable. Before using intervals, make b_r−μ_A,r·b_Z as a joint centered raw integral with shared random variables/coefficients. A generic determinant drift with limits |δ_r|≤L_r for δ=e/(1+ζ) is the sum over its two product edges (i,j) of |μ_A,i|L_j+|μ_A,j|L_i+L_iL_j; apply to P endpoints and D over the entire connected interval.

## Character/action binning performs cancellation before taking magnitudes
For an original representative U, expand true undivided cofactor row as Σ_S c_{r,S}(U) χ_S(σ), |S|≤4, χ_S=∏_{j∈S}σ_j. Z row has only the empty coefficient p(U)=Pf(CD_W)/Pf(C), invariant along the orbit even when it is negative or zero. Let A=(β H,β J) be the exact action-vector in a common oriented orbit frame; put T_S(A)=2^-36∑_σ χ_S(σ) exp(A·(σ, σσ_next)). Partition the exterior only through proven action seams/identities, not matches of midpoint or nearby numerical samples. For an exact bin, regroup:
```
b_Z = Σ_B T_empty(A_B) ∫_B e^(−βK) p dν,
Z_A e_r = Σ_(B,S) T_S(A_B) ∫_B e^(−βK)
                 [c_{r,S}−μ_A,r p 1_{S=empty}] dν .
```
All quantities under each integral are *signed* and cancellations may occur before evaluating the common T_S or taking an absolute bound. Reframe representatives only by a certified center sign transform: the character coefficient and the reindexed kernel pick the same sign, so their product is invariant, but naked coefficients from inconsistent frames cannot be combined. Do not cancel distinct S via character orthogonality under a nonuniform tilted Wilson law; only proven action symmetries give such zeros. A finite exact-bin identity alone does not guarantee bins have positive ambient Haar mass.

Practical near-action alternative for broad cells: choose a fixed A_B and uniform norm bound ||A(U)−A_B||_1≤Δ_B. Per spin configuration, exp of the exact exponent differs from the reference by at most exp(reference)(exp(Δ_B)−1). Therefore for every S,
```
|T_S(A(U))−T_S(A_B)| ≤ (exp(Δ_B)−1) T_empty(A_B).
```
First use the same signed coefficient aggregate at A_B. Bound only the residual by this factor times the integrated total variation of centered coefficients actually gathered in B. This is valid without independence of marks and actions or assuming any sign for T_S; applies to b_Z with p alone and to e_r with centered coefficients. Requires certified measure, actual cell ∆, source/weights and residual variation; a synthetic bin never fills those rows. p can be zero while original undivided c survives. The Python arithmetic checks exact-key cancellation but does not discover analytic relations/masses in ambient Haar.

## Numerical target for the frozen actual two-orbit fixture
Require ζ≥−1/2 at both endpoints and the whole connected interval. Per-row centered residual target:
 
| Original rows | Centered residual limit |
|---|---:|
| c1,c2,tau1,s1 | 1/100 |
| tau2,s2 | 3/40,000,000 = 7.5e−8 |

No upper bound on ζ is required. This permits full normalized row drifts at most 0.02 or 1.5e−7 respectively. At both endpoints the two sensitive projection-2 rows dominate P sign cost; the other rows need not be known to 1e−7. Applying directed enclosure to the exact pinned base yields P_minus ≥4.8088016107e−8 and P_plus ≤−4.8087973324e−8; D≤−4.5499818820 on the full interval (quotes rounded conservatively). This only quantifies **how good actual exterior evidence must be**. The physical negative-only reflected chart still cannot use the positive diagnostic endpoint.

Requested false positive: choose exact raw fixture Z_A=1,Z_B=9, both blocks normalized c2=tau1=1, c1=tau2=s1=0. Put s2_A=(+3,−3), s2_B=(−1,−1). Separately normalize and average rows incorrectly: P=(+1,−2), D=−1, apparent pass. Correct raw joint aggregation yields P=(−3/5,−6/5), D=−1, no bracket. Also tested signed same-action/same-character cancellation and refusal of partition coefficients in nonempty characters. Native base computations are real; these failure demonstrations are illustrative contract fixtures.
 
Replay locally: `python3 -W error -B check.py > projective.json` (CPU ~0.04s), pinned inputs bundled.
