# Larger 4³×6 paired raw charged and neutral sources
Finite adjoint overlap, beta6, same all-axis AP spin and periodic gauge. Actual two diversified accepted configs IDs3 and4 (tags1/2) from live larger_replica_944865, selected after first .2 and .25 local MH accepts. Immutable input archive larger_charge_neutral_input_34.npz SHA256 0e9e25f8bfdf4bf94a11f7a74f24a79b1e278ecad440a530a7877fbbca0fd7ed retains exact U,V,A, config IDs/tags, masses/shape/parent seed. No stationary or physical coefficient claim.

Sparse practical benchmark one 12-RHS degree400 sign took9.74s at N=4608, so full batched CG over many local columns would be slower than one direct dense spectral decomposition. Compute literal centered P=-D^-1 C^-1+C^-1 once per selected actual configuration via H positive spectral projection and dense solve for all selected site columns. Two BLAS threads; runs concurrently with one separate 2-thread gauge spectral block, memory observed feasible early. No second eigensolve for different sources within state. Same prior gamma/C, raw clover and JΛ, oldKS conventions.

Origins y=(0,0,0,0),(1,1,1,1), five displacements each (1,1,0,0),(1,0,1,1),(0,1,1,2),(2,1,0,1),(1,1,1,3), all distinct x!=y. Full selected site blocks retained internally; source data includes literal centered solve residual/chirality/skew defect, H gap. For charged B1=X0·X1,B2=X2·X3 compute B21/B12 ordered raw four odd fields via cross Wick contraction
 C_{ab,cd}=Σ_{ij}[−P_{xa i,yc j} P_{xb i,yd j}+P_{xa i,yd j}P_{xb i,yc j}].
B1/B2 same-chirality local means vanish at nonsingular literal centered D. Compute same-charge B11/B22 null as diagnostic, not general NP selection rule at exact kernels. Neutral R_{αdotβ}=X_α·X_dotβ, four components ordered (0,2),(0,3),(1,2),(1,3). For each of 16 component pairs compute fixed-gauge cross C above, local means r_x=Σ_a P_{xαa,x dotβ a}, r_y similarly, local disconnected product r_x r_y^T, full four-row Wick C+r_x r_y^T. Preserve all pieces separately. Neutral gauge-ensemble connected would require E(full)−E(r_x)E(r_y)^T, not simply E(fixed-gauge cross); no claim this is physical normalized R.

Exact free benchmark check_charge_neutral_free.py:
P_X(z)=−κ γ·z C^-1/|z|⁴, B21=B12=−3κ²/|z|⁶ in raw field order, B11=B22=0. Neutral separated fixed-gauge cross +3κ²(tz)_{αdotδ}(tz)_{γdotβ}/|z|⁸. Explicit temporal-axis neutral matrix has off-diagonal (0,3),(3,0)=−3, diagonal (1,1),(2,2)=+3 (κ=1, |z|=1), rest zero. Symbolic polynomial sign and direct ordered local Pf arithmetic checks PASS. Gauge covariance exact as previous: color singlet contractions invariant under H/P adjoint conjugation; no arbitrary phase.

    python -B check_charge_neutral_free.py
    python -B charge_neutral_readers_live_source.py >larger_charge_neutral_34.jsonl

Replay later from immutable selected archives:
    python -B charge_neutral_readers.py --archive larger_charge_neutral_input_34.npz --ids 3,4

Exact live source SHA256 6a33b079450fa90aab9b538918eb10d28f287471cd279adfb0ff0e150151b328; replay script supports config ID map and differs from live source; numerical results pending. Same fields at three positive masses can be conditional permutation reweighted using exact archived Pf ratios, only as a finite unordered-set diagnostic, not an equilibrium expectation. If using exactly two selected states at .2/.25 holding third fixed, correct conditional two-assignment weights, then retain neutral full/means separately before any connected subtraction.

Live source eig/solve first attempt completed but failed before emitting data because profile x coordinates inherited NumPy int64 shape; no numerical value from that attempt used. Replay corrected geometry to native ints, JSON coordinate serialization tested, restarted immutable archive IDs3,4. Replay SHA256 adfa1cb59de6506b33fd1fbb616ab66e8751dd7fe869ec9cc047d9e12667d5bd; exact free test e6dc8f362acb0c014336c4fea24cf38e0453519cb6cf7ab969a2391684c5c571. A separate report script charge_neutral_report.py takes both readers, exact .2/.25 conditional two-assignment massless weights, retains full/mean/cross/covariance, tests connected decomposition. No equilibrium interpretation.

## First actual paired reader checkpoint
Corrected replay on immutable input succeeded for accepted config3/tag1 (after actual .2 block), elapsed197.19s. Literal centered solve relative residual4.009e−16, same-chiral defect1.776e−15, selected block skew1.332e−15. Ten separated profiles concatenated raw norms:
- B21=.0036419344; B12=.0036419477.
- B11=2.25e−31; B22=3.35e−34, consistent with exact same-chirality zero on nonsingular massless centered complex.
- Neutral full four-row Frobenius=.00716471893; fixed-gauge cross=.00716471893; local disconnected norm2.943e−12; local onepoint-vector norms x=2.688e−6, y=3.520e−6 (not assumed zero).
- JΛ norm1.08887e−7; old K–S5.81207e−8.
These compare actual charged and neutral raw sources on same accepted interacting state. Local onepoint terms explicitly retained, not dropped by asserting gauge symmetry. No physical comparison or gauge connected expectation.

Second config4/tag2 actual dense reader still running. Until two output lines exist do not run conditional two-state report or claim its results. Reader data file is live append stdout; immutable input ensures reproducibility.

## Completed second reader and exact conditional weighted source arithmetic
Both actual accepted configurations evaluated, 20 total ordered profile pairs, total reader wall376.85s (shared gauge load). Second config4/tag2 centered solve residual3.823e−16, same-chiral defect3.553e−15, skew2.109e−15. Ten profile norms: B21=.00331619461, B12=.00331617676, B11=2.763e−31, B22=2.442e−34; neutral full .006494800468, fixed-gauge cross .006494800468, local disconnected3.416e−13, local onepoint norms1.460e−6 and7.325e−7, JΛ2.178e−7, oldKS9.399e−8. Confirms first reader charge/neutral structure on distinct actual gauge field.

    python -B charge_neutral_report.py >larger_charge_neutral_reweighted.jsonl

Exact conditional two-assignment weights at .2 and .25 holding third replica fixed, using actual spectral Pf ratios. Conditional normalization on this one retained pair only; massless source means, full neutral four-row means, weighted fixed-gauge cross and weighted local disconnected terms kept separate. Conditional weighted covariance = weighted local disconnected − product of weighted local means; conditional two-state connected = weighted full − product means = weighted fixed-gauge cross + covariance. Identity checked to <1e−12, retains tiny covariance rather than dropping by assumption.

| diagnostic concat norm | .2 | .25 |
|---|---:|---:|
| conditional denominator | .00482924446 | .00025173801 |
| normalized weights cfg3,cfg4 | .421994,.578006 | .445824,.554176 |
| B21 | .00345337939 | .00346113895 |
| B12 | .00345337480 | .00346113511 |
| B11 | 1.989e−31 | 1.965e−31 |
| B22 | 2.320e−34 | 2.339e−34 |
| neutral full | .006698067289688 | .006713191045422 |
| neutral fixed-gauge cross | .006698067289692 | .006713191045425 |
| weighted local disconnected | 1.264586e−12 | 1.332428e−12 |
| conditional covariance local means | 8.527510e−13 | 8.637635e−13 |
| conditional two-state connected | .006698067289685 | .006713191045418 |
| JΛ | 1.518662e−7 | 1.486416e−7 |
| oldKS | 6.725e−8 | 6.608e−8 |

Conditional covariance norm/full norm ~1.27–1.29e−10 in this specific tiny nonstationary pair. Does not prove ensemble covariance negligible or establish an interacting normalized physical source. This is fully evaluated arithmetic rather than fitted or claimed gauge expectation. Raw and weighted JSONLs contain every complex matrix and local onepoint profile.

Final raw JSONL SHA da1e922829f0c4342a8921abd02c5b8645c8af4a2cf94fd14d715da89b7b962c; weighted JSONL SHA30d36970e778ef56c03b818634654cf4dc864ef9591bd707ba671cc8f0bfb8e5. Immutable input snapshot pinned above. All sources local, no writes to repository.
