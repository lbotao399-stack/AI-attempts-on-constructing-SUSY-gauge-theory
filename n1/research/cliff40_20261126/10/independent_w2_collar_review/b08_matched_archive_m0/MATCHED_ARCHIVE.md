# Matched β8 N6 absolute m=0 Ward endpoint replay, #53 frozen archive
Pinned read-only original #53 source at 9862aa2a5fe6493ebf35960501100dab6570dc5f, ward_ensemble/ward-a8-four-origin-4096.rows.gz, Git blob 255a915ed4e4f3d0443c83a619596054cf137558, compressed SHA256 022f2d3b67d24305f4e997787d1d562782e800c046acc57e4837ca64a23ce809. Fetched only exact project blob after parent read-only authorization. Validated all 8256 unique row IDs/CRCs, N=6,t=2, exact native four origin list [0,21,111,126]. Eight matching seeds 720002/3,720018/19,720034/35,720050/51, four cold and four hot, beta=8, 256 warm-up, m_base=−1/5184, same Wilson absolute-Pf chain. They are not earlier one-origin 700xxx lanes nor heavy 810xxx runs. Each selected seed has all 128 32-stride checkpoints; no missing row/endpoint/sign/finite residual on 1024 archived viable checkpoints, but no guarantee on unobserved stationary support or independently rejected simulations.

| Candidate | Native marks? | Absolute law identity |
|---|---|---|
| m=0 | Yes, reevaluated in native #53 operator at each retained checkpoint state | Base fields at m_base=−1/5184; target original m=0 via positive w=exp(log|Pf_0|−log|Pf_base|), never reuse m_base's source means |
| m=−1/5184 and −1/2592 | Yes, respectively base and other native endpoint | Outside the mass cap |
| All other nonzero m inside cap | None observed in this original archive | No online/direct or archived means can be assigned |
| Earlier single-origin m=0 | Native but mismatched source protocol | Not pooled |

65-digit Decimal exponentiation/means from stored decimal raw records; no exact physical rounding claim. For window 2049–4096 (512 endpoint observations, 64/seed) weight span 1.43353151–1.43560770, mean 1.43448354, point residual <=1.52874e−15, and zero recorded base negative states. Kish raw concentration is near 512 but is not an effective Markov-chain sample count. Receipt gives channel means c,T,S for all probes. Full probe D,B:
* Early (1–2048), product of means: D −4.522353e−5, B −2.177023e−4.
* Late product of means: D −3.924436e−5, B −1.950714e−4.
* Late distinct-seed ordered wedges, same normalization, quarter per hot/cold order: D −3.926710e−5, B −1.951263e−4. They are not arithmetically identical to the product of empirical means. Late cold D −2.775696e−5, hot D −5.090397e−5; all single-seed omissions on pooled late means still negative.
* 2048 conditional finite-resamples each: stratified whole chain (late D 2.5th–97.5th percentiles [−5.48690e−5,−2.25297e−5], B [−2.07459e−4,−1.83305e−4]); separate circular within-chain blocks of 8 checkpoint marks (D [−5.59134e−5,−2.33307e−5], B [−2.11485e−4,−1.80083e−4]). Descriptive resamples only. Repeated fields/residence and shared ordered cross products are not independent observations.

At m=0 same-law signed-vs-absolute discrepancy is exactly zero (native vacuum Pf_0 nonnegative for all fields). Any quantitative minuscule negative-support comparison at other masses is a different bound, and is not a confidence interval for these data. Missing are evidence of base chain stationarity/mixing or explicit finite-time bias, target importance-ratio and unbounded-mark tail controls (observed weights are not a global bound), and actual native nonzero target masses within the cap with simultaneous interval uncertainty. None of the two negative finite determinants gives a rigorous Ward sign or target mass bracket. No physical samples, new solves, or Git writes.

Replay: OPENBLAS_NUM_THREADS=1 python -W error -B abs0.py ward-a8-four-origin-4096.rows.gz > receipt.json


All other seeds in the frozen archive are excluded by protocol, not by
observed signs: 8 have beta4 near-zero, 24 beta4 deep-mass, and 24 beta8
deep-mass. No source-free legacy row or short overlapping volume is pooled.
The original source #53 archive README defines the Wilson-reversible
random-order proposal and absolute-base-Pf Metropolis correction; invariant
law does not imply that these trajectories reached stationarity.
See the new [base weight theorem](../b08_native_ranktwo_near_zero/base_weight_crossing/BASE_WEIGHT_CROSSING.md):
the original base-to-zero raw importance ratio has infinite second moment
under its stationary law (including literal binary64 base mass). The
bootstrap plots above do not capture this tail. A direct target estimator
and optional deterministic [mark cap](../b08_bounded_direct_mark/README.md)
are available; no new samples were generated. Do not claim any particular
self-normalized marked estimator's limiting variance without further analysis.
