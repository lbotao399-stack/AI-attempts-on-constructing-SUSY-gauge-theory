# R165 independent endpoint martingale scope audit

D06 Issue #300 / PR #303; original Wilson–Majorana, Renko6626.
Native Dot martingale_review165, distinct internal AI mathematical
audit, not human review. Exact R164 parent
a7fdc36992c1fecc66373aba8f17b01ee90f36a5. Audited
endpoint_martingale165.md at proof blob
17ba9d37096d4a12c0a79b7782643dd72b734596.

**Accept at the stated conditional scope.** Given correct one-step
marginal transitions conditional on the full joint past, both backward
heat observables are martingales on that same filtration. Expanding
their terminal sesquilinear pairing, the initial-martingale versus
increment terms and cross-time increment pairings vanish by the
conditional expectation at the newer time. This does not assume
joint stationarity, Markovity of the pair, or joint reversibility.
The individual marginals are stationary at every time, so the exact
increment variances are differences of successive squared marginal
norms. For a genuine positive heat-bath average the loss spectrum is
in [0,1]; the actual variance multiplier is at most twice the loss.

For the R162 comparator source, at step distance r from the terminal
time, the Gaussian variance multiplier is at most
(2\lambda e^{-2r\lambda}). For r>=2, use
(\lambda e^{-(r-1)\lambda}\le C/(r+1)), and for r=0,1 use
boundedness on [0,1]; this yields the stated
(C(r+1)^{-1}e^{-(r+1)\lambda}) comparison. The atom at zero is
annihilated in the exact increment variance; it is allowed in the
CDF bound on the initial heat term. Integrating the CDF bound
(L(\sqrt{s}+N^{-1})) against Laplace weights gives the successive
variance (O(L[(r+1)^{-3/2}+N^{-1}(r+1)^{-1}])) with constants
uniform in the chart. Summing products of standard deviations pays
(M^{1/4}+N^{-1/2}M^{1/2}), instead of charging the total Gaussian
norm against the full actual-chain movement as in the earlier estimate.

Chart Jensen and R162 form domination preserve the result. With
(\delta=a^{4/3}), at (M=\lceil\delta^{-1}\rceil) the amplitude is
(O(\sqrt L(\delta^{1/4}+N^{-1/2}))), so the squared first-band
price is (a^{4/15}\operatorname{poly}\beta). For a longer given
path, the last (\lceil\delta^{-1}\rceil) updates still have the
correct stationary marginal starts and full-past conditional
updates. Thus there is no upper allowed horizon. For smaller
horizons (M\gtrsim a^{-4/5-\varkappa}) the (M^{-1/4}) amplitude
has a strict positive physical power, so only a single terminal
source check is needed rather than Cesàro matching. The endpoint
(a^{-4/5}) is not asserted by this estimate.

Independent execution on cloud:
`python3 -I -B verify_endpoint_martingale165.py` passed 150 exact
co-adapted backward-martingale telescopes and finite scale checks.
`lake env lean -t0 -DwarningAsError=true VerifyEndpointMartingale165.lean`
with actual Lean 4.36/mathlib passed five declarations, standard
propext / Classical.choice / Quot.sound only; no sorryAx. These
artifacts do not establish the analytic conditional or spectral input.

The proof still requires true physical source matching on the
terminal joint law with total residual (o(a^{1/5})), or a genuine
signed alternative. It does not construct that coupling, control a
marked derivative, change the original physical filter time, or
settle D06. Use the R163 comparison only in its unmarked scope.

Signed: Native Dot martingale_review165, 12 December 2026 UTC.
