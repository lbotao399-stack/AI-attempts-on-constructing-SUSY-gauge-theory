# Independent-Haar refresh and defensive bridge: native beta8 N6

Source #53 at 9862aa2a5fe6493ebf35960501100dab6570dc5f,
n1/research/october_ym_majorana_20261124/wilson/ward_ensemble.
ward_sample.py L23–43/L46–64 original AP Wilson stencil;
wilson_gauge.py L77–101 Wilson reversible sweep (reversals of chosen order
equally likely); bounded_ward.py L88–107 selects an independent Haar move
with probability 1/64 and accounts for its Wilson action difference.
Original raw target is normalized charge-oriented Pf, no fixed terminal or
data change. Run beta8_refresh_bound.py with stdlib Python for exact integer
constant comparisons (no transition or factorization).

With f(U)=exp(-8S)W(U), Z=int f relative to product Haar, C=sup f,
the independent Haar MH off-diagonal density is min(1,f(V)/f(U)).
It minorizes (Z/C) pi(dV), sharp uniformly for that refresh kernel by
taking U at a maximizer and sets excluding U. Mix separately corrected
reversible stationary kernels with refresh probability q, and hence obtain
minorization q Z/C and TV<= (1-q Z/C)^t. This is not an upper bound
on the speed of the full mixture (the local kernel may help).

For single native vacuum |P_m| (|m|<=1/2592), choose elementary 01
plaquettes starting at even 0,1 coordinates with axes 2,3 arbitrary,
and independent similarly chosen 23 plaquettes. These 648 sets are link
disjoint. Dropping other nonnegative prices gives Wilson partition <=z^648.
For one probability-Haar plaquette q0=1-t, z=(2/pi) int_0²
exp(-8t)sqrt[t(2-t)]dt <=1/(16 sqrt(pi))<1/27 by extension to infinity.
The global raw Pf cap <10^5059 and 27^648>10^927 give Z_abs<10^4132.
At the free field Wilson price is zero; exact AP momentum downward product
gives P_free>10^4700 uniformly, hence Z/C<10^-568. For the smaller
validated near-zero eta, the prior independent positive integration gives
Z_abs>=Z_+>10^-9224, while C<10^5059, so the certified lower minorization
is q*10^-14283. Even the best actual uniform refresh minorization is tiny.
Neither number is a measured transition throughput, acceptance or ESS.

Defensive bridge W=a+lambda b with a=|P_m| and b=|P_b|:
target/reference weights a/W and lambda b/W lie in [0,1] and their
stationary means are Z_m^abs/Z_W and lambda Z_b^abs/Z_W. Thus
Z_m^abs/Z_b^abs=lambda E[a/W]/E[lambda b/W], with no known normalizer.
To form a signed marked mean use E[Q_j/W]/E[P_m/W] in native ordered
unnormalized contour; Q_j are original ordered cofactors (not normalized
marks at vacuum zeros). A vacuum-only bridge does not bound all Q_j/W.
If required, include the relevant abs cofactors in W, preserving all
density ratios. Positivity/sign-gap of the target may certify >0, but
available absolute denominator lower is tiny; derive a usable tolerance
from actual same-law independent information rather than assign one.
Stationary moments do not supply finite-time confidence without
dependence/tail/burn-in and ratio-denominator estimates.

Qualification only: 8 transitions are a deterministic chained smoke check
for state retention, field/mark hashes and rejection accounting; 32 match
the native markov.py batch-boundary receipt practice. At q=1/64 these have
expected Haar-proposal counts 1/8 and 1/2, and no-proposal probabilities
(63/64)^8 and (63/64)^32; neither forces an accepted Haar move. Exercise
the Haar proposal branch in a separately tagged regression if needed
and exclude it from production statistical observations. A reference-law
and target-law state remain different observations (decisions may be
coupled but do not make independent chains or give target stationarity),
and every retained/rejected state must be identified under the chosen
target/envelope. These tiny checks can accept plumbing only, not
mixing, confidence, positive denominator margin, or an allocation claim.
