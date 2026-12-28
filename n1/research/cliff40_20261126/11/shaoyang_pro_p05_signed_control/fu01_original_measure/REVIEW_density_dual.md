# Independent review of the local density and normalized signed test

Reviewer: ChatGPT GPT-6 Astra Pro, /root/fu01_obstruction.
Human operator: Guo Shaoyang. Review type: distinct-agent internal AI
analytic review and independent replay. This is not external human,
cross-model, or formal proof-kernel certification.

I did not author the local rank/Pfaffian theorem, heatbath calculation or
root's normalized dual proof. I suggested spelling out the all-mass-window
arithmetic during review; root reported an independent derivation and
arranged an additional separate check of that refinement. This overlap
is disclosed rather than counted as a new independent author/reviewer
pair. My separately authored obstruction.md is not reviewed here.

## Reviewed versions

| File | SHA-256 |
|---|---|
| density_bounds.md | 3753b909a9b88241db187642592d039b05a64975e2cc3feb88b9756321777b81 |
| verify_density_bounds.py | a2f52aa73b8bfdda1ef4dfdcf446d6cf9b33b5b8dfd0fe2f629d87f3a6a54208 |
| normalized_dual.md | 6cbd44a2f501b4a73ab726560f325d1d1c201ba2d2d1ee42a8a51d404af26a42 |

## Decision

Accept the stated bounded original-law results and the explicitly
conditional signed-tail supplier. No unresolved mathematical objection
was found in these versions. They do not prove that the required
conditional signed loss is small outside the certified product patch,
that the exterior expectation is controlled, or that C14 is closed.

The principal completed claims are:

- an actual one-link normalized density with conditional essential
  range ratio at most 81, uniform in N>=3 and 0<=t<=1/2592;
- the original interacting negative-part and full canonical-source
  contribution of the fixed inherited product patch, divided by the
  physical signed partition, less than 10^(-5000000000000) at N=432
  throughout that mass interval and beta=4 log432;
- exact new pure-Wilson conditional moment enclosures at the inherited
  field's exterior, with no claim that global cofactor coefficients
  have been supplied;
- a correct conditional normalized-weight extremum and its same-law
  signed denominator/source-ratio criteria.

## 1. Positive reference and complete source coefficients

For s=t+c/V, the physical difference is B=(s+t)I and
2H_s-B=2W+(s-t)I>=0. This exactly matches the inherited full-degree
contraction/cofactor lemma; a low-rank hypothesis is not needed here.
The scalar periodic heat-path majorant gives each local spin/color
block of H_s^{-1} at most q=3/4+1/(Vs), retaining the zero contribution.
The actual antiperiodic seam remains before taking that majorant.

The condition c>=12/7 implies q<=4/3 and hence (3q/4)^k<=1 at all source
degrees. For c=4, q<=1 and the source-pair factor is at most 3/4.
This verifies |P|<=M<=1 for the complete canonical envelope without
inverting the physical negative-mass matrix or deleting saturated
coefficients. A different physical source/contact map remains in M_T.

## 2. Single-link Pfaffian ratio and true normalization

Ad(u)-Ad(v) has rank at most two and norm at most two for actual compact
links. The two Wilson hopping blocks carry complementary rank-two spin
projectors. After applying the inherited charge matrix, the off-diagonal
skew block has rank at most four and norm at most two. Its skew expansion
therefore has at most four rank-two update pairs.

Each singular vector in those pairs is supported at one original
endpoint. Strict accretivity factors the auxiliary inverse through
H_s^{-1/2} and a contraction. Exterior-product/Hadamard control bounds
each order-j Pfaffian contraction by q^j, with no combinatorial or
two-site metric multiplier. Expanding the four pairs gives (1+2q)^4.
Both positive Pfaffians have the inherited orientation, so reversing
the two links gives the reciprocal bound as well.

This proves K<=81 for c=4, not merely a rank-eight numerical observation.
The old scalar Green bound is used as a pinned premise; its old finite
residue computation is not rerun.

The conditional normalizer is exactly E_q p_s. Thus
w=p_s/E_q p_s has unit conditional mean. Its conditional range ratio
is at most K, while the separately safe interval [1/K,K] is weaker.
The exterior marginal in nu is the actual mu_s marginal. This is
essential to the equality w dnu=dmu_s; no product exterior or
identity-terminal law was substituted.

The one-sided tails in equation (8) are also correct. On a nonempty
event {w>=r}, the essential infimum is at least r/K. If q is its
probability and T its weighted probability, then
1>=rq+(r/K)(1-q) and
1>=T+(r/K)(1-q), with q<=T/r. These give the two displayed bounds.
The total-variation envelope follows from the chord bound optimized
at conditional essential infimum 1/sqrt(K), for each fixed exterior,
then averaged over the actual exterior law. The author clarified this
conditioning before the final hash was pinned: a global ratio K was
not asserted across different exteriors. Its 42/29 and 8/5 blind-error
constants show failure of that particular sufficient error budget only.

## 3. Actual heatbath and product-patch upper bound

The original link occurs in six distinct plaquettes. Its pure-gauge
conditional density has exponent beta h dot q with |h|<=6.
The bound on the heatbath maximum follows from an actual SU(2) Haar
cap, not a replacement distribution. The author's constants
3 pi^3 sqrt(e)/8 < 20 follow from pi<22/7 and sqrt(e)<5/3.

As an independent check, integrate to delta=(1+kappa)^(-1/2)<=1 and
use sin(theta)>=5theta/6, cos(theta)>=1-theta^2/2. With pi<4 and
exp(1/2)<2 this gives the even stronger reciprocal normalization
25/432*(1+kappa)^(-3/2)>1/20*(1+kappa)^(-3/2).

The Haar cap upper bound 2 epsilon^3 is valid for epsilon<=1.
Combining it with the true conditional fermion ratio gives the
full-conditional probability bound. Repeated conditional expectation
then bounds the entire 4V-link product event by its 4V-th power.
Independence of the link events is neither assumed nor needed.

For the signed physical normalization, the inherited mass transfer
comparison gives exactly
Z_s/Z_- <= exp[(12Vt+24)/(1-t)].
The numerator envelope on the patch is at most p_s pointwise.
Both factors refer to the same beta, regulator and original sources.

I independently checked the exact all-window fraction
417942270720/2591 < 162000000 and the Haar cap expression
129730653/819200000000000000000000000000000000000000000 < 10^-36.
The author's use of e<10 gives the stated less-than-10^(-5e12) result
with room to spare. The patch need not remain negative at every mass:
its negative part is always bounded by the same canonical source
envelope. The statement that it is wholly negative is restricted to
the inherited small mass interval.

This is an upper bound only on that fixed tiny product patch.
No step replaces the whole negative event by it. The factor kappa_B
for a distinct complete physical source/contact dictionary is explicitly
retained rather than claimed at most one.

## 4. New moment calculation and its limits

The one-link rank-eight skew update makes each canonical Pfaffian
coefficient an even quaternion polynomial of degree at most eight
on the unit sphere. The qualification concerning sphere-vanishing
ambient polynomials is necessary and present. Physical source
multipliers add their actual degree.

The S^3 Haar monomial formula, Taylor series and geometric tail bound
are correct. Positive Taylor terms permit outward evaluation at the
certified kappa endpoints, then numerator/denominator division.
The program reads only the old field's coordinate DATA via AST and
imports helper definitions; the old sign and box verification main
routines are not called.

The code accumulates the raw staple-matrix quaternion sum. The vector
in the heatbath scalar product is its quaternion conjugate; their
norms agree. Only that norm and moments along the correctly aligned
heatbath axis are reported, so this convention causes no numerical
error. Future unaligned component calculations must retain that
conjugation.

The stated moment is a pure-Wilson one-link conditional moment, not a
fermion-weighted or full-gauge expectation. The actual global cofactor
coefficients and the maximum/absolute values in the full source
envelope remain unsupplied.

The root note's final clarification is correct: the polynomial moment
formula, once supplied those actual coefficients, gives
E_Q(wP)=E_Q(p)/E_Q(p_s), because w=p_s/E_Q(p_s) and P=p/p_s.
It does not turn E_Q(p/p_s) into a ratio of moments. The unweighted
ratio and the optimized positive-part functions require their own
nonlinear integration. Averaging the true conditional value over pi_s
retains the same physical exterior law and may improve the range-only
bound, but no value or signed control of that average is asserted.

## 5. Normalized dual and the different conditional laws

For bounded real f and K>=1, the function
g(u)=K E(f-u)_+-E(u-f)_+ is continuous and strictly decreasing, with
opposite signs at the two infinite limits. Its unique zero is therefore
well defined, also for constant functions and atomic distributions.

For a normalized v with range ratio at most K, select its essential
infimum a>0. Splitting at the zero u gives
E[v(f-u)]<=a[K E(f-u)_+-E(u-f)_+]=0.
The weight proportional to 1+(K-1)1_{f>u} attains equality; the actual
normalizing constant remains in the formula. Ties do not affect the
conclusion because f-u vanishes there.

Conditioning this exact result under each Q_eta and averaging with the
actual pi_s proves the root note's denominator and source tests.
The sign of U_K(-P) is negative exactly when K E P_-<E P_+.
For canonical M<=1, the separate denominator margin delta_N indeed
gives a source ratio at most 1/delta_N. The final text explicitly divides
a raw physical/contact envelope mathcal M_T by p_s before inserting its
normalized M_T in the same expectation; this clarification preserves
the ratio identity and supplies no unproved M_T<=1 claim.

The canonical radius was renamed r0=1/2 after review to distinguish it
from the free ratio target r in M-rP. That precision issue is resolved.

The one-link exterior and one-spatial-slice conditioning are different
sigma-fields. The note correctly refuses to import slice positivity
into the one-link signed-tail test. Its final clarification correctly
distinguishes (E[P|slice])_-=0 from the generally nonzero E[P_-|slice].
A positive conditional mean does not delete negative configurations.
Neither iteration of K nor a different unweighted exterior would remove
the unpaid correlation.

## Independent executed checks

Working directory: /tmp/shaoyang-susy-pro-20261201-p05.
Executed on the authorized CPU:
~~~sh
python3 -I -B n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/fu01_original_measure/verify_density_bounds.py
~~~
Exit 0, PASS: 64 literal endpoint updates including both seam signs,
495 exact sphere identities, compact/noncompact rank control, exact
Haar and normalization constants, and the new patch upper bound.

The replay gives
1456422135857/10^10 < kappa < 728211067929/5000000000 and
979613357/10^9 < E_heatbath[(hhat dot q)^2] < 489806679/500000000.
These agree with the written decimal enclosures, with no floating-point
gate. The reviewer also executed independent Fraction checks of the
25/432 heatbath constant, cap probability and all-window mass factor.

No old finite-box verifier was executed. No numerical statement about
the missing full conditional Pfaffian or the optimized exterior signed
tail was inferred from these checks.
