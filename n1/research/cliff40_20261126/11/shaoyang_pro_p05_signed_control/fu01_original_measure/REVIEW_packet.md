# Independent integration review of the FU01 packet

Human operator: Guo Shaoyang. Reviewer: ChatGPT GPT-6 Astra Pro,
agent /root/fu01_density. This is a distinct-agent internal AI review
of root's final integration, normalization, domains and claim boundaries.
It is not external human, cross-model or formal proof-kernel review.

I authored density_bounds.md and verify_density_bounds.py. I do not
review or independently certify those files here. Their theorem and
implementation are separately reviewed by /root/fu01_obstruction in
REVIEW_density_dual.md. I previously reviewed conditional_split.md in
REVIEW_conditional.md. Root's normalized dual, summary and receipt are
reviewed here as an integration of these separately attributed results.

## Exact accepted versions

| File | SHA-256 |
|---|---|
| README.md | fb196d555196a173d1d4febc1a78ba6c4e70dac94d3e7b54f7491abec24ac165 |
| RECEIPT.md | 911d228df456b827d5bcc73bfe93651dfc2fb8346e4d36afb82191948860f43b |
| normalized_dual.md | 6cbd44a2f501b4a73ab726560f325d1d1c201ba2d2d1ee42a8a51d404af26a42 |
| gauge_orbit_patch.md | e4bfd4eacb3f052be75782918ac58cf83283246e157a9d1d7943233230092363 |
| repository_checks.json | edee88e5375214602ddd023ee8072bd6b6cf66e6e644c4df1ca2648107ecbcb8 |

Decision: accept the integration at its written bounded scope. No
unresolved mathematical or attribution objection remains in these
versions. Publication, future commit bytes and merge authorization are
not certified by this review.

## 1. The actual positive law and signed ratio are kept together

The reference is the original Wilson law multiplied by the positive
auxiliary Pfaffian p_s, s=t+4/V. The physical Pfaffian remains p_(-t).
For each exterior eta, Q_eta is the literal Wilson heatbath and pi_s
is the actual exterior marginal of mu_s. Therefore

$$
d\nu=\pi_s(d\eta)Q_\eta(du),\qquad
w=p_s/E_{Q_\eta}p_s,\qquad
E_\nu(w\mid\eta)=1,\qquad w\,d\nu=d\mu_s.
$$

This gives exactly E(wP)=Z_(-t)/Z_s, with its sign retained, and the
source quotient E(wM)/E(wP) uses the same mass, beta, regulator and
source radius. No normalizer, exterior measure or physical mass is
silently replaced.

The ratio 81 is conditional on one fixed exterior. The weaker global
interval [1/81,81] is not promoted to a global range ratio 81.
The denominator/source tests use the conditional ratio and then the
actual pi_s average. The original Wilson–Majorana orientation, thermal
seam, zeros and fully saturated terms remain in the stated source
comparison; this input's independent proof review is
REVIEW_density_dual.md, not this author reviewing his own theorem.

## 2. The normalized optimization has the correct sign and domain

For a fixed probability Q, the strictly decreasing zero equation

$$
K E_Q(f-u)_+=E_Q(u-f)_+
$$

does give the largest E_Q(vf) over positive normalized v of essential
range ratio at most K. For v in [a,Ka], splitting the signs of f-u
gives an upper bound of zero for E[v(f-u)]. The threshold weight
proportional to 1+(K-1)1_{f>u} attains equality with its own actual
normalization. The proof covers atoms and constants.

Taking f=-P consequently gives E(wP)>=-E_pi_s u_P. Taking
f=M-rP gives E[w(M-rP)]<=E_pi_s u_r. The sufficient denominator
condition is delta_N=-E_pi_s u_P>0, followed by the source condition
E_pi_s u_r<=0. The sign test 81 E_Q P_-<E_Q P_+ is correctly a
conditional sufficient test, not an established expectation estimate.

The final moment clarification is also correct: the polynomial moment
interface yields E_Q(wP)=E_Q p/E_Q p_s once the actual global coefficients
are supplied. It does not turn E_Q(p/p_s) into that ratio, or evaluate
the positive-part and source-maximum integrals defining the optimized
dual. Both the direct signed moment route and the sufficient range-only
route still require the actual exterior average. This distinction is
explicit in the final README, dual and receipt pinned above.

The one-link sigma-field is not the spatial-slice sigma-field.
The final wording explicitly says

$$
(E[P\mid\hbox{spatial slice}])_-=0,
\qquad E[P_-\mid\hbox{spatial slice}]\ \hbox{need not vanish}.
$$

This correction was requested during review and applied to README,
normalized_dual and RECEIPT before the hashes above were pinned.
Thus slice positivity is not incorrectly inserted into the one-link
test or interpreted as the disappearance of the physical negative part.

## 3. Patch, orbit and full source statements have the right scope

The fixed-patch bound uses the inherited negative geometry without
rerunning the old N=432 sign routine. Its all-cap negative-part bound
does not require the patch to remain sign-negative away from the
separately inherited tiny mass interval.

The direct all-site net covers every local gauge choice, including the
global rotation. Its two caps per original link contain all independent
center signs; the proof does not assume that those signs preserve the
Wilson gauge action. Every cap probability is taken under the actual
full conditional of mu_s. Repeated conditional expectation, followed
by a union bound over the finite net, is valid without independence.

For this extension I independently checked the constant-12 refinement,
the direct-cover budget and its N dependence. The separate geometry and
verifier review is REVIEW_gauge_orbit.md. In particular, the direct
factor per volume is

$$
(768/\epsilon^3)
 [31104(1+24\log N)^{3/2}\epsilon^3]^4.
$$

Its logarithm is
log768+4log31104+6log(1+24log N)+9log epsilon. Substitution
epsilon=c/N^2, together with the actual mass cost E_N(t)=O(V), gives
the displayed -18V log N plus logarithmic correction. This is an
analytic thin-neighborhood estimate; the packet does not infer an
entire negative-sector estimate or a thermodynamic theorem from the
N=432 arithmetic.

The canonical source envelope is dominated by p_s before any gauge
coordinate transformation. Thus gauge invariance of its coordinate
maximum is not needed. For the complete physical dictionary the final
notation distinguishes raw mathcal M_T from M_T=mathcal M_T/p_s.
The physical transport/contact multiplier stays explicit; M_T<=1 is
not asserted. The orbit proof supplies a sufficient multiplier from
the actual coefficient map, while the summary can retain the smaller
actual supremum of mathcal M_T/p_s. Both preserve the original radius.

## 4. Global failures are not overstated

The center-conditioned essential-range theorem is separately reviewed
in REVIEW_obstruction.md. Its implication in README is limited to the
lambda=0 signed-loss bound supplied only with the inherited scalar
budget. Neither a wide range nor the negative value of that coarse
certified lower expression disproves the optimized normalized dual or
the actual physical partition's positivity.

The weighted spatial-action tail uses its stated original positive law.
Its remaining low-action contribution is not identified with a tail
under the removed-slice law. The final text correctly says that no new
bound suffices for the requested full ratio or scale-uniform conclusion;
it does not assert that no finite upper bound exists.

All common-witness statements retain t<=3/(25 log N) when that #260
trajectory is invoked. At N=432 the full cap t<=1/2592 lies within this
window. No tuned Ward root or critical trajectory has been identified.

## 5. Independent exact constant check

I executed a new standard-library Fraction calculation on the authorized
CPU. It checks only the new orbit constants; no old positive box or
Pfaffian-sign program is invoked. Its exact reproducible core is:

~~~python
from fractions import Fraction as F

N = 432
V = N**4
epsilon = F(9, 3200000000000000)
A = 13**3
assert F(22, 7)**3 < 32
assert 54*F(22, 7)*F(5, 3)/25 == F(396, 35) < 12
D = 31104*A*epsilon**3
assert 81*12*A*4*(2*epsilon)**3 == D < 1
factor = (F(768)/epsilon**3)*D**4
assert factor < F(1, 10**96)
cost = (12*V*F(1, 2592)+24)/(1-F(1, 2592))
assert cost == F(417942270720, 2591) < 162000000
assert 96*V-81000000 == 3343456668096 > 3300000000000
delta = (8*(N-1)+1)*epsilon
assert 81*12*A*4*(2*delta)**3 < F(1, 10**25)
~~~

The actual command used python3 -I -B with this calculation supplied
on stdin. Exit 0, PASS. The direct two-cap cost was exactly
389191959/256000000000000000000000000000000000000000000.
This independently confirms the stated rounded 3.3e12 decimal exponent
and the weaker tree-cover constant.

## 6. Reviews, scope and integration gate

The distinct theorem reviews are:

- REVIEW_density_dual.md: local density/source/patch theorem and root dual,
  by fu01_obstruction;
- REVIEW_conditional.md: slice split and weighted tail, by this reviewer;
- REVIEW_obstruction.md: global and center-conditioned range, by
  fu01_conditional;
- REVIEW_gauge_orbit.md: direct and tree gauge/center covers, by
  fu01_obstruction, with its contribution overlap disclosed.

I read the saved repository check output. Coordination check passed
with 39 tasks and 21 PR snapshots; all 10 rejection tests passed.
The shared index check explicitly failed as stale, and its regeneration
is deferred because the user forbids changing that index. The receipt
does not present this as a passing merge gate.

A read-only scope check during this review observed HEAD exactly
84406798eefa2d598621201d330361614a3e9d10, empty tracked and staged diffs,
and untracked additions only within fu01_original_measure/.
No existing index, coordination file, score or ownership record had
changed. Root's publication receipt and manifest must verify the final
commit separately. The former external review of 84406798 is not
counted as review of these new bytes.

The packet correctly remains a bounded draft contribution. The actual
signed exterior averages and complete physical source tails are the
next mathematical input; C14 closure and merge eligibility are not
claimed.
