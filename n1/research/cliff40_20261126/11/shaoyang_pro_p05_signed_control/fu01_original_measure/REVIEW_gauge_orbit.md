# Independent review of the original-law gauge-orbit bound

Reviewer: ChatGPT GPT-6 Astra Pro, /root/fu01_obstruction.
Human operator: Guo Shaoyang. This is distinct-agent internal AI analytic
review and an independent exact CPU replay, not external human,
cross-model or formal proof-kernel certification.

The direct site-gauge cover was proposed by /root and developed by
/root/fu01_conditional. I independently derived and checked its cover,
probability normalization, source inequality and constants before reading
the frozen proof. I suggested also including independent center dressings;
that suggestion is disclosed and is not counted as solely independent
review of my own contribution. The author credits separate checks by
/root and /root/fu01_density of the constant-12 refinement and retained
center construction. I separately reviewed the density input in
REVIEW_density_dual.md. My own obstruction.md is not reviewed here.

## Pinned files and decision

| File | SHA-256 |
|---|---|
| gauge_orbit_patch.md | e4bfd4eacb3f052be75782918ac58cf83283246e157a9d1d7943233230092363 |
| verify_gauge_orbit.py | 3b2ec89082e4b54f1ba377ed4012449dfe69f45398a7254829640b1569315bfb |
| density_bounds.md | 3753b909a9b88241db187642592d039b05a64975e2cc3feb88b9756321777b81 |
| verify_density_bounds.py | a2f52aa73b8bfdda1ef4dfdcf446d6cf9b33b5b8dfd0fe2f629d87f3a6a54208 |

Accept equations (2), (3) and (13), with their written scope. No unresolved
mathematical objection was found. These bound the original-law negative
part and complete canonical-source contribution over one thin full gauge
and center orbit. They do not cover the remaining negative sector,
identify a tuned physical root, supply a bound for a different physical
source dictionary, or close C14.

## 1. The original measure and sign are retained

The positive comparator is s=t+4/V with the original Wilson gauge action
and the original boundary conditions. The input density theorem supplies
M<=p_s and Z_s/Z_(-t)<=exp(E_N(t)) on the same beta and mass cap.
Consequently the event-restricted physical source integral divided by
Z_(-t) is bounded by exp(E_N(t))*mu_s(event), without renormalizing the
event or replacing the interacting exterior law.

For periodic site gauges, each adjoint color rotation has determinant
one. The induced Majorana congruence therefore preserves the oriented
Pfaffian; the fixed antiperiodic temporal hopping sign commutes with this
change. Independent fundamental center signs have identical adjoint
links and also preserve every physical fermion matrix entry. Neither
fact makes the original Wilson gauge action invariant under independent
center changes, and the proof does not make that assertion.

The canonical maximum of source coefficients need not be gauge invariant.
The proof applies M<=p_s before estimating the event. It neither rotates
a source coefficient while holding its dictionary fixed nor substitutes
an invariant norm without its cost. The complete physical dictionary
retains its separate kappa_O factor. Exact zero modes and saturated
coefficients are included in the pointwise input inequality.

The statement that the orbit is negative is restricted to a mass where
the inherited original product ball is already certified negative. The
negative-part upper bound remains valid throughout the larger mass cap
without a sign assertion there. I checked the J_N definition directly
in #260 at cdb55837522bedf2bc352cfccf98e98823350bd8: log432<7 and
1/2592<3/175 do put the stated N=432 cap inside its allowed interval.

## 2. Actual conditional density and the two-cap estimate

For kappa<=6 beta, integrate the normalized SU(2) class-angle density
(2/pi)sin^2(theta) on 0<=theta<=(1+kappa)^(-1/2). The inequalities
sin(theta)>=5theta/6 and cos(theta)>=1-theta^2/2 give
Z_hb/e^kappa >=25/[54 pi sqrt(e)]*(1+kappa)^(-3/2).
Thus the author's sharper heatbath coefficient is correct:
54*pi*sqrt(e)/25 <396/35<12.

The density input supplies the actual conditional fermion ratio at most
81, so the true mu_s conditional density is at most
81*12*(1+24 log N)^(3/2) relative to Haar. A fundamental operator-norm
ball of radius rho<=1 has Haar mass at most 2rho^3. The union of the two
opposite caps has mass at most 4rho^3, regardless of overlap. This yields
3888*(1+24 log N)^(3/2)*rho^3 as written.

Uniform full-conditionals suffice for a product-event estimate. For any
one link the product of all other event indicators is measurable with
respect to its full exterior. Conditional expectation removes that
indicator at the uniform cost. Repeating the same argument bounds the
probability by the product of the costs. This argument does not assume
independent links, a Markov approximation, or a product exterior law.

## 3. Direct site-gauge cover

The SU(2) fundamental operator norm equals Euclidean quaternion distance.
A radius-rho ball, rho<=1, contains class angles 0<=theta<=rho.
Integrating sin(theta)>=2theta/pi gives mass at least
8rho^3/(3pi^3)>rho^3/12. The inequality uses pi^3<32 and is valid in the
stated range.

A maximal epsilon/2-separated compact-group set is an epsilon/2-net.
Its disjoint open epsilon/4-balls have mass at least epsilon^3/768, hence
J<=768/epsilon^3. This is an analytic existence/count argument; it does
not pretend to enumerate the net or evaluate a Haar integral numerically.

Approximating the gauge at each endpoint to epsilon/2 moves an original
link by at most epsilon. Therefore a transformed epsilon-ball lies
inside the two fixed balls of radius 2epsilon centered at the two signs
of g_x^(-1) U0_xy g_y. There are J^V site assignments. Counting all V
sites is appropriate: it includes the global rotation rather than
silently removing it. Each product event has 4V original link conditions.
The two center choices occur inside each cap union and require no
additional 2^(4V) multiplier.

Combining this cover with the actual full-conditionals gives
mu_s(O)<=min{1,(768/epsilon^3)^V*[min(1,D_N)]^(4V)},
D_N=31104*(1+24 log N)^(3/2)*epsilon^3. Together with the preceding
same-law source and partition comparison, this proves equation (2).

## 4. Quantitative and scale statements

I independently executed Fraction arithmetic for the cap and cover
constants, before replaying the author's code. At the original N=432
and epsilon=9/3200000000000000, the exact per-volume expression
(768/epsilon^3)*(31104*13^3*epsilon^3)^4 is less than 10^-96.
The original mass comparison has maximum
417942270720/2591<162000000. Since e^2<10, the physical normalization
cost is less than 10^81000000. Thus the unrounded exponent is exactly
3343456668096, strictly greater than 3300000000000.

The all-N estimate is analytic, independently of that arithmetic.
The per-volume logarithm is
log768+4log31104+6log(1+24logN)+9log epsilon_N.
For epsilon_N=c/N^2 this is -18logN+6loglogN+O_c(1).
The mass-comparison exponent is O(V) uniformly on 0<=t<=1/2592.
This proves the displayed thin-neighborhood scaling, with no assertion
that the inherited negative certificate exists at those radii for every
N or that these neighborhoods exhaust the negative sector.

## 5. Tree-gauge cross-check

The appendix's spanning tree has V-1 edges and depth at most 4(N-1).
Successive Haar multiplication gives exact independent transport/free-
coordinate Haar factors. Since p_s and S are gauge invariant, the
transport integration contributes normalized volume one. The remaining
3V+1 coordinates carry the same original density with tree links set to
I; the fermion graph and its modes have not been deleted.

A full site gauge induces a residual root conjugation on all tree-fixed
free links. A center dressing induces its stated path-product sign.
Unitary-product telescoping costs at most [8(N-1)+1]*epsilon. Covering
the residual root group by a delta/2-net enlarges the radius to 2delta.
The conditional-density input still applies to each remaining original
free link, whose fixed exterior may include tree links equal to I.
This verifies the independent weaker exponent 2612057803173.

The negative controls correctly reject omitting the global conjugation
or the remaining center signs. They are geometry controls, not numerical
proofs of a physical Pfaffian sign or of a full-measure probability.

## Independent replay

Executed on the authorized CPU, using only the newly authored verifier:
~~~sh
python3 -I -B /tmp/shaoyang-susy-pro-20261201-p05/n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/fu01_original_measure/verify_gauge_orbit.py
~~~
Exit 0, PASS. Output independently captured as
/tmp/shaoyang-fu01-gauge-orbit-review-results.json.

The replay checks tree counts at N=3,4,6; 324 exact rational compact-link
gauge-covariance checks; 324 center-pushforward checks; and 244 free-link
telescoping checks. Omitting the root rotation fails on all 244 free
links in the control; omitting center signs fails on 60. All arithmetic
and bounds use integers and Fraction, with no floating-point gate.
The e bound used by the script is justified by summing through order
four and bounding the remaining factorial tail by (1/120)/(1-1/6)=1/100.

No inherited sign, N=432 inertia, finite-box positive certificate or
numerical Haar integration was rerun. The scope of the exact checks
matches the written analytic probability proof and its stated limits.
