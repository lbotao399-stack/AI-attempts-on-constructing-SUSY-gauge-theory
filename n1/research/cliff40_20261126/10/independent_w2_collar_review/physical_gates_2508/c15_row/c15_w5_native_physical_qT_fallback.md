# C15 real large-angle fallback K on the original physical intercell row

Same original N6→2 physical temporal row e=((1,0,0,0),axis0),
other fine links I, fixed native V with actual two positive spatial
V=T=iσ1 at coarse a=(0,0,0,0), b=(3,0,0,0) and all other V=I,
z=log2, as c15_w5_native_k_two_strict_rows.md
a900d426199c490b010ae252f0ef9e4eccdebf2c4ee4208a2779ad233cebfba7.
Actual Patch.lean 1ba0ee683120d9355e9501b8139a31e8b8b752b8
51–88 (L3,J4,R21 roll weights), 102–185 (strict frame/cutoffs,
fallback eligibility, Best and bond priors), Block.lean
b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51,53–79,123–133
at original October 3456e5e75cf8d4cd558955a5c7638fba2d68f464.
Literal fixed native R=21, n=43^4, frame_cut=1/(512n²),
predictor_cut=1/2, axial_factor=12nR+1 (proved actual finite Branches).
No strict minimizer, shifted mass, or contrast surrogate at q=T.

**True fallback at EVERY site on this original input.** Set U_e=T
(quarter-turn in SU2 torus). Each of the 16 actual centered boxes
contains an internal plaquette with chord sqrt2 from the real defect
(the positive periodic cover has side43>6). If usesMin held, a
particular centered frame for its fixed route order would make every
actual internal nearest-neighbor link have chord <frame_cut by the
literal via predicate tested at adjacent points. Multiplication round
that same plaquette would give chord <4 frame_cut, contradiction.
Thus all boxes use the AXIAL fallback here, not a tentative optimizer.
Every original frame tag is eligible: axialCost≤8n by counting at
most 4n internal labels with chord≤2, whereas the true right hand
side contains (12nR+1)(2R+1) times at least one sqrt2 plaquette
chord. So the native independent per-site fallback prior is exactly
uniform on its 43^4×24 actual root/axis-order tags. There is no
restriction to a hand-picked subset.

**Exact state compression and all bond factors.** A centered axial
frame value at original roll x is T raised to the signed count of
the selected temporal fine link along its root-to-x path minus
root-to-center count. On the actual torus, temporal path count is
difference of floor((t−2)/6) times the exact condition that all
three spatial residues match. For an actual axis order, spatial
axes earlier than time read their path end residue, others read
the true starting residue. Split the orders by this subset (its
exact number is |B|! (3−|B|)!) and count the root coordinates.
At q=T one may reduce exponents modulo four exactly. This gives
**30 distinct full roll signatures at each site**, with exact
multiplicity total 43^4×24; the previously non-quarter angle
required 58 states and is not substituted. Native J4 roll weights
are products of the exact four-fold centered one-dimensional
coefficients (1,4,10,16,19,16,10,4,1); denominator W0=81^4.

Every actual oriented positive coarse label, every one of the
30² state pairs, uses its true connector (endpoint frames and
original length-three path). Sum its roll mass N0,N1,N2,N3 by
exponent of T modulo four. The true quaternion mean in integer
units is (X,Y)=(N0−N2,N1−N3). Test the exact usesBest with
4(X²+Y²)>W0². In this case the native predictor is the normalized
mean and its true factor at fixed V is 2^r, r=X/sqrt(X²+Y²)
for V=I or Y/sqrt(...) for V=T. In the other case sum
the actual old connector states with their original native
bond probability: E 2^r=1+N_plus/W0−N_minus/(2W0).
No bond factor may be borrowed from a neighboring physical
angle. Across 64×900 genuine state pairs the proof counts
56,592 Best and **1,008 bond fallback** rows and 2,611 distinct
raw projected keys (including both terminal orientations).
For true K(T)/K(I), divide each nonmarked factor by 2
(its original value at I), and leave each marked factor
undivided (its true value at I is 1). The common Haar noise
normalizer cancels only in this ratio. Both actual positive
labels between coarse neighbors are kept and multiplied,
with the reverse label's real state order transposed.

**Rigorous whole 16-site contraction bound, not a one-edge proxy.**
The result is the average of a nonnegative product over the genuine
independent original frame priors; the pair factors couple them.
For any division of the four geometric axes into two pairs,
each respective plane product factors into four disjoint genuine
4-cycles. Retain all axes as P(x)·Q(x).
Upper: E[P Q]≤sqrt(E[P²]E[Q²]) by true Cauchy–Schwarz on the
complete original prior. Each E[P²],E[Q²] is a product of actual
four-cycle traces with the squared pair factors. Use (0,2)/(1,3).
Lower: choose (2,3) plane group as actual positive reference,
 E[P Q] ≥ (E P) exp(E_{P-tilted} log Q) by Jensen.
The original P-tilted measure exactly factors its four 4-cycles.
The endpoints of every remaining axis-0 or axis-1 factor
are in distinct such planes, so its log expectation uses
the two true tilted one-site marginals (diagonals of
rotated four-cycle traces divided by each plane's full
normalizer). No factor independence is asserted for the
final fully coupled body, and no selected sign samples occur.

Replay uses signed rational sqrt/exp bounds for elementary factors,
dyadic outward nonnegative int64 cycle matrix products with explicit
overflow checks, and rational logarithm lower via rescaled atanh.
Final lower/upper sign/quotient assertions are exact Fraction,
not rounded diagnostic decimals. On the actual fixed original
kernel it proves
     0.4894 < K(U_e=T,V)/K(U_e=I,V) < 0.5152.
The certified outward endpoints before these loose displayed
values are about 0.4894571, 0.5151755. This is a bounded evaluation,
not an exact value of the partition function or a z/1728-precision
K oracle for all strip rows. It nevertheless IDENTIFIES a
genuine physical large-change row with no need of the prior
existential telescope. Body Pf/angles are not approximated by
this noise calculation.

**Strict larger-angle band and why branch intervals matter.**
All 57,600 integer Best discriminators at q=T are nonzero
even abstractly because W0 is odd; the actual minimum separation
in squared normalized mean norm from 1/4 is >0.0047.
For a signed perturbation |t−π/2|≤10^-6 along this same physical
one-link torus, site fallback/eligibility hold as above with
nontrivial actual plaquette chord >1. Every actual connector
word exponent in original, non-reduced signed path counts has
absolute value ≤31 (a centered frame uses two routes
each count ≤7, plus its other frame and length-three connector).
Therefore squared mean changes ≤62 |δt|, so all tested original
Best/fallback predicates stay fixed on this band (the modulo-four
classes are not REUSED as exact equal tags away from quarter-turn).
Every Best predictor then has angular derivative norm ≤62
from mean derivative ≤31 and norm >1/2; raw fallback scores
≤31. The true full positive native K ratio across this band
retains all original labels and obeys
 |log[K(t)/K(π/2)]|≤64·62z |δt| by pointwise factor tilt,
hence 0.488<K(t)/K(I)<0.517 throughout the actual band.
We do not assert global continuity across an original change of
strict branch: Best vs adjusted connector prior may change at
equality, and frame eligibility can also change elsewhere.
The needed future physical angular cut must partition or enclose
those boundaries using their actual interval mass, not interpolate
across them. No signed denominator, sample, GPU, or Git claim.

