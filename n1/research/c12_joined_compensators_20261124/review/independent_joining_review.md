# Independent review of the joining and exact-label calculations

**24 November 2026. Human operator: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT, GPT-6 Astra Pro, literature-audit subagent.**

Issue 46; continuing Issue 27. Scientific input:
`4afe352b91ec4deee2944fc347680fc0d9c4bc6d`.
This reviewer did not author the label-algebra, fermionic-joining, or
correlated-Gaussian notes reviewed below. This is a separate AI proof
review, not a human referee report or a formal proof-assistant certificate.

The reviewer **did** author
[analytic_good_damping.md](../labels/analytic_good_damping.md).
That lemma is explicitly excluded from this independent review. Its
separate reviewer and verdict appear in
[good_damping_review.md](good_damping_review.md).
This reviewer also proposed the soft bad-weight majorants used in the
corollaries of section 6 of
[connected_cumulants.md](../boson/connected_cumulants.md), including
their complete coarse-coefficient version. Those corollaries are
excluded from this review's independent acceptance; their independent
review is assigned to the spectral-research subagent. The all-order
Gaussian theorem reviewed here precedes and does not rely on those
corollaries.

## 1. Exact labels: accepted in the stated fixed-integrand scope

Reviewed [exact_soft_labels.md](../labels/exact_soft_labels.md) and its
verifier against the inherited analytic soft-partition theorem.

The binary sum preserves the original integrand pointwise. For each
fixed label assignment, the good gate is idempotent and the displayed
interaction identity is exact. Its product is valid for the specified
finite list of even interactions. No good weight is divided out, and a
good label does not impose a hard small-field inequality.

The cylinder marginal correctly sums every unused label to one before
taking absolute Taylor-coefficient norms. Its estimate charges
`2^12 e` for each prescribed good cell and the inherited simultaneous
bad-weight factor for each prescribed bad cell. There is no factor
proportional to the number of unrestricted exterior labels. This step
cannot be applied to a summand that still depends on an exterior label.

The exact covariance `5/16-1/4=1/16` in the two-label control correctly
rules out marginal independence inferred solely from conditional
independence. The note does not turn that mathematical control into a
claim about the physical Wilson law.

Independent replay of `verify_soft_labels.py` passed 80 gate identities,
81 cylinder identities, and 108 exterior first-derivative identities.
The exact polynomial identity for every cylinder also proves vanishing
of all higher exterior derivatives. The finite replay checks algebra;
the arbitrary-volume product proof is separate.

## 2. Fermionic joining: accepted with the declared source and support costs

Reviewed
[joint_strong_cumulants.md](../fermion/joint_strong_cumulants.md), its
verifier, and the inherited complete strong-source and coefficient-Gram
arguments.

The left derivative order on an exposed edge has the correct sign:
applying the first derivative at the first replica and the second at
the second replica to their ordered quadratic monomial gives the
positive covariance entry. The replica mean is held fixed. The
minimum-along-path replica matrix is positive semidefinite with diagonal
one, so tensoring coefficient-Gram vectors does not increase their norm.
No replica row-sum factor is needed.

The primary citations were independently retrieved. Theorem III.1,
equation (III.2), of
[Abdesselam--Rivasseau, *Trees, forests and jungles*](https://arxiv.org/pdf/hep-th/9409094)
is the Taylor forest formula used here; Theorem II.1 defines its
minimum-path interpolation. Lemma 8 of
[Salmhofer--Wieczerkowski, *Positivity and convergence in fermionic quantum field theory*](https://arxiv.org/pdf/math-ph/9909002)
gives the unchanged Gram constant under tensoring with a positive
replica matrix, and Theorem 3 provides the associated connected-tree
mechanism. The Majorana/source conventions in the present calculation
come from the repository's explicitly retained Gaussian identity.

The field-radius reserve is correctly spent before the common shifted
Gaussian integration. At fine degree `m`, an ordered list of `d`
derivatives costs

\[
 \frac{m!}{(m-d)!}h^{m-d}
 =d!h^{-d}\binom md h^m
 \le d!h^{-d}(2h)^m.
\]

The edge endpoint sums are therefore accounted for without discarding
source degrees. The factor `48h^2` is the inherited `12h^2` evaluated
at radius `2h`. The exact tree-degree sum is

\[
 \sum_T\prod_i d_i(T)!
 =(n-2)![z^{n-2}](1-z)^{-2n}
 =(n-2)!\binom{3n-3}{n-2}.
\]

Consequently the costs `2304=4*576` and `186624=81*2304` are correct.
Each connecting covariance atom pays its actual background attachment.
Reserving half of its support exponent gives the stated edge-distance
factor. Connected base collars, the additional base-support charges,
and the distinction between a fixed list and a rooted family sum are
explicitly retained.

The review required clarification of the norm inside the real gauge
expectation. The final note fixes the physical real fine links `U`
pointwise, sums the coarse/source/attachment coefficients there, and
does not take a fine-field supremum or fine-link derivatives of the
soft weights before averaging. It also distinguishes this choice from
holding relative principal coordinates fixed. Thus the use of the rare
bad-weight moment has the same fixed-variable meaning as its input.

The exact reference Pfaffian ratio remains visible, and no uniform
bound on it is inferred from the conditional fermion estimate. The
total-cumulance identity retains every partition of the collar labels.
In particular the conditional connected fermion term alone does not
replace the additional gauge covariance, already nonzero for two
collars. The shared-binary-state controls correctly exhibit this issue.

Independent replay of `verify_joint_strong_cumulants.py` passed the
positive, singular, indefinite, and zero-compensator controls. Each
retains twelve Majorana coordinates at each site. The 54,264 exact
tensor classes cover all 16,777,216 original-source subsets, with the
degree counts checked against `binom(24,d)`; they are not advertised as
16,777,216 separately executed polynomial expansions. The singular
control keeps its vanishing scalar and nonzero saturated source
coefficient without inverting the singular physical matrix.

The finite source insertions are directly source-decorated vertices at
zero mean. The final note accurately distinguishes that check from the
fixed-mean shifted-source representation in its analytic theorem. The
tree incidence sums were also replayed for `2<=n<=7`.

## 3. Correlated Gaussian comparison: accepted conditionally on the full envelope

Reviewed
[correlated_collar_bound.md](../boson/correlated_collar_bound.md) and its
exact rational verifier. The inherited signed mass interval, small
coupling restrictions, and coarse-curvature domain are retained. The
auxiliary Gaussian matrices do not redefine the physical Majorana
charge matrix or a field normalization.

The Holder density calculation gives exactly the determinant powers
`-1/(2p)` and `-(p-1)/(2p)`. The cancellation of the linear trace term
uses the zero diagonal blocks of the normalized covariance difference.
Its determinant cost is proportional to the total collar dimension,
not the dimension of the exterior.

For `p=1+alpha/128`, the surviving local quadratic coefficient is

\[
 p\alpha-32(p-1)=\frac{3\alpha}{4}+\frac{\alpha^2}{128}.
\]

The constants `366` and `183` follow respectively from half and one
quarter of the actual 732-dimensional cell. The tail allocation in
equations (11)--(14) is consistent: the initial decay is at least
`3 alpha r^2/16` per assigned bad center, and paying at most
`alpha r^2/16` in collar costs leaves `alpha r^2/8`.

The Neumann-series inverse estimate and block Schur test correctly
give a volume-independent sufficient separation. The two marginal
inverse square roots cost at most 32 together. No cell dimension is
omitted by using block operator norms.

For the two-collar connected bound, differentiating the covariance
density leaves every hard indicator and source factor fixed. The trace
identity gains the stated quadratic factor in the covariance
perturbation. The resulting integration coefficient and Gaussian second
moment produce precisely the displayed connected prefactor. The symbol
`beta_int` has been explicitly separated from the Wilson inverse
coupling, and no inherited coarse-curvature symbol is reused for a
different quantity.

Independent replay of `verify_correlated_collars.py` passed the exact
determinant/precision identities and its Wick-moment controls. The
732-coordinate tensor extension is explicitly identified as a tensor
calculation, and no Grassmann finite-check claim is attached to that
scalar script.

The essential hypothesis is the **pointwise complete source envelope**
in equation (3), for factors depending on their own bosonic collars.
An integrated single-collar first moment does not establish that
hypothesis. Neither a common fermion integration nor an exterior
background dependence may be silently replaced by independent local
factors. The note states these restrictions correctly.

## 4. All-order Gaussian cumulants: accepted on the restricted covariance domain

Reviewed sections 1--5 of
[connected_cumulants.md](../boson/connected_cumulants.md) and its exact
Gaussian/tree verifier independently. The soft-weight corollaries
proposed by this reviewer are excluded as stated above. The factors are explicitly even,
so the finite partition cumulants take values in a commutative even
coefficient algebra.

The covariance domain is appropriately restricted. A partition cuts
the covariance perturbation into principal blocks, preserving its
operator norm bound; convex combinations preserve that bound as well.
The minimum-path interpolation is such a convex combination. Theorem 1
of [Abdesselam's BKAR notes](https://mabdesselam.github.io/BKAR.pdf),
independently retrieved for this review, is stated precisely on the
convex hull of partition vectors. Thus the proof does not need an
unjustified norm bound on the entire cube of independently weakened
covariance entries.

The convergent matrix logarithm fixes the determinant branch, retains
the complete density normalizer, and has no linear trace term. The
source envelope then leaves the quadratic reserve

\[
 \alpha-\frac{32(q+\alpha/256)}{1-q-\alpha/256}
 \ge\frac{95\alpha}{127}\ge\frac{2\alpha}{3}.
\]

Splitting this reserve between the hard event and the remaining
Gaussian integral gives exactly the factor `(96/alpha)^(d/2)` and
the bad-center tail `exp[-alpha r^2 sum_i |B_i|/6]`.
The 732-coordinate substitution gives the displayed constants 366
and 183. The norm majorant is integrable on a neighborhood of the
entire required covariance domain, so source coefficients may be
integrated and differentiated there.

The tree-dependent complex radii are valid also for complex block
perturbations. Their entrywise block-norm majorant is the normalized
adjacency matrix of the tree times `alpha/256`. The two incidence
quadratic forms in the proof bound that scalar matrix between minus
and plus the identity. Acting on the vector of Euclidean block norms
therefore bounds the full complex perturbation by `alpha/256`.
There is no missing factor two or vertex-count loss. The distinct
tree variables are each differentiated once, giving no extra
derivative factorial.

The resulting degree cost is exactly
`prod_i deg_T(i)^(deg_T(i)/2)`. Pairing the factors of each integer
factorial proves `k^(k/2)<=k!`, and the subsequent Prüfer coefficient
count is correct. Each exposed edge retains its actual normalized
covariance block, so the separately proved distance estimate supplies
one decaying factor per tree edge. This remains a fixed-background,
finite-list statement; it does not assert a sum over arbitrary collar
families or intrinsic analytic support of the covariance marginals.

Independent replay of `verify_connected_cumulants.py` passed. The
three complete 732-coordinate collars have third cumulant
`183/17179869184`; the three tree integrals are each
`61/17179869184`. Coordinate-category identities were checked against
independent Wick enumeration for one through four coordinates before
the exact 732-coordinate tensor count. Labeled trees of orders two
through six verify the incidence-factorization and degree-count
controls. This scalar replay is correctly separated from the
all-degree source assertion proved analytically.

## 5. Integration scope

Reviewed the packet [README](../README.md) and
[work packet](../work_packet.md) against the accepted results. They
retain the full C12/C13 criteria and identify the complete pointwise
envelope as a physical obligation. Neither asserts an implication
from separately integrated first moments to that envelope.

The README explicitly retains the stronger cost that can arise when
one enlarges a strong collar along a covariance attachment path; the
existing decay is not asserted to absorb that cost. It also keeps the
reference Pfaffian ratio, changing gauge density, intrinsic analytic
supports, spatial family sums, and scale accumulation open. This is
the correct scope for the bounded results reviewed here.

## 6. Physical conclusion of this review

The reviewed results repair the exact label algebra and provide
conditional, fully sourced joining bounds. They preserve scalar
coefficients, odd original-source coordinates, higher generated degrees,
finite attachments, compact fields, and the original normalization
factors. They do not identify a frozen-law Gaussian cumulant with the
connected logarithm of the complete physical measure.

The remaining physical work includes establishing the actual joint
strong envelope, controlling changes of the normalized gauge density
and reference ratios, and summing the resulting connected supports in
the required analytic rooted norm. Those are theorem hypotheses or
unresolved construction steps, not consequences of the finite controls.
C12 and C13 remain partial; no continuum or mass-gap milestone follows
from this review.
