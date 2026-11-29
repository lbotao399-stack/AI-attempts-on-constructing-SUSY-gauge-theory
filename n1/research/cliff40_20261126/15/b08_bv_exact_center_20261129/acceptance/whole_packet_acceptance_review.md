# Independent acceptance review of the exact fine-block continuation

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_38`.
Human operator: Li Botao. Issue 149; task `cliff40-15`.
Scientific input: PR 225, `478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`,
tree `e19673011b58c934154ebd713d8f0a713e9b9059`.

**Decision: the stated bounded mathematical results pass; no unfinished
mass-tuning acceptance leaf is discharged. New completion credit is zero.**
The machine-readable decision binds the final inspected files. This is a
separate internal AI acceptance audit, not external human refereeing or a
formal proof certificate. The reviewer authored none of the four scientific
modules.

## 1. Unchanged original criterion

The copied original Map 1.5.0 acceptance has Git blob
`1628fa0e681cff975e6491bd3547c0bd7790a360`; the original mass prescription
has Git blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`. Their bytes in
`inputs/` are checked against the pinned PR 225 tree. A separate fresh
GitHub read confirms that the input commit has the declared tree and sole
parent `e0af6b5b5d20183686d12ec51de5a99071bc8364`.

The physical requirement remains an actual admissible family satisfying

\[
\beta_N=4\log N,\qquad g_N^2=\frac1{\log N},\qquad
|m_N|\le\frac1{2592},\qquad
\widehat\delta_N(m_N)\ne0,
\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{1}
\]

Every original regulator and finite-cutoff quantifier remains. The
determinant exclusion and residual control must hold at the same original
bare mass and prescribed coupling. The common normalization is
`(Z_N c_2)^2`, the original separation is `t=N/3`, and the original
antiperiodic time condition, both thermal arcs, complete source family and
Pfaffian orientation remain.

An actual sign bracket with determinant exclusion on its possible-zero
set is sufficient. A direct controlled-residual construction or another
complete admissible existence argument is also allowed. An exact root,
uniqueness, a nonzero numerator slope, a global finite quantum master
action, and a full first-period quadrature are not added requirements.
A fixed-field value, a generic coupling argument, a local Haar moment or
one finite method fixture is not an actual trajectory witness.

## 2. Exact fine factorization and retained kernels

The fine proof starts with the original one-slice Wilson matrix and its
uniform accretivity. For any collection of complete charge pairs, inserting
the full vector `(-D_ee^-1 D_er x,x)` into that original quadratic form gives
the Schur accretivity identity, including its additional nonnegative norm.
This argument uses no normality assumption. The charge relation survives
the complete-pair Schur step. Its two-by-two diagonal block must therefore
be a scalar multiple of the identity. Every fine pair pivot obeys

\[
\operatorname{Re}p\ge\frac{2591}{2592},\qquad
|p|\le\frac{329241025}{6715872}<50.
\tag{2}
\]

The upper bound follows by applying the exact inverse-accretivity identity
before taking its principal block and inverting. It is independent of
the number and order of eliminated pairs. Thus there are exactly
`6N^3` fine pair steps and no fine hopping-depth remainder.

The fraction-free Pfaffian recurrence is a complementary-principal-
Pfaffian identity. The unscaled Schur matrix is still a quotient; the
proof correctly does not assert otherwise. The complete ordered source
coefficient is the full bordered Pfaffian, divided only by the original
charge orientation. After multiplying the fine factor back in, all
artificial fine denominators cancel. No retained vacuum Pfaffian is
divided out. Two-, four- and six-source coefficients therefore continue
polynomially through retained kernel strata.

The mass and ordered link derivatives retain the fine Pfaffian derivative,
both differentiated cross blocks, the retained exponent, every differentiated
source row and the original gauge weight. The complete normalized response
includes the vacuum subtraction and both current-square contacts. The
point-split cubic term remains. Zero fine-fermion source rows do not make
the clover coefficients independent of fine gauge links.

At `N=36`, the displayed dense fine count is `14624516214239040` updated
upper-triangle entries; the spatial-plane ordering bounds that count by
`204984871836480`, with maximum fine front `46656`. These are arithmetic
counts for fine factorization only. They omit the retained interface,
retained source evaluation, integer bit growth and gauge integration.
Both direct Ward and BV can reuse the same fine work. No physical speedup
is established.

Equation (2) excludes a fine pivot zero. It does not exclude a zero of
the physical response determinant in (1).

## 3. Signed center averaging and actual local integrations

Independent link-center multiplication leaves the entire adjoint Wilson
matrix and its Pfaffian polynomials unchanged. A pair of separated clover
leaves supplies its two boundary characters. The exact average over all
link signs retains those characters and the complete original gauge weight.
Its surface form has signed factors because the plaquette traces can have
either sign; it is not a positive mixed-source comparison.

The two leaves have disjoint link support on the original cut. A nonempty
set of at most four distinct elementary plaquettes cannot have zero
boundary: the four edges of one face would require four different other
faces. This proves the zero constant and linear gauge-coupling coefficients
of all six scalar-removed original readouts. In the quadratic coefficient,
the two ordered plaquette choices cancel the Taylor factor `1/2!`, giving
the exact leaf insertion

\[
x_pF_p=\frac{U_p^2-U_p^{-2}}{16}.
\tag{3}
\]

The remaining coefficient is still a full Wilson Pfaffian/source integral.
It is not evaluated by writing (3). Consequently the scalar-removed
numerator and determinant vanish through order three, but their
order-four signs are not determined.

The local Haar calculation is genuinely evaluated, with the original
generator and clover normalization:

\[
\int x_pF_p^a\operatorname{Ad}(U_p)\,dU_p
=\frac{\operatorname{ad}(T_a)}{24},\qquad
\int(x_pF_p)^a(x_pF_p)^b\,dU_p=\frac{\delta_{ab}}{96}.
\tag{4}
\]

The first tensor is antisymmetric and does not orient an unspecified
contraction with two distinct color data. The local four-spinor row Gram
constants likewise concern a bare local Haar integral; they contain no
full thermal Pfaffian weighting. Neither local calculation is promoted to
an original signed center.

The complete breaking insertion has an explicit cubic coefficient
`g^2/4=1/beta`. The proof correctly avoids assigning the same Taylor
order separately to all of its terms. Its analytic cancellation is invoked
only after the complete original Haar/Berezin Ward relation, with every
contact retained. That Ward relation is an identity, not a signed-center
estimate.

## 4. Remaining gauge error and the signed joint Gram

The per-link degree argument uses the rank-six original edge bilinear.
Its seventh Grassmann power vanishes, giving quaternion degree at most
twelve for each complete Pfaffian minor. The disjoint original clover
sources raise the six-readout bound to thirteen. Recombining the exact
color contractions and keeping the cubic breaking term gives degree
sixteen for the complete breaking-source family. The bounds apply to
the full polynomial, including retained kernels, rather than to its
individual rational fine factors.

The positive Taylor product is a finite evaluation of the original pure
gauge weight with all remaining orders enclosed. Positivity is used for
that scalar weight only; the physical Pfaffian and sources remain signed.
The Hopf-coordinate cubature integrates every link polynomial at the
declared degree. The full tensor count is explicit and enormous. No
original physical cubature was executed.

With the same inherited `M` and `h` as in the original source bound,
the two complete-current-normalized errors are bounded by

\[
24N^4\left(\frac Mh\right)^2
\frac{(2\beta_N)^{L+1}}{(L+1)!}.
\tag{5}
\]

The displayed degree ceiling makes (5) strictly less than `N^-p` on
the whole original mass cap at the exact prescribed coupling. At
`N=36,p=2` the exact rational logarithm enclosure gives

\[
L+1=744999842,\qquad L=744999841,
\qquad\text{normalized error}<\frac1{1296}.
\tag{6}
\]

Equation (6) is certified degree arithmetic, not an executed physical
sum. The proof retains the exact original denominator. Its raw-center
version cancels that same positive normalization; using a finite current
denominator would require propagating the additional normalization error.

The error-Gram derivation is valid with the full complex source
polynomials. The two-history gauge-weight difference is nonnegative;
its total mass and pointwise value are both at most twice the one-history
relative tail. Cauchy–Schwarz therefore gives the displayed squared
factor four times the complete real Haar Gram divided by
`(Z_N c_2)^4`. The signed off-diagonal survives. Its explicit expansion
requires six real diagonal bilinears and seven potentially complex
off-diagonal bilinears after reuse. Degree twenty-six gives

\[
7\cdot27^2=5103
\tag{7}
\]

positive nodes per link for these auxiliary bilinears. None of these
thirteen full-lattice bilinears has been evaluated. The same-history
gauge variables occur only in this derived auxiliary norm; the two
physical histories in each target and four in its square remain.

The finite gauge polynomial has a nonzero force boundary term. The
proof differentiates and retains that highest-degree term explicitly,
along with all source and cubic contacts. It does not use the original
exponential force identity for a truncated weight without its remainder.

## 5. Determinant exclusion on a possible numerator-zero set

The separate section calculation starts from a supplied positive-
semidefinite joint error matrix, with the full scalar prefactor already
included. Completing the determinant of that matrix minus the error
outer product gives the exact shifted determinant interval at `P=0`.
Its shift retains the signed off-diagonal; its radius retains the Gram
determinant. The rank-one, zero-first-diagonal and boundary cases are
handled without an invalid division by zero.

The correlated quotient interval follows from the exact support of
the linear functional with coefficients `(1,-mathfrak m)`. Under the
stated determinant-center exclusion its image is a compact interval,
with the displayed quadratic endpoints. The supplied arithmetic
examples are auxiliary data and are labeled accordingly.

Actual opposite numerator-center signs, errors below those signs, and
this determinant exclusion throughout the intervening possible-zero set
would give an admissible root at that coupling. Data on a finite mass
grid need their own variation enclosure. A trajectory-valid family of
such certificates, or the original controlled-residual alternative,
would satisfy (1). None of those physical hypotheses has been verified
by this packet. The previously proved Wronskian/common-zero geometry is
imported rather than counted again.

## 6. Independent review and verification scope

The four modules have distinct scientific reviewers:

| Module author | Scientific reviewer | Accepted scope |
|---|---|---|
| `/root/exact_fine_38` | `/root/signed_orientation_38` | Exact fine factorization and polynomial source continuation |
| `/root/signed_haar_38` | `/root/exact_fine_38` | Exact center-sign identity and local Haar tensors |
| `/root` | `/root/signed_haar_38` | Complete Haar error, signed error Gram and contacts |
| `/root/signed_orientation_38` | `/root` | Conditional joint section and ratio calculation |

This acceptance reviewer independently read the four proofs and those
reviews, checked the calculations above, and replayed all four primary
checkers. The primary method-group count is exactly

\[
4+5+5+4=18.
\tag{8}
\]

The full outputs under `acceptance/` are byte-identical to the author
receipts. Fine, Haar and signed receipts respectively contain `24067`,
`6259` and `198` internal scientific assertions; these counts are not
additional groups. Provenance checks, independent review replays, the
packet gate and GitHub consistency checks remain separate from (8).
Finite fixture timing and finite-period checks are not used as
asymptotic evidence or physical cost measurements.

One fine-proof prose count was corrected during the distinct scientific
review: `2k` source borders require `2k` source matching edges. The
displayed mass-degree bound was already correct. The final frozen proof
contains the correction. No unresolved scientific correction was found
in the final stated bounded claims.

## 7. Frozen handoff and packet gate

The final README, SHA256
`10d983a2604d7169dca7314f5f3a51afe5980d5ec69456d27a7c19ba75634713`,
accurately distinguishes the exact factorization, evaluated local Haar
tensors, uniform gauge-error theorem and conditional section calculation
from the unevaluated physical centers. Its work counts and gigantic
quadrature count are expressly limited to arithmetic descriptions. Its
eighteen method groups exclude replay and provenance counts. The precise
inherited fine-locality and signed-pairing source paths and blobs are named.

I independently checked all fifteen imported copies in
`input_provenance.json` against the exact input tree. They represent twelve
distinct Git blobs; repeated copies are not additional evidence suppliers.
The original rubric and mass prescription copies are among them.

The final `verify_packet.py` was inspected, with SHA256
`8b62b30e514f9aafb4c304814251ff539bd327127e2236b400d2cbdc24cf0099`.
It checks the complete packet file set, original-source identities,
acceptance bindings and distinct analytic-review bindings. Its replay mode
executes the declared read-only primary checkers and checks the frozen
bytes again afterward. These are provenance and finite-calculation gates,
not a physical gauge-integration or mathematical acceptance oracle.
The generated manifest and actual publication receipts are deliberately
not included in this decision's self-referential hash list. They are
created and checked after this audit is frozen.

## 8. Application of the unchanged rubric

| Original leaf | Weight | Decision |
|---|---:|---|
| B08.3.1 | `1/100` | Previously complete; unchanged |
| B08.3.2 | `1/100` | Previously complete; unchanged |
| B08.3.3 | `4/100` | No actual negative physical endpoint or complete alternative existence proof |
| B08.3.4 | `4/100` | No actual positive physical endpoint or complete alternative existence proof |
| B08.3.5 | `8/100` | No common admissible tuned family or sufficient original controlled residual |
| B08.3.6 | `2/100` | Previously credited complete-current supplier; no duplicate award |

Exact fine elimination removes one evaluation obstruction. Exact local
Haar integration and arbitrarily small certified gauge errors improve
the method. They do not establish the missing actual integrated center
and determinant margin at a common mass, or the required limit (1).
The unchanged rubric does not award partial-leaf credit for these
bounded results. Therefore

\[
\boxed{\Delta\mathrm{score}=0,\qquad
\mathrm{score}=\frac{1011}{25}=40.44.}
\tag{9}
\]

The requested `40.45` is not reached. This decision leaves the ledger,
acceptance criteria, earlier proof packets and independent direct Ward
lane unchanged. Exact publication preservation and tested-head GitHub
validation are a separate later audit and are not preclaimed here.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_38`.
