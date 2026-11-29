# Exact fine factorization and signed Haar error on the original Wilson trajectory

Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro.
Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149),
task `cliff40-15`, original theta-zero Wilson–Majorana B08.3.
Input: [PR 225](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/225),
`478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`.
Input tree: `e19673011b58c934154ebd713d8f0a713e9b9059`.
Independent branch: `work/149-bv-exact-center-20261129`.
Explicit stack base: `work/149-bv-shared-block-20261129`.

**The exact fine hopping remainder is eliminated. A complete signed
gauge-error Gram and its determinant-zero section are proved. The actual
physical signed centers remain unevaluated; no new completion credit is
earned. Reviewed score remains `1011/25 = 40.44`; target 40.45 is open.**

## 1. Exact fine factorization, including retained kernels

The original parameters and physical quadratic readouts remain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad \beta_N=4\log N,
\]

\[
P=\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2,
\qquad\widehat\delta=\widehat c_1\widehat\tau_2-
\widehat c_2\widehat\tau_1,
\qquad\widehat c_2=Z_Nc_2>0.
\]

Both products have two independent original histories. The required ratio
is `P/hat delta`; both hatted quadratic quantities use `(Z_N c_2)^2`.

The exact [fine-factor proof](exact/exact_fine_pfaffian_elimination.md)
starts from the complete slice-one Wilson matrix and proves

\[
\frac{D_{ff}+D_{ff}^{\dagger}}2\succeq
\frac{2591}{2592}I,
\qquad\|D_{ff}\|\le\frac{18145}{2592}.
\]

Every Schur complement obtained by eliminating complete original charge
pairs inherits the Hermitian lower bound. Charge symmetry forces each
next pair block to be scalar. Its scalar pivot, denoted here by `p`, obeys

\[
\boxed{\operatorname{Re}p\ge\frac{2591}{2592},\qquad
|p|\le\frac{329241025}{6715872}<50.}
\]

Thus the exact fine elimination takes `6N^3` pair steps with no hopping
depth. A fraction-free recurrence identifies each scaled Schur entry
with a complementary principal Pfaffian polynomial. The complete
two-, four- and six-fermion source coefficients are the original
bordered Pfaffian polynomials even when the retained vacuum Pfaffian
vanishes. The fine pivot bound is not a lower bound on `hat delta`.

The proof differentiates every fine Pfaffian, Schur term, source row and
gauge weight in order. It retains the cubic source, full connected mass
response and both derivatives of the current-square denominator.

At `N=36` there are `279936` fine pair steps. Dense elimination has
`14624516214239040` upper-triangle updates. A proved spatial-plane
ordering gives the upper count `204984871836480` with a maximum fine
front of `46656` coordinates. These are fine arithmetic counts. They
exclude retained-interface construction, exact bit growth and gauge
integration, and establish no total speedup over direct Ward.

## 2. What the gauge integration actually calculates

The [center-sign and Haar calculation](haar/exact_center_sign_and_local_haar.md)
averages all original independent link-center signs exactly. The complete
fermion Pfaffian and its minors are center invariant; each curvature leaf
carries its plaquette character. After removing the common scalar Wilson
weight, every original separated readout has zero constant and linear
gauge-coupling coefficients:

\[
[\beta^0]\bigl(e^{6\beta N^4}\widehat c_i\bigr)
=[\beta^1]\bigl(e^{6\beta N^4}\widehat c_i\bigr)=0,
\]

with the same equalities for `hat s_i` and `hat tau_i`, `i=1,2`.
The exact order-two coefficient retains the full Pfaffian integral,
with each original clover leaf replaced by

\[
\frac{\operatorname{tr}U_p}{2}\,
\frac{U_p-U_p^{-1}}8
=\frac{U_p^2-U_p^{-2}}{16}.
\]

The remaining global coefficient is not evaluated. The local Haar
integrals that are actually evaluated, in the original color convention,
are

\[
\int dU_p\,
\frac{\operatorname{tr}U_p}{2}F_p^a\operatorname{Ad}(U_p)
=\frac{\operatorname{ad}(T_a)}{24},
\]

\[
\int dU_p\,
\left(\frac{\operatorname{tr}U_p}{2}F_p\right)^a
\left(\frac{\operatorname{tr}U_p}{2}F_p\right)^b
=\frac{\delta_{ab}}{96}.
\]

Here `F_p=(U_p-U_p^-1)/8` is one original leaf and `T_a=-i sigma_a/2`.
All four-spinor local row Grams are also computed exactly: the dressed
`chi`, `S_0`, and `T_0` rows give respectively `3/4`, `3/4`, and `3/8`
times the full four-by-four identity. These local integrals omit the
remaining physical conditioning and hence cannot be promoted to an
integrated endpoint sign. The signed antisymmetric color tensor does
not orient a later mixed contraction. The full `1/beta` cubic breaking
term is retained before using the Ward identity.

## 3. Complete remaining-Haar error, with its signed joint Gram

The [gauge-error theorem](gauge_error/remaining_gauge_cubature.md)
uses exact fine elimination and bounds every remaining gauge-action
order. The complete complementary Pfaffian has quaternion degree at
most twelve in each link; the original separated two-source entries
have degree at most thirteen, and the full breaking-source family at
most sixteen. These are properties of the recombined polynomial at
all retained kernels.

For a gauge Taylor degree `L`, its positive finite gauge weight is

\[
N^{-48N^4}\prod_p
\sum_{k=0}^{L}
\frac{[4\log N(1+\operatorname{tr}U_p/2)]^k}{k!}.
\]

It lies below the original scalar gauge weight. The Pfaffian and all
source coefficients remain signed. Exact positive Haar cubature computes
the entire finite polynomial; its full physical tensor product has not
been executed.

The inherited complete-source upper bound and original current lower
bound are, with their input notation,

\[
M=576N^2 10^{6N^4},\qquad
h=N^{-3}e^{-2200N^4}\beta_N^{-64N^4}\le Z_Nc_2.
\]

For both `P` and `hat delta`, the absolute error divided by the same
original `(Z_N c_2)^2` is at most

\[
\boxed{
24N^4\left(\frac Mh\right)^2
\frac{(2\beta_N)^{L+1}}{(L+1)!}.}
\]

The theorem also retains a signed matrix bound. Its error Gram is the
complete unweighted Haar Gram of the two original two-history kernels,
multiplied by the square of twice the full gauge-tail bound and divided
by `(Z_N c_2)^4`. The off-diagonal has all four signed mixed products.
It reduces to thirteen reusable single-history bilinears: six real
diagonals and seven potentially complex off-diagonals. Their per-link
degree is twenty-six, giving an exact rule with `7*27^2=5103` nodes per
link. These auxiliary Gram entries remain unevaluated; no off-diagonal
sign is guessed from the diagonal bounds.

An explicit uniform choice of `L` makes each normalized error less
than any prescribed `N^-p`. At `N=36,p=2`, exact rational logarithmic
enclosures certify

\[
L=744999841,\qquad\text{error}<\frac1{1296}.
\]

This is certified degree arithmetic, not a calculated center. The
unreduced quadrature would have

\[
22328641713420691296672055254^{\,6718464}
\]

nodes. It is not reported as an executable speedup. The explicit
finite-weight force boundary is kept; the finite Ward sum does not
become a signed-center estimate.

## 4. Determinant exclusion only where the numerator can vanish

The [signed section theorem](signed/ward_zero_section_of_joint_error.md)
uses a supplied complete joint error matrix. At an actual numerator
zero, the determinant interval has the signed conditional shift
from its off-diagonal and a smaller conditional radius. All singular
cases are included. It also gives the exact quadratic interval for
`P/hat delta` when the determinant interval excludes zero.

For an explicitly auxiliary enclosure example, normalized centers
`4/5,-4/5` and error matrix `[[1,3/5],[3/5,1]]` give

\[
\text{unrestricted determinant interval}=[-9/5,1/5],
\qquad
\text{interval at }P=0=[-44/25,-4/5].
\]

These are method data. No original physical center is identified with
them. A physical bracket still needs opposite integrated endpoint
signs exceeding their errors, and determinant exclusion on the whole
intervening possible-zero set. The alternative remains the original
regular small-ratio criterion.

## 5. Verification, attribution and immutable inputs

The primary replay comprises

\[
4+5+5+4=18
\]

exact method groups: fine elimination; center-sign/local Haar;
remaining gauge error and Gram; signed section and ratio. Internal
assertions, source hashing and reviewer replays are not additional
scientific groups. The complete gate is

```sh
python -I -B verify_packet.py --replay
```

| Result | Author | Distinct internal AI analytic review |
|---|---|---|
| Exact fine factorization | `/root/exact_fine_38` | [Signed-lane review](signed/review_exact_fine_elimination.md) |
| Center signs and local Haar | `/root/signed_haar_38` | [Fine-lane review](exact/review_haar.md) |
| Remaining Haar error and signed Gram | `/root` | [Haar-lane review](haar/review_remaining_gauge_cubature.md) |
| Exact determinant section and ratio | `/root/signed_orientation_38` | [Root review](reviews/review_signed_enclosure.md) |

The separate [acceptance audit](acceptance/whole_packet_acceptance_review.md)
is by `/root/acceptance_38`, a distinct internal AI reviewer. These
reviews are not external human refereeing or formal verification.

All imported copies are bound to the PR225 tree in
[input_provenance.json](input_provenance.json). In particular the fine
norm and original source support come from
`b08_bv_shared_block_20261129/blocking/separated_support_and_fine_locality.md`,
Git blob `17665bc303ef656f24964238e270826f1ee7e990`; the full signed
pairing and reality convention come from
`b08_bv_shared_block_20261129/signed/shared_signed_current_error.md`,
Git blob `6e238d85bd702f0555638bedcc2fd5fdfad800ec`. Both paths are under
`n1/research/cliff40_20261126/15/` at the exact input commit.

## 6. Acceptance and remaining physical work

No original physical numerator center, determinant margin at a tuned
mass, or admissible trajectory family is constructed. The outstanding
criterion remains

\[
\boxed{
g_N^2=\frac1{\log N},\qquad
\widehat\delta_N(m_N)\ne0,\qquad
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.}
\]

The new error bounds control an evaluation procedure; they do not
bound the physical ratio without its evaluated signed centers. The
next missing calculation is those complete centers and the signed
Gram at the same admissible masses, with a uniform family argument.
One finite method check cannot supply that tail statement.

The ledger and rubric remain unchanged. Direct Ward PR224 on
`work/149-force-current-20261129` remains independent; only its
identifying metadata is read. All prior packets, including PR166,
are preserved. No global finite QME closure, unique root or simple
root condition is added. New completion credit: zero.
