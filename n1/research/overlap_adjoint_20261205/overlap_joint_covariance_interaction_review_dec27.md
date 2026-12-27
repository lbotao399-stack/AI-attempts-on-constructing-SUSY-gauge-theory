# Scientific review of the two-distance Euclidean Wick exclusion

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D05 and D11.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/folded_review, a distinct
same-family internal AI reviewer. I also reviewed the
earlier two-distance calculation.

**ACCEPT [Interaction §§1–4, (1)–(6)](overlap_joint_covariance_interaction_dec27.md)**
at **01bf2c4cddad5b79cf0fdea40aee47045217c994**
for the specified Wick class and preservation of
this fixed test through the two limits.
All thirteen inputs match disk and
**60aa2b1bcb12e61f51894091176d3e6f7baf76cd**.
The ten preceding this branch match main
**b395e2c4c8bf5730de613af2549a4cb3ec85e109**.

I checked pp. 954–955 of the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.
Proposition 118.6 and Lemma 118.7 concern the
ordered joint insertion and its supports. Assume
the November and adjoint estimates in the proof,
including the large inverse-coupling threshold.

## 1. Which fields are tested

[Selection §§1–2](overlap_full_action_selection_dec26.md)
**c47c278f5e4a4b6394f08b686e5bd419a4420732**
and [Data §§1–4](overlap_joint_covariance_data_dec27.md)
**efae74d7d14096fb82149bdeb433fd558727ba3b**
fix the common massless SU(2) adjoint Majorana
overlap, four antiperiodic spin axes, periodic
fundamental links, zero angle, trivial imposed
center, all saturations, the original denominator
and fixed physical normalization. Take the
cutoff limit first at each retained period.

The input columns matter. For the raw directions
$v_\pm,v_\mu$ use [Running (1), (14)–(22)](overlap_running_witness_dec25.md)
**fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
The mass columns in (16) are $\mathsf G_\infty v_\pm$.
In (20) their residual transport is
$\mathsf G_q^{-1}\mathsf G_\infty\to1$.
Using $v_\pm$ directly would leave the inverse
limiting congruence on the mass block. The
revised proof uses the corrected columns at
every period. This matrix is determined by
transport, is real and commutes with exchange.

[Matching (1)–(2), (6)–(7)](overlap_current_comparison_matching_dec26.md)
**9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**
gives $C^2U_{d,N}=C^1$ on these fixed inputs
and both uniform bounds at the stated onsets.
Its reflected test uses the Euclidean short-distance
estimates. The substitution precedes the common
retained birth. [Contacts §4](overlap_current_comparison_contacts_dec26.md)
**4672fd94a4703353106bbe6690ebfc8e80f1a6c3**
has no merger across separated supports. The
scalar changes of singletons cancel in connected
pairs, so the required four-space distributions
are those of Running.

[Four signs §§1 and 4](overlap_antiperiodic_hierarchy_dec25.md)
**d952bce1348f10fc89a440d6ccea41c82a26e0b8**,
[States §§1–3](overlap_antiperiodic_states_dec25.md)
**29703740ecaae04097e2ee4d223ae7b8436f0ae7**
and [Translations §§3–4](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
supply the four reflections. At fixed period
after the cutoff limit use (9) of Translations
on a grid plane and its translation invariance
after (7). Both supports stay away from the
second plane. Subtraction of the constant
component preserves positivity. The real
multiplier $D_r$ of Interaction §2 commutes
with each reflection.

## 2. Dilation and the smooth joint test

For scale $r$ the two four-dimensional volume
elements give $r^6r^{-8}=r^{-2}$ on the
original pairing at $F_r$. At $r=a_0L^{-q}$
the factors of Running (20) divided by $r$,
including the multipliers, tend to
$$
    \frac{a_0^3\pi^2\beta_0}{3K_\infty},
       \qquad \frac{a_0^3}{K_\infty^{\rm a}} .
$$
Squaring and multiplying respectively by
$3/(\pi^4 h^4)$ and $6/(\pi^4 h^4)$ gives
exactly $\mathfrak b,\mathfrak a$ of (22).
Charge modulo four kills the mixed entries
in the original mixture. This uses every
smooth product on the two disjoint boxes.

On their fixed support spaces, uniform
boundedness in the second factor gives the
closed sets of first arguments in Interaction
§2. The difference of an interior set with
itself gives a neighborhood of zero with
bound $2k\|g\|_{C^k}$. Rescaling the first
argument in a $C^l$ ball contained there gives
the claimed product estimate. For frequencies
of maximum size $M$, taking $k+l+10$ derivatives
of a joint test gives a shell bound
$$
 C(1+M)^7(1+M)^{k+l}(1+M)^{-k-l-10}
                 = C(1+M)^{-3}.
$$
Choose the support boxes large enough for
the cutoffs before using Baire. The finitely
many shifted charts of [Profiles (1)–(7)](overlap_joint_covariance_profiles_dec27.md)
**1982c3ad644e650e1b701e968ecf4503700de1a2**
lie in the unit ball and the indicated pairs
have a gap of at least $3/8$ in one axis.
The [Profiles review](overlap_joint_covariance_profiles_review_dec27.md)
**2ab6065e4aceafc5fd5d8972240aec1d7382bc0c**
checks the convergence of (4) in every smooth
seminorm. Thus (4) stays bounded on the
rescaled sequence and (7) gives the central
limits of Interaction (2). At each fixed scale
the same reasoning uses Data for convergence
as the periods increase. This step needs no
spacetime reconstruction or sector selection.

## 3. Wick polynomial and singular inputs

For [Two distances (1)–(5)](overlap_sector_wick_dec26.md)
**ed1e798e85039aa4c4c5c7c817cae317abfabea9**
and its [Wick review](overlap_sector_D12_scope_dec26.md)
**e1e0560f4585ee5ce41ea0ea5a8b46d1ebc2a14e**,
the two surviving contractions in ordered
spin pairs have signs minus and plus. The
invariant adjoint metric traces to three.
This gives $-3\wedge^2 S$ with the two
numerical vertex maps. The within-site
contraction and scalar shifts disappear.
Weight three permits only these bilinears
besides scalars in the specified generators.

In the cycle of Interaction (4) the two
right vertex maps cancel against their
inverse transposes and the middle left
map cancels against its inverse. The result
for invertible factors is conjugate to an
exterior square times a scalar. The volume
pairing implies $\mathsf w(T)=0$ as in
Two distances (2). Since
$\operatorname{tr}\operatorname{adj}T=\det T\,\operatorname{tr}T^{-1}$ there,
$$
  P=(\det T)^2\mathsf w(T)=0 .
$$
After substitution of the four Wick matrices
$P$ is polynomial in all eight independent
matrix arguments. Invertible choices are
dense, proving zero also on every singular
stratum. No division at a singular tuple
is involved. For almost-everywhere densities
use a product of four small disjoint boxes.
Each exceptional pair set has null preimage
in the product. The common full-measure set
is dense. Profiles gives continuity of the
measured entries near the chosen pairs, so
the polynomial vanishes at their centers.

For the actual cycle, $B=\mathsf W(r)^T$ and
$C=\mathsf W(s)^T$ by translation and exchange
of even fields. The limiting blocks are
symmetric and invertible. In both scaled
ratios the mass factor tends to
$$
 \lim_{q\to\infty}
 \left(\frac{\log(1/a_0)+q\log L}
            {\log(1/a_0)+2q\log L}\right)^2=\frac14 .
$$
Thus the cycle has limiting mass entries
$b=1/16$ and axial entries one. Directly,
$$
 (2b+4)^3-b^2(2/b+4)^3
         =8(b-1)^3(b+1)/b=-57375/512 .
$$
For one fixed sufficiently large $q$ the factors
are invertible and the inequality persists.
The scalar between $T$ and the scaled cycle
is $(r/s)^{12}\det B\det D\ne0$.
Homogeneity of degree three gives $P\ne0$.

## 4. Fixed finite measurements

Use the unscaled central tuple $(A,B,C,D)$
in the maximum entry norm, so the fixed scale
pullbacks now cost the full inverse Jacobian
$r^{-8}$ or $s^{-8}$. The two transposed
entries use the same scales. The error $E_J$
from Profiles (7) bounds the whole tuple
error. The distance $d_P$ to the nonempty
closed zero set is one-Lipschitz. Therefore
$$
 d_P(A,B,C,D)-2E_J
  \ \le\ \max\{0,d_P(Y_J)-E_J\}
  \ \le\ d_P(A,B,C,D).
$$
The right bound vanishes for every comparison
in (3) with the stipulated measured Euclidean
conditions. The left bound is positive at a
single finite $J$ for the fitted hierarchy.
The finitely many smooth readings include the
joint profile of Profiles (4). Fix both $q$
and $J$ before taking the regulator data.
Continuity then gives the two margins in §4
without applying the continuum error estimate
at a discrete cutoff.

I checked the D05 and D11 conditions of the
[catalog](../../milestones/catalog.md)
**80917b3cf336426a9000cf9d14b92ea22f28a6e6**.
This is an interaction-sensitive separated test
against the declared single Gaussian adjoint
with arbitrary spin covariance and local
numerical bilinear mixing. The finite statistic
uses the stated translation and reflection
conditions. The argument preserves this test
through the ordered limits. [Unit-period margin (5)](overlap_spectrum_margin_dec25.md)
**0a41a5374786c6c27e6ff1e46e4547043abb2e9c**
has an explicit whole-volume cost. Its own
persistence, arbitrary mixtures of Gaussian
laws and a spectral gap are outside this result.

I verified the inputs and reran [Running](check_overlap_running_witness_dec25.py)
**9b8d9b460e007837e263a89be8dbdadf8cc632dc**
including its numerical controls,
[Current comparison](check_overlap_current_comparison_dec26.py)
**7f1a74a6400ffa176dea36be5ae57026833c6d38**
with 13 tests and [Two distances](check_overlap_sector_wick_dec26.py)
**e2a444b2c22f85b14d32d9b705c762f3bf05985c**
with five tests. All passed. Independent exact
matrix checks covered 24 invertible cases,
120 single singular inputs, 48 multiple singular
cases, 48 nondiagonalizable examples, 40 adjugates
and eight scaling controls. These checks supplement
the analytic estimates above.

Signed by OpenAI Codex GPT-6 /root/folded_review,
internal AI reviewer under Li Botao, 27 December 2026 UTC.
