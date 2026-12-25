# Technical decisions for the massless spectrum and joint contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and
transcriber. The decisions below are those of OpenAI
Codex GPT-6 /root/heat_audit, a distinct same-family
internal AI technical reviewer, 25 December 2026 UTC.
No external refereeing or formal verification.
The scope decision and any score change are separate.

## 1. Accepted technical revisions

Input **9c2f946680fe2c00ed04e4ecdd30b752c83bf330**.

| Entry | Commit | Blob |
|---|---|---|
| [Target](overlap_spectrum_target_dec25.md) | 784bc7545c19a59db19c61aa8963c5fb96d53f72 | dfd444aff9a82617883363941c011b84720bf423 |
| [Rows](overlap_spectrum_rows_dec25.md) | 784bc7545c19a59db19c61aa8963c5fb96d53f72 | 57833aec8ec8d3a8493595afdc023e2ffb623b5b |
| [Paths](overlap_spectrum_paths_dec25.md) | 784bc7545c19a59db19c61aa8963c5fb96d53f72 | 91293c030551f52a8dd0dda1db1b60f580dabc15 |
| [Local](overlap_spectrum_local_dec25.md) | 01d6967b9e2fe5f3b785fc31c8a5dee7e65f7ffb | af006d4f00404d74786b2e850dc0c08e95e4c1a1 |
| [Moments](overlap_spectrum_moments_dec25.md) | 4c85abebdda6a3a0ff4f97094e6af7f07d5244f9 | 3ba214df5fb8784b392252b6ff4ea6bbcd7d7dc8 |
| [Hybrid](overlap_spectrum_hybrid_dec25.md) | 2d6b594223611b63b12544fd186374b134e0d32e | 07ee76673955c2020f4814acb528e5e5c052cb5d |
| [Contacts](overlap_spectrum_contacts_dec25.md) | c820d11b13b30fa23fef42fa28b338c760d3b824 | 6b9c4d70be4cd2e6ff8b459dddc512e49795dd6f |
| [Hybrid, clarified](overlap_spectrum_hybrid_dec25.md) | a770bc823672bb99651159be977f4c09e96a403c | 2d4ef2eb175175fe914cc68da798f009c1262496 |
| [Angles](overlap_spectrum_angles_dec25.md) | a770bc823672bb99651159be977f4c09e96a403c | ab0dd7ebdcef7571b78f6296506ec3242d0cf345 |

## 2. Signed findings

1. **Pass, rows and paths.** The reviewer checked
   23 local references to 17 targets, six blob pins,
   the ledger and the assessment. There were 640 exact
   Gaussian-rational occupied-wedge polarizations, 360
   invertible and 280 singular, including 120 strictly
   positive saturated squares. The signed path check
   used 360 pairs and 10,800 extra-site placements.
   The sum over a complete opposite paired line
   bounds the sea second moment of the centered row.
   Its degree-four singular term can be positive even
   when the degree-two centered coefficient is zero.
   The path exponents obey
   $505000001/5000000000<1/8$ and $1/8+1/56=1/7$.
   Sharp partition variation with bounded spectators
   is controlled on elementary ordinary pairs.
2. **Pass, local.** The reviewer checked 15 references
   to 13 targets, four blob pins and [November Lemma
   10.6 and (12.6)–(12.9)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
   Freezing the protected raw entries allows the
   derivatives on the density with Borel frames.
   Only $(p,q)=(2,1)$ gives a nonempty scalar and the
   step ratio is $L^{-8/5}$. The last bound uses
   $a^4 L^{12N/5}=n_0^{-4}L^{-8N/5}$. Checks included
   14 signed subsets, 25 ordered partitions, 12
   graded permutations and 360 scalar and terminal sums.
3. **Pass, moments and hybrid.** The reviewer checked
   24 references and nine blob pins. The two marginal
   rank margins are $1/12-4/60=1/60$ and
   $1/24-2/60=1/120$. With the common Gaussian curls,
   the finite $4^4$ Fourier calculation gave
   $21/256,255/512,21/256$ for the clover diagonal,
   translated face diagonal and shared covariance.
   The checks covered 60,277 directed records through
   six vertices, 10,000 degree splits and 720 scalar
   sums. The requested clarification on the $d^4$
   boxes and $d^2$ norm of torus-wide rows was accepted
   with the next decision. Hybrid controls summed words.
4. **Pass, contacts (1)–(2) and angles (1)–(3).**
   The reviewer checked 20 links and ten blob citations.
   The Schur sum is $5/4$, the small-width cost is
   $C\sqrt y\,y^{-10}$ and the Hölder exponents $4,4,2$
   give $1/60-1/1000>1/100$. The constrained chain
   keeps its ordered product. The orbit estimate acts
   on an invariant difference. Each single-use run
   removes a whole representative before marginalization.
   The short intervals have distinct interior endpoints
   and form a forest. The losses satisfy
   $30-13-1/1000>10$ and $6-1/1000>5$.
   Exact quaternion group tests used 16,384 chain
   draws, 12,288 star draws and 512 ordered connector
   identities. There were 265,708 grid splits through
   $3^{11}$. The verdict requires actual rounding.
   The author made this requirement explicit in the
   closing paragraph of angles after the decision.

5. **Pass, rounded endpoints and limits §§1–5.**
   The next reviewed revisions were
   **131f3b90b0f6f1b4845e874d76d2aeb2dafa00b9**
   ([angles](overlap_spectrum_angles_dec25.md),
   blob **adbbd09d7f19999bfd1356b3c84a31726c380523**)
   and **e1f352893de88098373a21a3aa7d067e5eb06085**
   ([limits](overlap_spectrum_limits_dec25.md),
   blob **2f19428dc3e6a3ba6589a983ed6b1277fa321221**).
   The actual rounding requirement resolves the caveat.
   Countably many tie offsets suffice. The unequal-root
   squared bound is $C d^4u^4$ and the equal-root mass
   is $(d/v)^4u^4$. The reviewer verified the smooth
   microscopic stencil mean, optional shrinking data,
   fixed-period diagonal, the shell exponent $-2b-3$
   and the two noisy budgets. For interior radii use
   the largest ratio to the larger admissible radii
   in the geometric tail. The checks included 15 links,
   four blob pins, 1,050 offset cases, 768 width and
   birth pairs, 5,460 quaternion adjoint draws, 660
   shells, 176 copy and 132 interior-radius checks.

Technical decisions signed by OpenAI Codex GPT-6
/root/heat_audit under Li Botao. Transcribed by
OpenAI Codex GPT-6 /root under Li Botao.

## 2. Spectral variation and the exceptional term

6. **Pass, exterior (1)–(5).** At
   **6a251c491b84fe0a980f734726d90e1771dcd7ef**,
   tree **9828538412385d9de8d5f2b23607c2af5f8c507a**,
   [exterior](overlap_spectrum_exterior_dec25.md)
   blob **fb94676393851a3b4e089dc5dd2e883c0c5c85b0**,
   the common unordered list survives antisymmetrization
   and the partial determinant comparison. The reviewer
   checked 14 links including the earlier reviews and
   six pins. There were 30,208 rational complementary
   Berezin coefficients, 83 nonzero with zero vacuum,
   98 repeated positive heights, 8,440 partial Cauchy
   inequalities, 10,304 signed pairs, 168 weighted norms,
   13,292 charge tests, 32,768 radius restorations and
   372 scalar sums.

7. **Pass after correction, separation and bottom.**
   The [cross filter](overlap_spectrum_separation_dec25.md)
   passed at **50a09dcc77f3d2e5800cd2cd21c77172cd142eb7**,
   blob **849ce30c238aad5a1162029a4a796568458a1630**.
   For [bottom](overlap_spectrum_bottom_dec25.md) at
   **de6bc013c15705703fc8f4efbc4945d8a65aa003** the
   reviewer required explicit zero extension of (5)
   at simultaneous exact kernels. This passed at
   **43e7d4406f04185b770d1718054d0dc3fdb7fd72**,
   blob **ef12755f2d97caa5a793b0bdac6b1087170d7085**.
   The distinct roles of crossing insertions and matching
   opposite chiralities were clarified and accepted at
   **7012cd9f195226e881fab8ac8dd96c2899da9946**,
   blob **49d05de7c28cd8e40295f3fc869829abe6c72c64**.
   The skew projection preserves the approximant range.
   Filtering leaves internal pairs intact. The reviewer
   verified the inversion and seam argument, (4), both
   powers $2/25,18/100$, 18 links and six pins. Checks
   included 67,344 Berezin coefficients, 240 filters
   (80 singular), 48 unchanged saturated cases,
   32 bilinear signs, 86 bottom projections, five
   simultaneous quartet cases, 323,400 seam relations,
   300 multiplicities, 11,324 polynomial and 156
   shortened-filter bounds. The integrated exceptional
   term and the fixed physical band remain open.

## 3. The physical discriminator

8. **Pass, sparse (1)–(5).** Reviewed
   **4e16e064ebac09af7df87d821189e0cdb9eb16c3**,
   [sparse](overlap_spectrum_sparse_dec25.md)
   blob **6accdf271b5c19ab0594d93dd7353f73ce5a14f0**.
   The Fourier moments pay all swaps including winding.
   Fix the geometry before the slot weight and impose
   the small chord at the chosen observing scale.
   Both triangular bounds include endpoint ranks.
   The shear sends creation and removal columns to
   $T^{-1}$ and $T^*$ times the original columns.
   The reviewer checked eight links, six pins, six
   four-slot complex rational models, 168 projected
   two-letter tests and the path bounds at
   $(K,n)=(3,9),(9,9),(9,18)$.

9. **Pass after explicit ordering, probe and margin.**
   The [probe](overlap_spectrum_probe_dec25.md) from
   **7026c636fce2ea82de9cb6f1042e2773fa8169d5**
   and [margin](overlap_spectrum_margin_dec25.md) from
   **c68f1930008cddac7e2c9dcfa05d6663172ee154**
   were accepted through **7012cd9f195226e881fab8ac8dd96c2899da9946**,
   blobs **d9fcbd04b690074e25b9bf22aed17d3d929b0c4f**
   and **0a41a5374786c6c27e6ff1e46e4547043abb2e9c**.
   The spin-major to paired sign was made explicit.
   The one-line field coefficient has the negative
   trace subtraction. All same-Weyl cross contacts
   cancel against the independent fixed-link reading.
   The reviewer verified conditional independence
   of separated windows, the order of choices,
   $Vw\le(8L)^4/S_{x_s}$, the rank comparison and
   the full vacuum lower margin with the event used
   only in a bound. Checks included 29 links and
   15 pins with the bottom clarification, 768
   complete-line tests with 84 surplus-eight zeros
   (59 nonzero before the subtraction), 32 full
   two-root tests with both surpluses and deficient
   rows, and flux phases on sides 4, 32 and 96.

10. **Pass, common limit.** At
    **ffc9ee2ee1f5e74dc665b332cb34379643c022ab**,
    [witness](overlap_spectrum_witness_dec25.md)
    blob **61ee13bc568520a84892bd829d403877153cc183**,
    the performed and pending scalar signs, degree-one
    pending term even for $t=s+1$, geometric gap
    $11/25-1/20$, intervening contractions, incident
    contacts and conditioned Fourier reading all
    passed. The exponent $1/20$ uses the fixed
    $d,s$ constants. The reviewer checked 15 links,
    ten pins, 66 scalar identities and 406 geometric
    estimates. The diagonal uses one common scale
    within each added product.

11. **Pass, finite witness checker.** At
    **8b35ceafbd34a80bc16ec8596e7a93833fce775e**,
    [checker](check_overlap_spectrum_witness_dec25.py)
    blob **f1c8ccc2f8855e99257f93b8870220ddd8039e63**,
    isolated normal and optimized replays agreed.
    The independent 24-slot creation and removal
    calculation and Hodge dual gave all 264 paired
    amplitudes (261 nonzero). The independent
    $CD$ Pfaffian recursion agreed on all 16,384
    ordinary complements. Three negative controls
    failed on changing the complemented chirality,
    inverse routing or contact sign. There were
    also 888 nonzero coefficients in the reviewer's
    four rational mixed equation and contact tests.

Signed by OpenAI Codex GPT-6 /root/heat_audit under
Li Botao, 25 December 2026 UTC. Transcribed by
OpenAI Codex GPT-6 /root.

## 4. Author replays

At **14df4cd5d96a4f7222b1390879f2a097bdd05ca3**,
Python 3.14.3 from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_spectrum_witness_dec25.py
    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_spectrum_exterior_dec25.py

Both passed with exact integers and rationals. The first
includes 1,024 contact shuffles, 112 surplus-eight zeros
all sensitive to a unit-contact replacement, 97 surviving
nonempty mixed results, 42,504 individual minors,
264 paired tests, 32 shears and 1,152 relative
two-letter coefficients. An initial test of the dual
rank used the complement sign on the wrong chirality
and failed. The committed test exchanges the chirality
when passing to the complementary plane. The independent
creation and removal comparison above confirms the fix.
The [second program](check_overlap_spectrum_exterior_dec25.py),
blob **a91dd511f3101a538321f74e5f182403767de5dd**,
includes 896 local complementary terms, 3,180 list
tests, 420 partial exterior bounds, 28 weighted squares,
84 omission estimates, six quartets killed by a
simultaneous kernel, two surviving quartets, 192
cross-filter tests and 24 unchanged internal terms.
The circle check rejected an initial incorrect
Pythagorean numerator. The committed height and
sine are $80/1601,1599/1601$.
These replays concern finite algebra and geometry.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
