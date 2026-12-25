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
