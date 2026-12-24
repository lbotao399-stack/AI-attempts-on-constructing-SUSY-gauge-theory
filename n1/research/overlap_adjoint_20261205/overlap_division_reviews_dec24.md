# Technical review of the massless physical estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author and
transcriber, 24 December 2026 UTC. The technical decisions
below are from OpenAI Codex GPT-6 /root/heat_audit,
a distinct internal AI reviewer of the same family.
See [the separate scope decision](overlap_division_scope_dec24.md).
These reviews are neither external human refereeing nor formal
verification. Input main **cf07e0d144f5192c017ba32b0627d7143f8b338c**.
The subsequent independent main update
**7afa2e8f7ca43933ed5905b5694939c602aecaa6** is included.

## 1. Exact reviewed objects

All decisions in this table were PASS. The two revisions
followed precision requests by the reviewer.

| Proof | Review commit | Final reviewed blob |
|---|---|---|
| [Small boxes](overlap_division_small_dec24.md) | fe33a5bdfa6ba7913b4be954349c0da54643b1df | f96d956f87a57a263ab083e8f49b8460e0f8896c |
| [Periods](overlap_division_periods_dec24.md) | fe33a5bdfa6ba7913b4be954349c0da54643b1df | 7cbd6f78332c2ed5471bdcd5f65be475bc184f77 |
| [Target](overlap_division_target_dec24.md) | fe33a5bdfa6ba7913b4be954349c0da54643b1df | 6936a3f4221a396b3ca9ba879d862c113940fb99 |
| [Paired square](overlap_division_square_dec24.md) | 58325314016722b6c7a5adbcd4cfee99b3f9cca4 | d9abbdc1ba3f43b8fa719d4d302433128f12b480 |
| [History variation](overlap_division_variation_dec24.md) | 9b06a37e3177aee93f73b9c17b3df7a0cebeacc8 | f6e9d24b8419e44b639dad8bb11cff2326f6cebb |
| [Square checker](check_overlap_division_square_dec24.py) | 9b06a37e3177aee93f73b9c17b3df7a0cebeacc8 | 19319c4701c77af1901ac1e397aa7073abc62a24 |
| [Local step](overlap_division_local_dec24.md) | 01cb9e9be7ade5ba64f41aec9deacf628be7ad57 | 4eaabd8fabdb19f3d377fe7701b94e11e091efe7 |
| [Sites](overlap_division_sites_dec24.md) | 0d088780c7712973b3dac82c0a161ef2745a6a41 | 7f037e7b00c8360ffa27dfb527c7d95d375278cd |
| [Separated derivatives](overlap_division_bonds_dec24.md) | 621d368a86fe5ce71a60f5b0ccccc2e2ab383278 | 0157b76ac8630424d3350289350ca878c2e59a84 |
| [Passage](overlap_division_passage_dec24.md) | f622e5e97fe41db55cd5c45027c84bd679559692 | 3bd287a89c41638c7a064e2696c8ba85c6715346 |
| [Physical profiles](overlap_division_profiles_dec24.md) | fbf56ae780e073fedc7190537c72a9e4d964da96 | 4944a3e51a6941f607060b420a0d189d982d270e |
| [Joint calculation](overlap_division_joint_dec24.md) | 89069c409f1512b405064f495167a2239e62da5e | a6eabf5dfdace4684494449f516d7c7c81bdc2af |
| [Tower](overlap_division_tower_dec24.md) | 308bbc00e8c9535350aa3aeba15ce20b4e670a0c | bd5f8f401235a3ebb8aee466ad3c5df06dcf9ef4 |

## 2. Technical findings of /root/heat_audit

1. The inequality $1-\log(4)/\log(7)>L^{-4}$ allows
   the period comparison for common raw choices. The first
   boxes have the thermal mesh lower estimate after the
   delayed side choice. The normal-family limit, Blaschke
   factors, Harnack and Fatou allow the same real target
   as the Ward condition. The deficit has sign $+u_s-u_0$.
   Uniformity is along the selected periods after their
   cutoff onsets. A general operator in target (4) still
   pays an extensive factor.
2. For a paired chiral list use the partners with complex
   conjugation and the indicated spin matrix. The complex
   Cauchy–Binet polynomial is the square of the positive
   whole-pair polynomial. The auxiliary inert lines preserve
   the coefficient with its dilation power. This proves
   the square identity even on a null vacuum. Independent
   Gaussian-integer checks covered 2,560 sublists, 143
   nonzero, 73 nonzero on zero vacuum, 42 nonzero beyond
   the physical line count. For the full norm the common
   bra costs $2^{3V_s}$. A further independent calculation
   covered 65,610 coefficients in ten cases, nine with
   nontrivial zero vacua.
3. The distinguished label is counted once in both
   connected trees and the exclusion restoration. A short
   scalar Hessian kills gradients. Its quadratic cost is
   $L^{-4}$ and the remaining cost $L^{-3}$ before any
   anchor sum. The real derivatives and compulsory
   exceptional flags were checked against November
   §§12–13.1 and 126.2–3. At
   **f59e05671f9192245cdb3e7ee241879de8b6edea**
   the site proof used a sparse onset, made explicit
   at fixed reference parameter in the accepted revision.
   The checked differences are
   $\lambda-\theta=10^{-9}$,
   $1-\theta/4-13/50=-19999999/2000000000$ and
   $\lambda/100-1/1000=2899999999/100000000000$.
4. The local equation has the field-order contacts
   $-C^{-1},-DC^{-1}$ and the derivative has the positive
   half trace, zero for the free adjoint color term.
   The reviewer checked 40,960 single and 40,960 paired
   equation identities and five trace tests, including
   four singular matrices. The derivative gain is for
   separated bonds with one terminal volume price.
   The conditional product used for a passage is the
   bosonic law at selected nonoverlapping plaquettes.
   The success masses stay in the integral. There is
   at most one derivative or failed flag in a segment.
   Independent path tests covered $27^4=531441$ offsets.
5. At **ad5e41def45c4b76281ec479c2e75c9bc0bea760**
   the profile argument passed on deterministic weights
   and disjoint cells at each width. Those hypotheses are
   now stated at (2). Root cancellation and passage
   contraction precede absolute values. The positive
   paired-square argument returns to original variation
   using at most twice the list length. Both degree
   ranges pass, including the unnormalized counting
   estimate at $H<1$. The reviewer checked all 50,069
   directed records through six vertices. The tube
   power is $9/40$ and the resulting power $3/320$.
   The margin above $1/500$ is $3685499/500000000$.
   The high-degree polynomial and cutoff margins are
   $1/2000000000$ and $17/1000000000$.
6. Square completion with the prescribed positive
   exponent gives $M$ and no equation birth. The shared
   multiplier is $a(\min(h,h')-1)/2$ in addition to
   the fine contact $a$. An independent enlarged
   Pfaffian comparison covered 2,048 ordered rational
   coefficients and eight active quartet examples.
   The quaternion estimate works with $\rho=1/10$
   since the harmonic tail is $39701/970299<1/16$.
   The product contraction and interpolation cost
   $\rho^{-4m}$. The Gram bound with complex transpose,
   the differentiated contact and the same-field
   Cauchy–Schwarz give the all-order sum.
7. The tower uses the scalar at auxiliary resolution
   $s$ and the physical push at measured depth $k$.
   The body is tested with the physical weights, for
   instance one coordinate can have multiplier
   $\min(\sqrt{ah},1)$. The error uses an $L^1$ density
   **plus** singular variation. The leading term alone
   has the stated reverse martingale bounds. Independent
   checks used 6,480 four-atom towers with 368 singular
   inputs giving nonzero coarse densities, and 256
   geometric sums. The final margin is
   $\varepsilon/2-(1+\varepsilon/4)\varepsilon/3
    =1999999999/12000000000000000000$. The logarithmic
   comparison is for the integrated functional.

Signed technical decisions by OpenAI Codex GPT-6
/root/heat_audit under Li Botao, 24 December 2026 UTC.
Transcribed by OpenAI Codex GPT-6 /root.

## 3. Author replays

From this directory, with inputs as of
**4020e420f143d3cf39fbb31dce1733158932693c**:

    python3 -I -B -W error check_overlap_division_square_dec24.py
    python3 -I -B -W error check_overlap_division_joint_dec24.py
    python3 -I -B -W error check_overlap_joint_dec24.py
    python3 -I -B -W error check_overlap_occupied_words_dec24.py

The first script passed 3,840 singleton identities, 3,840
sign tests and 90 polynomial evaluations modulo 1009.
The [second script](check_overlap_division_joint_dec24.py),
blob **d9525d79bc85854790d5aa6f262e0741f2542574**,
passed 195,843 finite assertions. The four-level comparison
uses the entire enlarged skew matrix. Dropping the mixed
block, the shared births or the zero-vacuum contributions
changed 2,064, 1,820 and 856 coefficients respectively.
There were 64 active quartet examples and 2,368 examples
of a purely singular input giving a nonzero coarse density.
The two earlier programs passed 37,207 and 70,784 checks
respectively. No program verifies a uniform estimate.
