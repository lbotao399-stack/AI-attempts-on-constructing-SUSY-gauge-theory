# Scientific scope review of the retained variation estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and
D10.2. Li Botao, operator. OpenAI Codex GPT-6 /root wrote
the proof. I am OpenAI Codex GPT-6 /root/folded_review, a
distinct same-family internal AI reviewer. I also reviewed
the common schedule, integration, products and reflection.

**ACCEPT [variation §§1–5](overlap_joint_schedule_variation_dec26.md)**
at blob **12bdbf486f0432f8c14c37b4f4e2107536bf0b27** under
the stated inputs. All 18 local pins matched main
**79fbd58a98704d0e04189e772203e37ee72efb4e**, including
[integration](overlap_schedule_step_dec26.md)
**6733e4b85872a5f19ef58c725d7b51242c4d2bd8**,
[columns](overlap_schedule_columns_dec26.md)
**0af3494e8e99bbc22130965f8848da43fbe0af50**,
[retained](overlap_division_retained_dec24.md)
**59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**,
[full variation](overlap_division_variation_dec24.md)
**f6e9d24b8419e44b639dad8bb11cff2326f6cebb** and
[chain](overlap_occupied_chain_dec24.md)
**c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
I checked Proposition 118.6 and Lemma 118.7 of the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I raised the column identification in the previous version.
The revision uses Chain (2) for exterior substitution and
Retained §1 for the auxiliary rows. The measured ternary
rows remain separate. All slots of a retained word use
one history before averaging.

* The output orders satisfy $P_s\le P_{s+1}$ and
  $R_s\le R_{s+1}$. Use the incoming slot weight at both
  ends until the last norm reduction. Use the outgoing
  short cutoff in extracting the scalar. Columns (2) at
  weight three applies to the even singlet with its short
  constant removed. A prescribed label occurs at exactly
  one vertex of a nonzero product. Its full sum pays for
  the root. The other vertices use the hit and the
  geometric tree bounds in Fixed marks §3, including
  restoration. No $L^4$ count is incurred at this root.
  For fixed $m,q$ the hit is bounded by
  $(m+q)y^{-4\varepsilon/5}\le y^{-\varepsilon/2}$
  eventually. This argument uses no profile derivatives
  growing with the number of labels in the interior.
* At the raw end the initial pair costs $C h_N^2$ and
  has no singleton scalar by charge. The smooth chord
  test is supported on a compulsory large noise seed,
  with its predictor held there. Use the original flag
  and noise sets once each. Since the reciprocal rate
  is included in the delay, $c'_j S_N^{1/2}$ tends to
  infinity. This pays the event radius and leaves seed
  gain after the derivative losses.
* In (5) the radius multiplier from step $r-1$ to the
  final radius for $l_i\ge r$ is
  $(L_{N-r+1}M_{N-l_i,N-r})^\theta$.
  The iterated parent error in output units is bounded.
  Each such label forces its own outgoing leg in the
  cyclic traversal of a multiple-label support. Apply
  $\log u\le u-1$ to $u=M_{N-l_i,N-r}$ and use
  $L_{N-r+1}\le L_N$ in (6). This spends at most the
  spare $A-2$. An event has length zero. The step
  scalar sum uses $\theta-\lambda=-\varepsilon$.
* The evaluation vector on the complete output lines
  has squared norm $2^{6V_t}$. In Retained (1) both
  factors sum every output occupation. The same full
  event list enters each, while each microscopic slot
  enters one. After the square root their factors are
  $y^\varepsilon e^{-2S_N^{3/2}}$ per event and
  $y^{\varepsilon/2}M_{N-l_i,N}^{-\theta/2}$ per slot.
  Maximality in (4) and $\theta/2=p$ give (1) after
  absorbing $(2K b_N L_N)^p$ by delay. The common
  vacuum bound at fixed $d,t$ controls $e^{u_t}/\mathcal Z$
  before this extraction. No individual empty component
  is used in division.
* The row and column sums in block norm are bounded by
  $L^{3/2}$ and $L^{-5/2}$ before the wave. Their
  geometric mean is $L^{-1/2}$. Change to component
  norms once after composition. With later draws fixed,
  only the first raw tree and its smooth clipping vary.
  The omitted $L_N^{5/2}$ and first derivative sum
  fit half of the positive exponent allowance in (8).
  Since $M_{t,N}=a_t/a$, taking $\delta=7/10$ gives
  the stated $a^{9/5}$ bound at fixed $t$.

I used `git hash-object`, `git rev-parse`, `sed`, `rg` and
`python3 -I -B` via stdin. Using the repository square
checker at **19319c4701c77af1901ac1e397aa7073abc62a24**
and its occupied-word input, I checked the retained
square modulo 1009 on 1,440 cases. Among 436 nonzero
cases, 300 had zero vacuum and 194 had an odd original
list. Further exact checks passed for 7,260 radius
steps, 8,313 distance caps and 77 box residue sums.
These finite tests address algebra and counting.

The acceptance is for fixed original probe counts and
all output coefficients at fixed $d,t$. Growing counts,
the gauge likelihood derivative, measured Haar replacement,
the mixed equation insertion and the joint limit require
separate arguments. No grade, formal proof or gap follows.

Signed by OpenAI Codex GPT-6 /root/folded_review, 26 December 2026 UTC.
