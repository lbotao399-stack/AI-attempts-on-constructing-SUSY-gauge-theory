# Independent review: actual-source candidate-set theorem and same-N continuation

Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked agent
`source_matching`, under human operator Guo Shaoyang.
Date: 2026-12-01, Asia/Shanghai.

This is internal AI review, not human refereeing or Lean verification.
I independently reviewed the candidate-set theorem written by the other
agents; I did not author its core argument. I contributed the separate
source-matching identities in Section 2, so this review does **not** serve
as their independent acceptance. Those identities receive a different
review in this packet.

## Immutable review targets

- `proof.md`, SHA256
  `7079d4ab3d6e92c7ed751bb678a9d0ccd0ef8308e54b3aae47b9c94d75358f1a`.
- `README.md`, SHA256
  `1de40c8d46aae9962f7ec9f38b63ebdad6487329016d67b2731a8bfc3db6bb4f`.
- `check_tube_independent.py`, SHA256
  `c0b4db759646575b60e15f8e4014b5a289efae56c1b3b1f827eaaffcf0fd8878`.
- Original main input: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

I read the complete integrated proof and README. My independent
mathematical acceptance covers Sections 4–6: Lemma 1, Theorem 2 including
its local-determinant form, the source-error constants in (20)–(21), and
the same-regulator continuation and physical scaling in (23)–(24).
I also checked their claims in the README against those precise limits.

**Verdict: PASS at the stated conditional scope. No unresolved objection
remains in these sections.** The packet proves a sufficient implication
for the actual complete original source amplitudes; it does not establish
the signed physical inputs, B08 completion, or cutoff-uniform admission.

### Final delta review

I checked the revisions after my initial integrated-proof review at
`122e48c1b5536e6db2218fbfa9cc6f056fce8c64b37257326b04ce7b2d933a9b`,
including the intermediate `a273ef6a250d53684e6b4e3862d212104968945bdf71b8be94ba20620370eec8`
and the final proof hash pinned above. The candidate-set theorem and error
constants are unchanged. The added qualifications are correct:

- The actual output coupling is jointly real C1 on the admitted
  neighborhood. A separately supplied graph must itself be C1, use
  the original bare-mass parameter, and retain `C_beta != 0`.
- In (22), the raw determinant equality remains defined at zero
  denominator, but the expression using ell is restricted to the
  nonzero-denominator domain. This is consistent with the local
  determinant form of Theorem 2.
- A family changing the actual interaction requires every member to be
  specified and admitted separately. Keeping the same regulator does
  not automatically preserve the original Wilson action contract.
- Replacing the unqualified phrase "all momenta" by the accurate
  internal-field-mode qualification does not alter the reviewed theorem.

The proof still establishes same-N continuation only, with the original
physical N factor, and no cross-cutoff or all-depth claim. The README and
independent verifier hashes remain unchanged. No new objection arose;
the PASS verdict applies to the final proof hash above.

## 1. Capture, connectedness, uniqueness, and displacement

Set `q0=sigma p0`, `q=sigma p`. The full-interval error in (15) gives
`|q-q0|<=e_P`, so every actual numerator zero lies in the entire set
`T={|q0|<=e_P}`. Strict endpoint margins give `q(a)<0<q(b)`. At every
actual zero, (17) gives

`q' >= q0'-|(q-q0)'| >= d_0-e_1 > 0`.

Lemma 1 is valid: every zero is isolated and crosses upward. An infinite
zero set would accumulate in the compact interval; strict nonzero
endpoint values exclude endpoint accumulation, and a positive derivative
excludes accumulation at an interior zero. Two successive upward
crossings are impossible by continuity. Thus q has exactly one zero.

For each `y in [-e_P,e_P]`, the same argument applies to `q0-y`. Every
zero of this function lies in T and has derivative at least d_0, and its
endpoint signs are strict. Each y therefore has a unique preimage m(y).
IFT gives local inverses, and uniqueness patches them into one increasing
inverse on the full closed level interval. Hence T is one interval,
even though p0 may have negative derivative elsewhere. The inverse has
derivative at most `1/d_0`; since `q0(m0)=0` and `|q0(m*)|<=e_P`,

`|m*-m0| <= e_P/d_0`.

This proves (18) without a global monotonicity assumption. The e_P=0
branch is correctly stated separately. Uniqueness is within the supplied
J; the text expressly avoids extending it to all I when J is smaller.

## 2. The determinant needs conditioning only on T

The raw numerator is continuous on the entire admitted graph even if
the Ward quotient has poles. Therefore the previous proof does not use
continuity of the quotient outside T. On T, (17) gives
`sigma hat_delta>=d_delta>0`, so the unique numerator zero is a genuine
zero of the original quotient. At that point,

`D mathfrak_m = Dp/hat_delta
              >= (d_0-e_1)/|hat_delta| > 0`.

A uniform upper bound D_max on the denominator yields the claimed
positive Schur slope `(d_0-e_1)/D_max`. No denominator derivative is
needed. The sign orientation is correct for either sigma. The reference
determinant comparison after (19) is also correct.

The final text retains all necessary qualifications:

- The value error is required on all J, not just on T.
- T is the entire candidate set, not a chosen component near one root.
- The strong variant uses signed **numerator** endpoint margins.
  Quotient endpoint signs across denominator zeros are insufficient.
- Actual complete sources and the actual output-coupling graph remain
  admitted on the whole original domain.
- Independent larger-domain determinant assumptions belonging to an
  inherited admission theorem remain unchanged.

## 3. Source-error coefficients

The caps in Section 5 apply to both actual and reference data on the
same actual graph. For every determinant product use
`ab-a0b0=(a-a0)b+a0(b-b0)`. The two products in p give exactly
`2(M_tau epsilon_s+M_s epsilon_tau)`, and the analogous calculation for
hat_delta gives its stated error. The four products in Dp give

`2(M_tau epsilon_Ds+M_Ds epsilon_tau
   +M_Dtau epsilon_s+M_s epsilon_Dtau)`.

The uniform-cap specialization is therefore
`4(M0 epsilon1+M1 epsilon0)`. These constants are valid. No derivative
of the c channels is silently needed. Such channels remain required for
the signed value of the denominator. Errors in a different output graph
cannot be substituted without a graph-comparison estimate; both proof
and README state that limitation.

## 4. Same-N continuation and original physical scale

I requested one precision correction in Section 6: a vague differentiable
family is insufficient for the claimed C1 implicit root family unless the
relevant functions have joint C1 dependence. The final reviewed proof now
explicitly requires `mathcal C(beta,m,h)` and `p(beta,m,h)` jointly C1 on
a common neighborhood, with one-sided continuation at h endpoints.
This resolves the issue.

Differentiating the two equations `mathcal C=target`, `p=0` gives

`(C_beta p_m-C_m p_beta) m_*'
 = -(C_beta p_h-C_h p_beta)`.

The denominator is nonzero by the graph and candidate-set hypotheses.
This is exactly (23). Uniqueness patches all local branches; the assumed
common domains and strict margins prevent an unaccounted domain change.
The integrated L/k displacement bound follows directly on the actual
root family. If h merely changes an exact representation and preserves
the same output observable, the full integrated source identity gives
zero root drift. The proof correctly distinguishes this from an actual
interaction change or a change in output coordinate.

Equation (24) retains the original factor N and the signed determinant
price. A small raw numerator alone is not enough. Exact per-regulator
correction sets the Ward residual to zero but supplies no comparison
between regulators or all-depth admission. These limitations are explicit
in the proof and consistent with the README.

I also requested that the complement excluded by the global error be
identified as `J minus T`; the final text now states that explicitly.
No other required correction remains in my review scope.

## 5. Independent exact verification

I wrote the standard-library verifier independently of the theorem
author's code. Its arithmetic uses `fractions.Fraction`, exact Euclidean
polynomial division, and Sturm sequences. It does not use floating-point
root searches or sampled interval claims.

I first executed it locally, then transmitted the exact final script to
the existing authorized RDC device with `python3 -I -B -` and a literal quoted
heredoc. Final RDC PID 25938 finished successfully with PASS. This run
used standard input and created no remote research file. After integration
into this packet, I checked the copied script's SHA256 above and reran

```
python3 -I -B check_tube_independent.py
```

from the packet directory; it again returned PASS. Results:

- 45 rational affine perturbations of `x(1-x^2)`: exact Sturm counts
  establish one root both on J and within the predicted e_P/d_0 bracket.
- 6 determinant-sign/common-scalar variants pass.
- The reference derivative is `-11/16` at both original endpoints,
  although its candidate-set derivative is at least `97/100`.
- `Delta=1-4x^2` has exactly two zeros on J but none in the candidate
  set, where its lower bound is `24/25`; the strong variant still works.
- Non-strict orientation permits three roots.
- Selecting only a favored candidate component misses two roots.
- Local value and derivative error bounds alone permit extra roots:
  `p0=x`, `p=x(1-4x^2)^2` meets those bounds on `|x|<=1/10` but has
  three roots; its required full-J value bound fails.
- The independent T5 control checks the global value bound without
  actual derivative control and finds three roots.
- The stronger T21 control proposed by the coordinating root was
  independently rebuilt by recurrence. The polynomial identity
  `1-T21^2=(1-x^2)U20^2` proves its value bound. Sturm arithmetic finds
  five roots in both `[-1,1]` and `[-1/4,1/4]`, despite actual slope
  `25/4` at the reference root and strict endpoint values `+/-5/4`.
- Different output graphs move the root from epsilon/4 to epsilon/2
  despite zero same-bare-parameter source error.
- The zero-error branch passes separately.

All examples are exact scalar-source/graph fixtures. They evaluate no
Wilson gauge integral and do not establish any interacting signed premise.
The theorem is proved analytically above; finite checks verify its
examples, constants, and failure controls at their stated scope.

**Signed:** ChatGPT, GPT-6 Astra Pro, `source_matching`.
