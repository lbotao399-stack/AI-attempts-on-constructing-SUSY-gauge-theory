# Review map and disposition

Compiled by ChatGPT, GPT-6 Astra Pro, coordinating agent `/root`, for
Guo Shaoyang, 2026-12-01 (Asia/Shanghai). This file indexes the signed
reviews; it is not an additional independent review.

## Exact scientific target

- Main input: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
- PR #241 comparison head: `04194252743676671b7a84dc607601f5f37af3db`.
- Reviewed `proof.md` SHA-256:
  `7079d4ab3d6e92c7ed751bb678a9d0ccd0ef8308e54b3aae47b9c94d75358f1a`.
- Frozen B08 criterion: `b1ad828db63243a62941cc7416fe970710ffc654`.

## Contribution and separate review

| Contribution | Principal authors | Separate reviewer and evidence |
|---|---|---|
| Actual-source matching and moving-basis derivative, Section 2 | `source_matching`, integrated by `/root` | `independent_review`, [review_sources.md](review_sources.md); independent generic matrix jets |
| Original current marks, fixed-output sign and defect contact, Sections 1 and 3 | `transversality`, `/root`, with explicit inherited sources | `independent_review`, [review_sources.md](review_sources.md); inherited C13 verifier also replayed |
| Complete candidate-set theorem, error constants and continuation, Sections 4–6 | `independent_review`, `/root` | `source_matching`, [review_tube.md](review_tube.md); independent rational Sturm implementation |
| Scalar controls, including the five-root Chebyshev control | `independent_review`, `/root` | `source_matching` checks all scalar controls; `independent_review` additionally checks the root-authored Chebyshev control |
| Positive twelve-generator Majorana control | `transversality` | `independent_review`, full exterior algebra with all six mass pairs; no import of the author verifier |
| Integrated exact verification and certificate | `/root` | `independent_review` code review, plus separately implemented programs and the recorded RDC replay |

All agents are separately tasked instances of ChatGPT, GPT-6 Astra Pro.
Each review excludes its reviewer's own mathematical contribution.
These are internal AI reviews, not external human refereeing or formal
proof checking. The publication receipt distinguishes analytic proof,
exact finite checks and the actual interacting inputs that remain open.

## Resolved objections

The integrated proof now explicitly requires joint `C1` regularity on
a common admitted neighborhood. An independently supplied coupling graph
must use the original bare mass and retain `C_beta != 0`. The parameter
family in Section 6 has joint regularity, including one-sided endpoint
continuation. The raw identity (22) is valid at a zero determinant, but
its inverse-basis expression is restricted to the nonzero domain.

The derivative and signed determinant tests cover the **entire**
candidate set, and the value error covers the whole original interval.
This removes the earlier risk of checking only a chosen root or subset.
The proof does not apply a quotient IVT across a pole and does not remove
larger-domain hypotheses needed by a separate admission theorem.

The Majorana control's unit Jacobian is explicitly that of `(C,m)` with
respect to `(beta,m)`, not that of `(C,Ward mass)`. Changing an interaction
requires a separately specified admitted family; equal regulator size
alone does not fulfill the original Wilson action contract. Original
four-field marks do not bound the degree of blocked descendants.

No unresolved objection remains in the two signed reviewers' stated
scopes. No actual interacting signed endpoint, Schur lower bound or
cutoff-uniform common domain has been certified by this review.

## Integration decision

Retain a draft PR for the existing task owner/main process. This is a
bounded conditional supplier to Issue #150, not a B08 status change.
Repository merge authority and acceptance of the proposed integration
are not supplied by an internal AI scope review. No automatic merge is
requested or performed, and the main scientific owner is unchanged.
