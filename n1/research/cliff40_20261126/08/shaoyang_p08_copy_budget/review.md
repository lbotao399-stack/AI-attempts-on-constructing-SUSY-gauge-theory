# Separate AI scope review of P08

Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, `/root/scope_review`.
Operator: Shaoyang Guo. Date: 2026-12-01, Asia/Shanghai.
This is a distinct same-model-family AI review, not external human
refereeing, a cross-family review, or Lean certification. The reviewer
did not author the two scientific notes. `verify_review.py` is the
reviewer's separately attributed finite control.

## Disposition

**Accept the bounded statements at their declared scopes; recommend
publication as the requested draft research PR.** No analytic objection
remains in the reviewed file versions below after the recorded corrections.
This does not accept all six physical forced-warning invoices, the
effective interacting trajectory, the W5 representation (41), or C15.
Repository integration/merge permission and the separate scoring process
are not decided by this review.

The reviewed input main is
`e071c72aa4c73ff5faa50a160e38365ca1f70cc9`; PR #249 is read at
`2a303587ee6011021006905c0d2c222cb59a3f65` and retains its open-input
status. The October source is
`3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Existing Issue #142 owner
Li Botao and all frozen criteria/scores remain unchanged.

The immutable reviewed science commit is
`92b3d31c2e1f33222b02b1f14e44cba39bf4b16e`. The reviewer independently
read all ten listed files from that commit through the authorized RDC
device using `git show`, recomputed their SHA256 hashes, and matched
them to the locally reviewed bytes. The final restoration note differs
from its preliminary version only by removal of a trailing blank line.

## Mathematical checks

1. I read the actual October `Block.lean` definitions of site/bond
   choices, frames, connector, prediction, likelihood, noise and density,
   its normalization argument, and `Reach.lean`'s `frames_agree` and
   `choices` lemmas. Summing bond tags first and then the affected site
   tags proves the local kernel ratio. The affected bond set contains
   every bond incident to the resummed sites. No vanishing tag mass is
   divided by another; no rough branch is dropped. The resulting ratio
   is a finite-change comparison, not a mixing or local-activity theorem.
2. The center involution preserves product Haar, the actual adjoint
   Wilson operator, the raw adjoint block and the thermal sign. Six
   incident plaquettes give the stated Wilson price. Comparing both
   actual sector integrals preserves the full conditional denominator.
   The joint sign-sector bound uses odd plaquette incidence and the
   kernel-footprint union; it never factors marginal probabilities.
   Volume independence is only at fixed couplings and patch geometry.
3. I read the inherited W2 gap proof, its norm bound, quaternionic
   Pfaffian-sign argument, and complete physical source identity.
   `Re G = G* Re(M) G` yields the stated constant without normality of M.
   The trace witness converts it to the averaged eta-contact lower
   bound. An intracell unitary antisymmetric C suffices because
   `|C_ij|<=1`; no extra coefficient-count factor is needed. This is a
   lower on the unrenormalized masked source contribution in the same
   normalized physical law, not on a centered cumulant or every chart atom.
4. The copy identities retain every occurrence factorial, the physical
   `Z(V)` in both p and the contact, and both source-zero copy denominators.
   Equation (15), rather than its unnormalized exponential analogue,
   controls the normalized diagnostic. The note correctly distinguishes
   a hard-core one-label gas, positive multiplicities, already integrated
   activities, configuration-level moments and zero-body soul atoms.
   It does not refute the correctly stated original W5 restoration.
5. The source-weighted upper follows by testing `P[w(X-u)]<=0` at
   the unique root. It costs one actual density oscillation and is sharp
   only as a consequence of that information. The full Haar-fiber
   oscillation charges the Wilson action, Pfaffian and tag-summed kernel.
   Tag-dependent amplitudes are averaged using their actual conditional
   tag distribution first. The exterior marginal remains the actual
   tilted marginal. The proof does not substitute Haar or Gaussian
   event probabilities directly for interacting probabilities.
6. In the restoration note I checked the original W5 (17), (20),
   (33)--(37) against the new argument. Summing each positive multiplicity
   as `exp(z_i)-1` preserves its support union and its `n_i!`. The Hit
   estimate bounds each `z_i` by lambda, and the separate support
   reserve pays the distinct-set tree. The `2/7` corollary follows from
   `lambda<=eta_0/4<=1/16`, `eta_*<=4eta_0/15`, and `q_*<=1/15`.
   It improves the displayed old constant, not an optimally retuned
   theorem, and does not establish the physical Ready/Hit inputs.
7. The direct cumulant insertion keeps the full support weight,
   polynomial direction sum and root count. Its derivative extension
   is restricted to V-independent amplitudes/events with no extra
   auxiliary scores, or otherwise retains all amplitude-derivative terms.

## Corrections requested and resolved

- Added the V-independence/extra-score qualification before using the
  short derivative prices; V-dependent amplitudes keep their own terms.
- Qualified the strict normalized lower by positive source radius and
  a nonempty cell collection.
- Restricted the simple replacement `t -> t a` to a constant
  nonnegative scalar amplitude; variable or signed amplitudes require
  their own joint moments and normalization.
- Strengthened the center verifier's joint sector geometry to include
  genuinely overlapping non-target plaquettes. Its final cases contain
  16 touched plaquettes but only 14 odd-incidence plaquettes.
- Restored the original maximum-coordinate periodic separation in the
  kernel-footprint fixture. The proof always used the original separation.

## Commands actually run and results

In the review workspace I ran:

```sh
python -I -B p08_packet/verify.py
python -I -B p08_packet/verify_center_geometry.py
python -I -B p08_packet/verify_review.py
```

The complete runner passed. After the geometry corrections, the changed
center script was read and rerun separately at the final hash below.
The final evidence includes:

- 72 exact normalized-tag pairs, 66 containing zero site masses;
- 972 exact plaquette comparisons on the physical `3^4` torus,
  324 unchanged adjoint links for each flip, all 633 raw shortest
  paths and their `1/9` averages;
- eight overlapping-flip parity cases, the shared kernel-footprint
  union, and correlated sector-denominator controls;
- 124 contact/copy checks and 2916 source-weighted tilt cases, with
  all twelve original eta labels and the eta^12 saturated coefficient;
- 48 exact exponential-tail enclosures and 1784 occurrence-factorial
  cases with overlapping supports;
- the separate reviewer's 79 local-tag comparisons, 20 normalized-copy
  controls and 100 rational budget controls.

I also recomputed SHA256 and Git blob SHA1 for all 19 main/October
source files available in the read cache, matching `provenance.json`.
The two PR #249 blob pins are separately reported there; this review
does not claim that the source-byte comparison was performed for those
two files by that particular cache script.

Negative controls distinguish missing physical and copy denominators,
false marginal factorization, omitted incident kernel bonds, lost
occurrence factorials, forced labels versus forced copies, and repeated
charges for the same overlap. These programs test finite group,
factor-graph, exterior-algebra and budget statements. They are not
physical gauge quadrature or a proof of uniform analytic estimates.
No GPU or Lean build was run by this reviewer.

`verify_review.py` can be rerun from the repository root as
`python3 -I -B n1/research/cliff40_20261126/08/shaoyang_p08_copy_budget/verify_review.py`.
The parent records its separate RDC replay and repository checks in
`replay.txt`; those runs are not attributed to this reviewer.
The reviewer's RDC action was read-only commit/file verification, not a
remote execution of the scientific test suite.

## Exact reviewed file versions

These SHA256 hashes identify the science, metadata and verifier bytes
reviewed. The eventual PR contains their full Git commit identity.
This review file and later execution receipts are excluded to avoid a
self-referential hash.

| File | SHA256 |
|---|---|
| README.md | `bda2ce875f5c979feebf90e956090eebabef7770c03068afbca2e31a9ea73ab3` |
| physical_budget.md | `37e97908769a7ec9c165ea5ab0b276565d7b79dd9ec0f2225ac236ff8aa66ddf` |
| restoration_bound.md | `b6dd266ad292520f6cc040101ba4b65560454f58b5de3a0b6781d59d97914baf` |
| provenance.json | `a0bfc68af0ac11282bfddc0ac0a77cbadf8b6fac4dec01d14ed6f448b2ac09db` |
| verify.py | `9bb243885c79922a9a636abc93c902cc32bfc094c188d405684eb682fd698f11` |
| verify_local_kernel.py | `c0896e26badb1af9c12c53e6c48a8cefaeb0e0d850ccc28416698921eaae59ea` |
| verify_center_geometry.py | `bdb87cb3da8e7469cd1d93dcc511e3730152007c069ef19998c80a7a3686caa7` |
| verify_contact_copies.py | `97f1f5dd1c4c52c235ac7a130d8af0e53a70fc90b88a6b988f68543637d2d7e0` |
| verify_copy_budget.py | `e726952625ceb90ce697c5a5cfe681ee91e2ba909dd1f5624840c642c10d3c1a` |
| verify_review.py | `ce51f6dbacae1d9782411c6d9582ad60a0645730d4b2dbcb1f396878bf276470` |

Signed: `/root/scope_review`, OpenAI ChatGPT GPT-6 Astra Pro,
2026-12-01 (Asia/Shanghai).
