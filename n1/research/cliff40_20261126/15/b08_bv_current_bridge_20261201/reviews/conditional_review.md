# Distinct review of the complete conditional response comparison

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
AI reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

**Bounded mathematical review: pass.** I reviewed the complete argument
and replayed its exact verifier. This is a distinct internal AI review,
not external human refereeing or a formal proof-system certificate.
The author is `/root/conditional_witness`. My review requested the direct
Green-row/left-inverse formulation in place of the earlier column
wording; the frozen proof incorporates that correction. I authored the
sibling numerator calculation and proposed part of the determinant
calculation. Neither is being independently reviewed here.

## Immutable reviewed files

Paths below are relative to `../conditional/`.

| File | SHA256 |
| --- | --- |
| `complete_two_core_mean_comparison.md` | `9baf10b8a229044d7f6aa45ab8e43955bbc081fb9e35feb66afebd8a00a5b2ae` |
| `verify_complete_two_core_mean_comparison.py` | `8de3c937b7c9a696bacf252e64139edc0e762049c30817bda71825342c9e8b2c` |
| `two_core_mean_comparison_receipt.json` | `c841f408ec99b5e8fd0a26c6baf6f215ea34f210c730245482968a94637ab44d` |

The original current input is commit
`890995fbbfb84c8b839ad648dcfa45799e28498f`.
The two-core theorem is read at immutable PR207 commit
`375d6163f41b28920b69e719b300b5aaa38eb3a5`, Git blob
`63446f29454936385f010d68bbb2b9ef06da32a7`.

## Whole-argument review

1. The conditional density is exactly the conditional density of the
   cited positive two-core replacement law. At fixed exterior, its
   exterior Pfaffian cancels from the normalized single-core law; it
   remains in the exterior marginal. Every incident link, both temporal
   faces, the full original Wilson diagonal and complete Pfaffian are
   retained. The replacement-law error is inherited, not set to zero.

2. At the identity exterior, simultaneous conjugation of all core links
   preserves the entire conditional density. The gauge-invariant
   current row leaves a single adjoint color index on each exterior
   face entry. The sum of the four displayed adjoint rotations is the
   zero matrix. Applying this exact symmetry to every face entry and
   every spinor output proves the zero conditional mean. The argument
   applies to the complete temporal clover before its exact canonical
   derivative representation, so it does not omit an electric contact.

3. The proposed witness is an allowed original gauge field for every
   admitted period divisible by three. I checked the four-leaf clover
   calculation, the vanishing marked temporal clovers and the two
   nonzero spatial Fourier coefficients. Commutation with the third
   color generator identifies entries of the full inverse at this
   field. It does not remove the other colors from the Pfaffian or the
   conditional integration domain. The full four-spinor source matrix
   remains present.

4. If both complete face responses vanished, the row equation and
   invertibility of the exterior Wilson matrix would force its exterior
   row to vanish. Zero extension through the other removed core then
   gives a finite-support full Green row on the infinite temporal line.
   At either nonzero source frequency, division on the left by the
   nonzero source coefficient and invertible Clifford matrix yields a
   Laurent-polynomial left inverse of the full four-spinor symbol.
   The determinant printed in equation (9) has two nonzero extreme
   coefficients and is not a Laurent unit. Determinant multiplicativity
   excludes that left inverse. The original temporal seam is handled
   by the invertible sign change on the open lifted interval.

5. At positive mass, the full inverse is continuous on the compact
   link domain. The exact conditional density is continuous and
   strictly positive. A nonzero response at one actual field therefore
   proves a strictly positive integrated second moment. This analytic
   support argument, rather than a numerical integral, proves equation
   (10). The conditional first moment remains exactly zero by symmetry.

6. The original exterior inverse is fixed under the conditioning.
   Its least singular value is the reciprocal of the full exterior
   Wilson norm, and accretivity gives the reciprocal-mass upper bound.
   These prove equation (11) for the complete Hilbert–Schmidt norm.
   The text correctly distinguishes that positive norm from the
   ordered cross-end sewing in the physical two-core theorem.

7. At each fixed admitted cutoff, continuity of both integrals and
   strict positivity of the second moment give exterior neighborhoods
   where their ratio is arbitrarily small. Those open neighborhoods
   have positive measure under the positive exterior marginal. This
   excludes a positive uniform conditional lower comparison even
   almost everywhere. It supplies no estimate for the neighborhoods'
   total weight, and therefore excludes no unconditional integrated
   comparison or actual endpoint sign.

## Read-only replay and scope

Command actually run from the repository root:

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/conditional/verify_complete_two_core_mean_comparison.py
```

Exit status zero; all three primary groups passed. Standard output is
byte-identical to the saved receipt, and the three hashes above match
the frozen files. Besides the full covariance and clover identities,
the verifier solves the actual free color-three Green-row equation
inside the admitted period-36 witness, with all four spinor outputs,
both source frequencies and both exterior faces. It verifies the exact
row equation and a strictly positive rational full face norm. It does
not integrate either the conditional or the original interacting Haar
law; the other two color blocks remain in the analytic physical law.

The result identifies a precise obstruction to one proposed conversion
of positive second-moment estimates into the separately averaged source
responses. It does not establish a current-relative residual bound,
an actual signed endpoint, or an admissible small-ratio mass sequence.
Completion credit is zero. The reviewed score remains `1011/25`.
