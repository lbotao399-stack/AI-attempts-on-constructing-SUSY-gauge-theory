# Separate AI review: complete Pfaffian repair for coarse misalignment

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/b08_direct_ward`.
This is a separately attributed AI review, not external human refereeing,
not formal verification, and not acceptance of B08.

## Reviewed versions and decision

| File | SHA-256 |
|---|---|
| `bad_alignment_pfaffian_repair.md` | `0676dad1d46df04cf704e4b43d442f13cc870050e11a1679f1919f036e495633` |
| `verify_bad_alignment_pfaffian_repair.py` | `44ab94f0630676a29bbc10f62a3e189aeb9c29b6ada3a9566bb24c4ebe80a223` |
| `bad_alignment_pfaffian_repair_certificate.json` | `6a87f369c19277631dff07c5d4556b576df7ee6306414fab983a94fef8728874` |

**Accept the bounded theorem at its stated scope.** The proof gives a
complete inverse-free coefficient comparison with a cost per changed
intermediate bond, then a conditional finite-volume signed-body bound.
It explicitly retains the second kernel at fixed terminal gauge field.
It does not prove the physical Ward denominator, a growing-history
condition, or B08. No criterion or score change is supported.

## Independent source checks

I retrieved and read the original October `Patch.lean`, `Block.lean`,
and `MatrixGroup.lean` at `b379615f559643d30b49fb2e05e1efb83d755fc8`.
Their exact Git blobs are respectively
`1ba0ee683120d9355e9501b8139a31e8b8b752b8`,
`b5b53828c5fb3fe94e1a69a4b0a24625371290ad`, and
`9db6c958d7502f354bb0562cec862ac6b7fd2364`.
I also retrieved the PR167 alignment note at its science pin
`a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb`, exact blob
`be9721c5c36e09b591f08b652e76715d6674fee1`.

I independently checked the original canonical source convention in
`n1/research/cliff40_20261126/13/coupled_physical_response.md` at
`9e1e1902bcf11ccf742f343225146f2ba6a837b8`, blob
`4c32c93fbb9aa86f740e7f27ea96af07aa9c3f98`, and the full canonical/hopping
dictionary in `n1/research/stage35_followup_20261124/sources/wilson_source_compatibility.md`
at observed main `d7bd2c16ec772371aa3fbef24efab61c61e97b0a`, blob
`50b42ec89ef245ab6de16727ec9f6831679ddab8`. The canonical PR75 fields and
current sources have no explicit mass dependence. Hopping-variable
coefficients require the stated additional Jacobian and source factors.
The author's separate exact Leibniz formula now states both conventions
without assigning a hopping prefactor to a canonical physical source.

The imported skew unitary-congruence statement was checked against the
publisher's record and first-page statement of D. C. Youla,
*A Normal Form for a Matrix under the Unitary Congruence Group*,
Canadian Journal of Mathematics 13 (1961), 694–704,
[DOI 10.4153/CJM-1961-059-8](https://doi.org/10.4153/CJM-1961-059-8).
Only that finite matrix decomposition is imported.

## Mathematical checks

1. The polynomial is defined by the entire finite Berezin integral.
   Its scalar factor is the oriented joint Pfaffian times both original
   kernel scalars. No inverse of the unrepaired matrix is introduced.

2. The row-covariance estimate follows by orthonormalizing the complete
   inserted rows, applying the determinant identity for a Pfaffian and
   the Gram determinant bound. It introduces no pairing factorial and
   deletes no physical degrees of freedom. Linear dependence gives a
   zero exterior insertion, as required.

3. The skew congruence of the full perturbation yields an exact finite
   product. Every subset is retained. The external retained-source rows
   are evaluated at the original unrepaired connection. Their additional
   contact covariance is kept, giving the complete row bound square root
   of six. Original source rows retain their actual Euclidean norms.

4. A changed positive intermediate bond affects at most one centered
   three-cell row of the actual shortest-path average. Including all
   colors and spinors gives rank at most twelve per bond. The exact
   difference of the two positive-contraction Gram matrices therefore
   has rank at most twenty-four per bond and operator norm at most one.
   With inverse bound seventy-two, each changed bond contributes a factor
   of seventy-three to the twelfth power. Thermal seam
   signs do not increase these ranks.

5. The canonical mass derivative is the complete fine identity block.
   Expanding its finite exterior exponential gives the factorial times
   binomial coefficient in equation (13). It retains all coincidence
   terms. General mass-dependent source rows use the full multinomial
   Leibniz rule; the hopping dictionary uses equation (13b), whose
   derivatives need not terminate at the canonical degree cutoff.

6. Independent repair is performed before fermionic tilting. Conditional
   on the exact bad set, unaltered good bonds and independently resampled
   bad bonds have precisely the same all-good product distribution.
   The bad-mask law and repaired law are independent at that stage.
   The proof never transfers that independence to the tilted measure.
   The signed scalar lower bound subtracts the absolute bad contribution
   from the positive good contribution, which gives exactly the
   generating-function condition less than two.

7. For the second kernel, uniqueness on the original minimizing branch
   ensures identical patch objectives give the same normalized selected
   frame. The axial branch is explicitly local. Every changed frame tag is incident only to
   affected prediction bonds. Conditioning on all unaffected tags leaves
   an identical outside factor. Summing all affected tags preserves
   normalization even across branch discontinuities. The original price
   range bounds only the affected noise factors; their Haar denominators
   cancel. The integer-center count in equation (20) is conservative and
   covers the two endpoint patches, straight connector, and seams.

8. The empty blocked coefficient is distinguished from full terminal
   Berezin saturation. The condition on the bad-mask generating function
   depends on the number of intermediate bonds, and the fixed-terminal
   multiplier grows with the later coupling. The proof does not claim
   either is controlled on the proposed growing trajectory.

## Replay actually run

I ran the author's verifier independently with an explicit separate
output path, then compared the resulting bytes with the author's
certificate. The result was PASS and byte-identical.

The fixture retains twelve original-source generators, twelve retained
generators and twenty-four eliminated generators. Its exact factorization
covers all 16,777,216 external labels. The replay explicitly checks the
34,375 nonzero good value/first-derivative labels and 448 singular-bad
labels; the unrepaired fixture has twelve zero modes and nonzero source
saturation. It also checks the complete finite mask identities and 130
canonical/hopping power identities, including 36 nonzero hopping
derivatives above the canonical cutoff.

This is an auxiliary finite exterior algebra fixture. It is not the
physical four-dimensional Wilson lattice and proves no volume or cutoff
uniformity. Those limitations are stated in the proof and certificate.

## Open obligations

The remaining fine-field complement, the fixed-terminal/growing-history
admission condition, the fully saturated signed physical denominator,
and the physical current determinant and fixed-output mass response
remain unproved. The accepted Wilson score remains forty. The new
coefficient bound is a valid input for further work, not milestone closure.
