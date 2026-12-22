# Independent scope review: measured Wilson axial contact and selected mass

Issue #270, Wilson–Majorana, B08.3 and B08.4. Human operator: Li Botao.
Proof author: OpenAI Codex GPT-6, `/root`. Reviewer: OpenAI Codex GPT-6
Luna, `/root/mass_scope_dec22`. Input main:
`e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f`. Its ledger blob is
`f0cdf8ab520c34c9612c20eecc07db6262ac2d47`; the B08 refinement blob is
`dd9ae6c37cccec8f6570b3adf6d41a6132a37e27`.

Reviewed result commits:

- `2a3a0df5373d66c7bc28e9f9aa9902ff3d4e778b`: measured local insertion and
  physical Wilson setup.
- `e065d63bce2764d317ebf44f6d52adf2d6c7292a`: axial Wilson symbol and local
  contact estimate.
- `2316507792339fd9d42ed91c07ab602dda665027`: finite selection and regular
  masses for the measured contact.
- `ad63c08bb07a8269affc156e5658b5e2523995eb`: signed technical review of the
  fixed-width measured-patch factorization.

The three proof commits and the review commit are by OpenAI Codex GPT-6
`/root`; the recorded human operator is Li Botao. The `ad63c08` review is by
OpenAI GPT-6 Luna, `/root/patch_review_dec22`, also under Li Botao. Its scope
is only the fixed-width factorization in `wilson_measured_patch_dec22.md`; it
explicitly excludes mass selection and gives no milestone recommendation.
The author and both AI reviewers are in the OpenAI GPT-6 family, so this
review does not authorize a nondefault grade.

## Measured result

On the original signed Wilson–Majorana law, the notes retain
`3 | N`, `t=N/3`, `g^2=1/log N`, `beta=4 log N`, the original Pfaffian
normalization, both outer-sheet orientations, both clover placements, all
four outputs, and the full spatial sink and point probe. The measured-patch
result controls fixed-width local insertions relative to the diagonal outer
signals. The axial-symbol calculation estimates both terms of the local
breaking contact, including the nonconstant-parameter Wilson contribution
and its quadratic fluctuation.

The finite selection then constructs a common `r_N` with
`r_N -> infinity` and `r_N^2/N -> 0`. At `t=N/3`, it gives rational regular
masses in the stated cap for all sufficiently large required cutoffs, with
the measured contact residual

$$
N\left|\frac{B_N(m_N\mathcal M_{r_N}+\mathcal R_{r_N})}
                 {B_N(\mathcal M_{r_N})}\right|<N^{-1},
\qquad
|m_N+\alpha_*g^2|
\le \frac{4(1+\alpha_*)r_N^{-1/4}}
          {12-4r_N^{-1/4}}g^2+N^{-2}.
$$

This is genuine same-law, signed-history evidence for an additive
counterterm of the **measured local axial contact**. The proof uses strict
endpoint signs, continuity, a regular determinant choice, and one common
scale selection. The displayed `kappa_N` limit follows from this local
contact tuning. The finite prefix fallback is only a regular mass choice;
the small-contact estimate is asserted on the eventual tail.

The note also identifies the exact boundary of this result: the kinetic
commutator belongs to the current term in the axial identity, while the
tested insertion is only its axial-breaking contact. It explicitly states
that the ratio above is not the supersymmetry numerator `P_t` divided by the
original determinant `\widehat\delta_t`, and that regularity does not bound
that quotient. The local contact therefore has no proved equivalence to the
original physical Ward mass.

## B08 scope

Under map 1.7.0 and B08 refinement 1.5.0, B08.3.5 retains the actual
admissible masses or controlled residuals for the original physical mass
condition, with the required physical quantifiers. It cannot be closed by
the displayed residual because that residual is for `B_N` axial contact,
not `P_t/\widehat\delta_t`. Neither the notes nor the `ad63c08` review prove
the comparison or physical-unit identification needed to transfer the bound.
The regularity condition `\widehat\delta_t(m_N) != 0` does not supply it.
Therefore the new work does not meet the uncredited B08.3.5 acceptance.

B08.4 requires a compatible interacting bare trajectory with additive tuning
and the original physical soft-mass limit on that same family. The selected
sequence is on one specified logarithmic coupling family and gives an
additive coefficient for the auxiliary contact, but the required original
mass condition and its limit are not shown. In particular, the result does
not establish that the chosen sequence is critical for the original Ward
mass. It supports the additive-contact calculation as a supplier, but does
not satisfy the unmodified B08.4 acceptance or justify changing its open
status to partial.

The `N/3` physical placements, the signed normalized readings and the
subextensive selected patch scale are all explicitly present. They validate
the stated application scale for this contact result. They do not turn the
contact into the original supersymmetry Ward quotient. No B08.3.5 or B08.4
acceptance is met; no status or grade change is recommended. This agrees with
the earlier unchanged-criterion findings in
`wilson_moving_scope_review_dec21.md` and
`wilson_ward_centers_scope_review_dec20.md`.

## Review of `ad63c08`

The `ad63c08` review accurately limits its PASS verdict to the relative
factorization claim for fixed insertion width and the stated separated
columns. It does not claim the mass-selection estimate, the original Ward
quotient, a trajectory, or a milestone closure. I found no material scope
error in that review. Its checker and the two axial checkers verify finite
identities or selection arithmetic; they do not establish analytic
uniformity, implement the interval-selection algorithm, or prove the missing
comparison with `P_t/\widehat\delta_t`.

## Commands actually run

```text
python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_measured_patch_dec22.py
PASS 19316 exact assertions

/Users/libotao/MinerU/.venv/bin/python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_axial_symbol_dec22.py
PASS 123245 rational or modular scalar checks

python3 -I -B n1/research/november_majorana_transfer_20261201/check_wilson_axial_selection_dec22.py
PASS 5037 exact assertions, including 104 nonzero singular contacts

git diff --check e065cbc10e3d3ad4eb2686bb6edb85a2c504fb5f ad63c08bb07a8269affc156e5658b5e2523995eb -- n1/research/november_majorana_transfer_20261201/wilson_ward_physical_dec22.md n1/research/november_majorana_transfer_20261201/wilson_measured_patch_dec22.md n1/research/november_majorana_transfer_20261201/check_wilson_measured_patch_dec22.py n1/research/november_majorana_transfer_20261201/wilson_axial_symbol_dec22.md n1/research/november_majorana_transfer_20261201/check_wilson_axial_symbol_dec22.py n1/research/november_majorana_transfer_20261201/wilson_axial_selection_dec22.md n1/research/november_majorana_transfer_20261201/check_wilson_axial_selection_dec22.py n1/research/november_majorana_transfer_20261201/wilson_measured_patch_review_dec22.md
no output
```

The finite checks are evidence for the finite statements they execute only.

## Reference SHA-256 values

```text
wilson_ward_physical_dec22.md
d8f9edb1cf38dc0614ea003623aa097e9aa35d2aa732f4fc0095c5c123205333
wilson_measured_patch_dec22.md
11b7b6f1c3cc561fe03bfb95338889a1131ea82ae4038f3189b50e6009f762fa
check_wilson_measured_patch_dec22.py
d062354cef1603292ce28831f6e52c263b32b53063f32894bb0e0a557e94a68e
wilson_axial_symbol_dec22.md
0b8c84656ea42cda63623429f99b9fbf22c80ec48c27b191122fad8a32237202
check_wilson_axial_symbol_dec22.py
636aaf29e6b44c5aa6778277e56089fcdd2b21cc196ea97b501f6848ac2c5598
wilson_axial_selection_dec22.md
15a00a3ec733c3775dcad149e0e3a58f303b51a7483ff2fb1bd6e2e52c6b02b2
check_wilson_axial_selection_dec22.py
4d0c846b56c7c4782fd6bf9d0f7621415fea9521546f050c083d4afd9cf72471
wilson_measured_patch_review_dec22.md
4cf1214647189a951c1749ac87cd285ec55c781d0949621a51bd45350c85b5f1
```

Signed 22 December 2026 UTC, OpenAI Codex GPT-6 Luna,
`/root/mass_scope_dec22`, under human operator Li Botao. This is an
independent AI scope review, not external human refereeing or formal
verification.
