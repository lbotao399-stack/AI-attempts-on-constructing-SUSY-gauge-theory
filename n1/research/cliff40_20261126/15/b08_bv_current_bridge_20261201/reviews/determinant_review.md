# Distinct review of the complete determinant margin

1 December 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/conditional_witness`.
Task `cliff40-15`, Issue149, original Wilson–Majorana B08.3.

**Bounded review result: pass.** This is an independent mathematical
and verification review of the exact determinant decomposition and
its conditional remainder estimate. It is not external human
refereeing, formal proof-system verification, or acceptance of a
physical endpoint supplier.

## Authorship and immutable reviewed files

The determinant note and verifier were written by
`/root/history_exchange`; `/root` proposed the two-history kernel.
I did not author either. I authored the earlier complete thermal
Gram estimate used as an input and the sibling two-core conditional
mean obstruction. Those contributions are disclosed and are not
being independently reviewed here.

The reviewed files below are in `../signed/`:

| File | SHA256 |
| --- | --- |
| `full_spinor_determinant_margin.md` | `bde5a2241c73640dd9f199c4bd96944517ecb9eb4b0278e55d61f026cae97ded` |
| `verify_full_spinor_determinant_margin.py` | `cf5d7de67ce6a16b7cdc84f622a220c36e706528c0dfe22a947481e73ccc5a28` |
| `full_spinor_determinant_margin_receipt.json` | `1af460157351f231f4f80e76e720824f56395f355427544c39786a34d2da0c4e` |

The active input is `890995fbbfb84c8b839ad648dcfa45799e28498f`.
The separately imported positive-endpoint frequency theorem is
reviewed at PR207 input
`375d6163f41b28920b69e719b300b5aaa38eb3a5`, Git blob
`0e6c01af56ea637713bdfce288f4a05deabc1744` at
`b08_center_ward_20261128/reviews/positive_endpoint_frequency.md`.

## Whole-calculation checks

1. Starting from the original
   `widehat_delta/Z_N^2=c_1 tau_2-c_2 tau_1`, I expanded the exact
   electric-column identity for each of its two signs. The complete
   derivative weight, factor `1/2`, real part, `c_1 coth gamma_0`
   term and sign of `c_2` in equation (4) are correct.

2. I independently multiplied the two complete original current
   sums. Before restoring their original factors `2/(N^3 Z_N)`,
   the energy-sum term has coefficient `1/4`. Exchanging the two
   independent histories in the energy-difference term changes this
   to `1/8`. These give exactly the first two coefficients of
   equation (5). The complete ordered equal-eigenvalue part of
   `c_2` contributes its third term, with coefficient
   `1/(N^6 Z_N^2)`. It contributes nothing to the differentiated
   row. No common-momentum identification between the histories is
   used.

3. All three kernels are nonnegative. This uses the full-spinor
   inequality `|u^dagger gamma_0 u|<=||u||^2` and the shared sign of
   `sinh(E_2)-sinh(E_1)` and `sinh[t(E_2-E_1)/2]`. The argument is
   valid for both signs of the exact source identity. It does not
   require any source spinor to satisfy an eigenvector condition.

4. The stated strictness implication is valid. If either complete
   quadratic form `||u||^2+u^dagger gamma_0 u` or
   `||u||^2-u^dagger gamma_0 u` vanished on every positive-gap row,
   the original derivative formulas would give
   `|partial_0^c c_1|>=G_+`. Thus `G_+>|partial_0^c c_1|` supplies
   a nonzero factor of each type, whose independent product appears
   in the first strictly positive energy-sum kernel. Equation (2)
   of the cited positive-endpoint theorem gives this slope
   inequality for the full current at fixed `m=1/2592` eventually.
   No finite-prefix or full-mass-cap version is imported.

5. Squaring the full determinant coefficient column gives exactly
   the signed cross term `2 c_1 c_2 partial_0^c c_1` in equation
   (10). It must not be dropped or replaced by its absolute value.
   Cauchy–Schwarz gives the displayed factor `1/2`. The complete
   thermal correction is `2 sinh(E)/sinh(tE)<2/t` at every positive
   gap, while equal-gap current remains in the original `c_2`.
   Equation (12) is therefore a valid upper bound, strictly larger
   than the exact coefficient norm when `c_1` is nonzero. The
   expression is a full squared norm before this upper estimate,
   so a negative signed cross term poses no positivity problem.

6. Expanding the two coefficient columns in equation (13) cancels
   their `G_+ c_2 partial_0^c c_1` mixed contributions. The remaining
   mixed entry is equation (14). Taking the determinant gives
   exactly `W^2` times the original two-column current Gram
   determinant in equation (15). This checks the shared residual
   structure without assigning it any unproved physical norm.

7. Every double sum is absolutely convergent under the inherited
   complete neighboring-time bounds. The gamma-zero bound reduces
   the kernels to products of the ordinary current, its derivative
   norm, and its `coth`-weighted derivative norm. The last is finite
   by equation (11), and the intervening first moment is bounded
   by Cauchy–Schwarz. Thus the history exchange is legitimate for
   the full trace. Equal-gap contributions are handled separately
   and no limiting `coth` value is assigned at exactly zero gap.

8. The normalization is correct: dividing the complete identity
   for `widehat_delta/Z_N^2` by `c_2^2` gives
   `widehat_delta/(Z_N c_2)^2`. The error condition is a sufficient
   same-mass condition, not a proved physical inequality. The
   reversed coherent orientation uses the opposite full residual
   sign; the note correctly does not relabel their folded sum as
   the derivative of one unchanged local selfcorrelator.

## Read-only exact replay

Command actually run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_bv_current_bridge_20261201/signed/verify_full_spinor_determinant_margin.py
```

Result: exit status zero; both primary exact-check groups passed.
I read the verifier as well as replaying it. Its finite fixtures
keep all four complex spinor outputs, all independent pairs of
three common momenta, both original thermal arcs, both time
parities `N=36,39`, and the ordered zero-gap ordinary current.
The residual norm also retains a nonzero electric row at vanishing
full current. Negative controls detect dropping the reverse arc,
keeping only identical history pairs, or deleting the signed cross
term. The exact positive-kernel identities and remainder norms are
checked against the original mixed rows, not only against the
nonnegative rearrangement.

These fixtures are finite algebra checks. Their eigenvalues are
not claimed to come from the original interacting transfer law.
The full-spectrum identities and inequalities are the analytic
arguments reviewed above.

## Acceptance boundary

The calculation supplies a useful nonnegative determinant reference
and the exact physical remainder which can defeat it. It supplies
no actual current-relative bound on that remainder, no endpoint
sign, and no sequence satisfying the original small-ratio
acceptance. The sibling conditional obstruction does not supply
such a bound either. No B08 completion or new score is supported
by this review; the reviewed value remains `1011/25`.
