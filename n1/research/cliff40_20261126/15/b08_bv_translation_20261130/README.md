# Complete translation characters and the paired-insertion defect

30 November 2026. Human operator: Li Botao.
Coordinator: ChatGPT, GPT-6 Astra Pro, `/root`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input PR #239: `ad7f44f74b498d4f825d7c48bc909ede3d567cd9`;
tree `406608ae57689d37212ab279fb86d2860363c2db`.

**The translation rule removes none of the four physical signed
electric–magnetic products. No one-sided normalized moment bound or
zero-mass anchor is established.** The complete insertion series returns
the original unevaluated signed center. Reviewed completion stays
`1011/25 = 40.44`; target `809/20 = 40.45` is unproved.

## Exact calculation

[The complete translation calculation](translation/complete_translation_character_defect.md)
retains the original spatial sum and its distinct staggered partner.
The full point probe contributes the opposite momentum. Each integrated
bilocal consequently has total character zero, with an exact factor
`N^(-3)` from probe inversion. The two histories obey separate momentum
conditions. A zero-momentum sink paired with a staggered probe does
vanish, but that mismatched bilocal is not one of the physical responses.
For odd periods the alternating coefficient has a nonzero contribution
at every allowed periodic character; the reflected spin structure is
still different from the original one.

Under even-period mass reflection the entire Wilson insertion becomes

\[
\lambda^TCW\lambda\longmapsto\lambda^TCW\lambda-16\Sigma,
\qquad \Sigma=\tfrac12\lambda^TC\lambda.
\]

Both independent binomial sums, every scalar/Wilson contact and the
ordinary and gamma-zero readouts are retained. The complete pure
electric terms cancel after exchanging the two insertion degrees and
histories in the full symmetric sum. The four electric–magnetic
products survive.

[The complete Haar moment calculation](moment/complete_paired_insertion_haar_moments.md)
keeps the original Wilson sinh factor. The normalized inserted defect
has coefficient `-1/4` on the full two-history Haar integral. Exact
history exchange gives `-1/2` on the ordered slab-sum domain, and full
complex polarization gives `+1/8` times a difference of two complete
four-square moments. This is an exact identity, not a certified
ordering of those moments. The first integration of unmarked signs is
performed on the complete source amplitudes before squaring.

The complete axial insertion series multiplies an ordinary electric or
magnetic readout by `-1` and a gamma-zero readout by `+1`. Removing the
constant insertion pair therefore gives

\[
(+1)(-1)-1=(-1)(+1)-1=-2.
\]

The coefficient `(-1/4)(-2)=1/2` restores the original signed center.
Neither fixed-field resummation nor the difference of nonnegative
moments supplies an independent anchor. At `N=36` all insertion degrees
through `10077695` remain; `101559956668415` counts their possible
nonconstant ordered pairs, not evaluated nonzero physical coefficients.

## Original acceptance and retained scope

[The signed scope](signed/complete_translation_signed_scope.md) and
[acceptance review](acceptance/acceptance_review.md) retain the original
same-mass endpoint bracket with determinant exclusion, or the original
admissible small-ratio sequence. No endpoint, determinant margin or
sequence is certified. A symmetric interval is not offered as the
one-sided result requested in this continuation.

The family remains `3 | N`, `N >= 36`, `t=N/3`,
`|m| <= 1/2592`, `beta_N=4 log N`, with the same character cutoff and
actual `Z_N c2` denominator. All original Pfaffian coefficients,
singular charts, source and scalar contacts, both thermal arcs,
independent histories and momenta, both ordered commutators and the
gamma-zero-weighted history gap-square mismatch remain. The direct
Ward branch and canonical ledger are unchanged.

The first missing input is a certified one-sided comparison of the
two complete Haar moments at this physical current scale, or an exact
evaluation of the same signed interference. An anchor, if subsequently
proved, must still be transported with the complete two-mass identity
and satisfy the original endpoint and determinant conditions.

## Verification and attribution

The joined verifier and receipt are
[the exact algebra program](translation/verify_complete_translation_character_defect.py)
and [its receipt](translation/complete_translation_character_defect_receipt.json).
There is **one primary algebraic method group**, zero diagnostic groups,
zero numerical physical-integral fixtures and zero completion credit.
Finite checks replay the character, insertion and signed coefficient
identities; they do not evaluate the remaining interacting Haar mean.

The [packet gate](verify_packet.py) verifies complete original source
hashes, the reviewed files, original criteria and the one read-only
replay. The three reviews are separately attributed and disclose shared
analytic contributions. They are not represented as noncontributor
reviews. The canonical generator checks the research index separately
on the complete repository. Every inherited scientific file and
workflow remains byte-for-byte unchanged.

```sh
python -I -B n1/research/cliff40_20261126/15/b08_bv_translation_20261130/verify_packet.py --replay
python -I -B docs/maintenance/research_index.py --check
```

The work continues in existing PR #239. Its immutable input files are
referenced in place, with no source copies or revised physical criteria.
