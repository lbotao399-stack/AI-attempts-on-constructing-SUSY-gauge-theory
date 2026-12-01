# Independent review of exact physical substep composition

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `/root/uniform_block`.
Human operator: Li Botao. Date: 25 November 2026.
The proof was authored by `/root`; its control script was authored by
`/root/body_soul`. This is a distinct-agent AI mathematical review, not
a human review or a Lean verification.

Reviewed files:

| File | SHA256 |
| --- | --- |
| `composition_and_normalization.md` | `3b48179a36237f2b1cafa6106290f974ee21d8eddc67c1c5de5dd2e3327e42b3` |
| `verify_composition.py` | `61a0413fb0286674079b6b7dd646b9f897d35e2af21562c9a0bb781ba1537a5e` |
| `composition_certificate.json` | `ca5855720f8629f4600e8717dae4c88676f260dcfd21fd0535a485048886390b` |
| Imported `verify_reality_sources.py` | `be033e7bfc1d6d6ac2a44ea2643d4911a88a9c020188424418f19ee910f092ca` |

## Proof review

The physical Gaussian dilation and the unrescaled N15 Gaussian have the
stated different Schur maps. The change of retained variable multiplies
the quadratic output by three, a linear retained-source coefficient by
`sqrt(3)`, and the Berezin measure by `3^(-6 V_c)`. Equations (1)--(4)
match the pinned canonical convention.

The complete left-source transform in (9) has the correct skew-Gaussian
sign. Applying it twice gives the contact recurrence (7) and its finite
sum (6), with the correct order of successive `Q` matrices. Equality of
all source coefficients determines the complete kernel and does not use
an inverse of the original physical Dirac matrix.

The root column gives `Q_r Q_r^T>=I/81`; contraction gives its upper
bound. Applying these to the positive contact recurrence proves exactly
the two geometric sums in (12). Cell locality proves that the final
contact is site-diagonal. Positivity and spin triviality fix the Pfaffian
scalar to the positive square root of the full determinant, hence the
color determinant squared at each site in (14). The extensive scalar
bounds in (15) are retained explicitly.

For coisometric blocks each compressed product in (6) is the identity,
so the existing canonical scalar theorem applies. The proof credits it
as inherited work and does not equate retained-source dictionaries for
different block choices.

For the unrescaled scheme, `Re D_0>0` gives
`Re D_j^{-1}>=(j/b)I` and therefore `||D_j||<=b/j`. A unit vector in the
next block's kernel proves the stated obstruction to a common positive
gap. This concerns the unrescaled representation; the proof correctly
does not transfer that obstruction to the physical representation.

No mathematical correction was required. The displayed contact bounds
are sufficient uniform bounds; this review does not certify optimality
over the class of all actual gauge fields.

## Verifier review and independent replay

The script was read in full. Its Grassmann integration preserves every
external coefficient slot and the saturated final coefficient. The
noncoisometric cases compare against and reject the incorrect scalar
contact. The raw matrix fixture enumerates all 633 shortest paths in
one centered 81-site cell with the specified thermal seam. Its principal
minor checks certify both Gram inequalities and every displayed contact
inequality exactly. The eight-step matrix sequence is correctly labeled
as an algebraic fixture, with no claim of a common gauge realization
across all its levels.

Independent command:

```text
python3 -I -B verify_composition.py --output composition_replay.json
```

The process returned exit code `0` and `PASS`: fourteen complete
12-generator convolutions, 256 external coefficient slots per case,
five rejected wrong coisometric contacts, 633 raw block paths, and eight
matrix-contact steps. The independent output is byte-identical to the
published certificate hash above.

These controls support the written finite-dimensional composition proof.
They do not prove uniform admission of the next interacting matrix,
critical mass tuning, a full generated activity norm, or an all-scale
interacting RG. No new milestone credit is certified.
