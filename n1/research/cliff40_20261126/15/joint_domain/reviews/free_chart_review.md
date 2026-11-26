# Independent review: enlarged complete free mass chart

26 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separately tasked `/root/scope_audit`.
Author reviewed: coordinating `/root` agent, same model family.
This is internal AI review, not human refereeing, Lean verification, or
milestone acceptance.

## Decision

**PASS at the stated complete free-reference scope.**

The proof enlarges the current-symbol mass disk from
`1/(2^20 pi^2)` to `1/64`, an exact radius factor
`16384 pi^2`, while retaining the original momentum strip, every alias,
the full spinor/color matrix, exact contact, and physical source dictionary.
It does not prove an interacting critical trajectory or the complete
compensated curved input estimate.

## Independent mathematical checks

1. The original mass satisfies
   `b |mu_b(m)| <= 2/127` on the whole complex mass disk.
   For real coarse momentum in the centered Brillouin zone, each centered
   fine alias has Euclidean magnitude at least that of the coarse momentum
   divided by `b`. Thus the far-region inverse estimate applies to
   every alias, including boundary aliases.

2. The far-region resolvent comparison is on the entire covariance:
   `||G_b(x;m)-G_b(x;0)|| <= 32 pi^2/1905 < 1/5`.
   The complex segment contributes at most `1/8192`.
   Hence
   `Re G_b >= (16369/122880) I > I/8`.
   This is valid for complex mass; no positivity of the individual complex
   massive propagators is assumed. The resulting far-region operator bound
   is eight. The proof correctly uses the global constant nine for later
   coefficient and source estimates, rather than retaining the old
   mass-perturbation constant four.

3. The centered weight estimate is valid for complex momentum. Write the
   exact zero-alias weight as the finite average of the exponential of the
   pairing with the sum of two independent centered box coordinates divided
   by `b`. Each coordinate has mean zero and second moment
   `(b^2-1)/(6b^2)`; mixed moments vanish. Taylor's integral remainder
   therefore gives exactly
   `|w_b(p,0)-1| <= (b^2-1) exp(||eta||_1) ||p||_2^2/(12b^2)`.
   The stated rational upper bound is below `1/11`.

4. The nonzero aliases are retained. Subtracting the zero-alias modulus
   from the entire absolute-weight sum gives
   `sum_(ell!=0) |w_b| < 94/1023 < 1/10`.
   The nonzero-alias inverse bound `b/2` follows from its full
   mass/imaginary perturbation. Consequently `||E_b|| < 11/20`.
   The independently checked exact bound
   `||A_b|| < 396667/390017 < 33/32` gives bracket deviation
   `4633/7040 < 2/3`.

5. The ordered identity
   `D_b = [w_b(p,0) I + A_b E_b]^-1 A_b`
   is correct without commuting `A_b` and `E_b`. It extends the full
   operator through moving physical zeros while the displayed bracket
   remains invertible. It supplies no inverse on the physical kernel.

6. Gluing is valid: strict inequalities remain valid on neighborhoods of
   the separating surface, and both expressions agree wherever the original
   inverse representation exists. At a Brillouin boundary, shifting a
   momentum coordinate by `2 pi` permutes the complete alias list modulo
   odd `b`; centered box coordinates are integers, so wrapping the alias
   index by `b` preserves the averaging factor. No alias is lost.

7. The coefficient and mass-derivative bounds follow from Cauchy's formula
   in the enlarged disk and the unchanged Fourier shifts. Periodization
   retains all windings and thermal/unitary twists. The exact next-radius
   condition `|m| < 2/(129L-1)` follows without a mass-series
   truncation. At ratio three, the original cap maps within
   `|m'| <= 3/2591 < 1/64`.

8. The curved compensation bound uses the original entire path coefficient
   norm with the same support and gauge-radius restrictions. The improved
   sufficient lifted radius remains
   `1/[64(1+16 M_f K_D)]`; the proof does not equate this with the free
   disk `1/64`. The opposite compensation and every scalar/source term
   remain present.

## Review correction incorporated

The earlier wording after equation (24) could be read as assigning an
inverse at a physical zero. The final reviewed text explicitly limits the
inverse equality to its defined domain, treats it meromorphically elsewhere,
and retains the complete Gaussian polynomial, Pfaffian and source
coefficients at physical zeros. Equation (26) is explicitly a free
analytic-domain comparison and not a next conditional-gap theorem.
These clarifications are present in the hash-pinned proof below.

## Independent replay

The proof, executable and certificate were copied to a separate reviewer
directory after their SHA-256 values were verified against the author's
frozen values. The reviewer ran:

```sh
python3 -I -B verify_enlarged_free_mass_chart.py
```

Exit status: **0**. The default equality replay matched the frozen
certificate. Observed output:

```json
{"certificate":"enlarged_free_mass_chart_certificate.json","contact_deletion_detected":true,"full_corner_aliases":324,"near_aliases":81,"rational_margins":12,"status":"passed"}
```

The executable independently checks exact box moments for four sizes, full
corner alias sums with four tested masses, the complete near-zero alias
formula, mass/contact composition, and a contact-deletion negative control.
The reviewer also separately checked the displayed rational equalities
underlying the decisive inequalities. These finite controls do not prove
the analytic all-depth result; that result is supplied by the argument
reviewed above.

## Frozen reviewed bytes

| File | SHA-256 |
|---|---|
| `enlarged_free_mass_chart.md` | `506f46931b963ebf37e4e45aae1b84419d3c8cc35d6ac210019c595531cf6679` |
| `verify_enlarged_free_mass_chart.py` | `9c4f80f5c0fb3cd14fd6f5645af49216dd4295d9618dfcdfe7dadd9c495e45aa` |
| `enlarged_free_mass_chart_certificate.json` | `4636afe35e03c45f4500bef0ecc53b4020009aa808c14e196df1f44901960e6b` |

The source copies were independently retrieved and reconstructed to the
exact Git blobs `9e596906aea8cd1d31d27ef8b5eb45adb2042c75` and
`657f3f4e7ece9d08b34e65a90891ef9b35eb1960`. Their immutable source
manifest is recorded in the audit workspace.

## Scientific score boundary

This is a new unconditional complete free-reference estimate and an actual
improvement to a named earlier hypothesis. It is not B08 completion.
The actual signed physical Ward/source intake, mass and coupling response,
complete compensated curved output, and all-depth admission remain open.
Canonical Wilson credit stays **40/100**.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/scope_audit`.

