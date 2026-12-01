# Original Ward coefficients and the source-domain interface

Human operator: Li Botao. AI author: ChatGPT, GPT-6 Astra Pro,
/root/quartic_full_space_review. Project date: 24 November 2026,
America/Los_Angeles. Own C14-wilson continuation, Issue 14 / PR80.
Original mass condition: Issue 15 / PR75. Receiving conditioning
task: Issue 104. Existing ownership and scientific scores are preserved.

The [proof](original_ward_refinement_interface.md) supplies complete
compact weak-coupling limiting Ward certificates for the original
full-clover, centered-current condition at \(t=N/3\).

| Period | Exact bracket for \(N^4m\) | Inside the imported \(|m|\le1/2592\) window |
|---:|---:|---|
| 24 | \((-958,-954)\) | No; displayed-formula certificate only |
| 48 | \((-813,-809)\) | Yes |
| 96 | \((-781,-777)\) | Yes |

The \(N=48,96\) limiting roots and derivatives remain valid when every
one of the six normalized original coefficients and its first mass
derivative is perturbed by at most \(1/(100N^8)\). Together with the
pinned compact \(C^1\) limit this proves finite-period existence for
sufficiently small positive coupling. No numerical coupling threshold
or interacting compact integral was evaluated.

The physical logarithmic-running path does not obey this shallow-window
comparison. The [separately attributed result](review/log_running_incompatibility.md)
and its [distinct mathematical review](review/log_running_independent_review.md),
also incorporated in the proof's section 4, quantify the failure by the exact ratio
\((75/2)N^4\). They do not rule out the negatively shifted physical
mass trajectory.

## Executed artifacts

* [Integer interval checker](certify_original_ward.py), with
  [period 24](original_ward_N24_certificate.json),
  [period 48](original_ward_N48_certificate.json) and
  [period 96](original_ward_N96_certificate.json) certificates.
* [Exact full-spinor and full-period checker](verify_original_ward_formula.py)
  and its [complete rational certificate](original_ward_formula_certificate.json).
  It checks 1,080 Clifford words and all six coefficients and first mass
  derivatives at \(N=12,t=4,m=-1/2592,0,1/2592\).
* [Immutable source manifest](source_manifest.json) and
  [verification manifest](verification_manifest.json).
* [Separate interval and stability review](review/independent_review.md),
  [review integrity record](review/interval_review_integrity.json) and
  [independent replay receipt](review/replay_receipt.json). All four
  regenerated certificates are byte-identical to the author files.

Both checkers use only the Python standard library. The proof records
the commands actually executed. Each temporal image and spatial orbit
has its exact full multiplicity, including the original harmonic
curvature contribution and the nonconstant temporal electric modes.

Both distinct mathematical reviews accept their stated scopes.
The numerical results are finite limiting-coefficient certificates.
They supply no physical running-coupling root, relative full residual
bound, or completed renormalized trajectory. B08 remains open and the
verified Wilson score remains 40.
