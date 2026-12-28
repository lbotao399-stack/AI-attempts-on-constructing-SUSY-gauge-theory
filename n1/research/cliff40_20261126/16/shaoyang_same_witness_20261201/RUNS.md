# Executed CPU receipt

Execution UTC: `2026-11-30T18:35:09.853513+00:00`. Python `3.10.11` on the authorized MacBook-Pro-3.local via RDC. Standard library only; no GPU, no original Haar integration.

Base/latest main inspected at task start: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`. Branch: `shaoyang-susy-pro-20261201-p12`.

## Exact scientific inputs

| PR | Head |
|---|---|
| #241 | `04194252743676671b7a84dc607601f5f37af3db` |
| #242 | `fbf6871ce7471c00c9fff0694faa8bd5a1161cc2` |
| #245 | `6e08bd5efbb9995ed377675402aa3961b269e509` |
| #246 | `e5bb30e5900fd62b7ee42264d974b0359404d75d` |
| #247 | `6cdea086509eac8902e4d9802f6fa7638901c949` |

The main coordination pin is the frozen map at `b1ad828db63243a62941cc7416fe970710ffc654` (map 1.0.0). The live #149 discussion additionally cites the refined PR166 map 1.3.0 at `df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5`; its unchanged original B08/C14 acceptance was also read and is separately byte-pinned. No assessment is repinned or re-scored here.

## Commands actually run

Run from the repository root. Exact argument arrays, exits and stdout hashes are in `runs.json`.

| Check | Actual result |
|---|---|
| `python3 -I -B n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/verify.py` | PASS: 96 covariance/normalization cases; 106 density comparisons; 75 exact mass enclosures; 10 complete exterior source polynomials; 23 candidate negative controls; additional sign, scale, reference and malformed-input checks. |
| `python3 -I -B n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/witness.py --candidate n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/finite_candidate.json` | Exit 0, PASS_CONDITIONAL_INTAKE; finite auxiliary model only, source ratio 4/3 and relative determinant 1. |
| `python3 -I -B n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/witness.py --actual n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/actual_inputs.json` | Expected exit 2, REJECT_INTAKE; 27 missing-bound/domain entries across the alternatives. |
| `python3 -I -B n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/witness.py --source-check .` | PASS: 26 full-commit Git blobs and SHA-256 values. |
| `python3 -I -B coordination/manage.py check` | PASS; metadata/provenance only, no proof certification. |

## What the checks prove

The written arguments cover the exact identities, inequalities and explicitly quantified joining implications. Finite programs replay finite algebra and detect incorrect substitutions; they do not establish interacting endpoint signs, actual rho bounds, or uniform source expectations. The N=432 check verifies only membership of the inherited negative-Pfaffian mass in the common B08 window, not the inertia certificate again. The stiffness corollary imports the main-pinned actual conditional theorem and does not choose a numerical stiffness or locate the default root.

## Failed substitutions and repairs

The five PRs do not currently supply one actual witness. Different base laws/conditioning, the fixed-output graph versus the bare logarithmic line, source dictionaries/radii and root conditions are not merged by name. The two determinant routes are alternatives. Exact negative controls retain zero modes, saturation and both covariances.

Independent review identified that a conditional candidate also has to cite continuity and current positivity; these premises and rejection of empty/unknown declarations were added before the science commit. A citation is still a declared theorem input, not a program-verified proof. The separate reviewer tests different finite models. No physical witness is accepted by declaration.

## File scope and integration

New work only in `n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/`, plus the generated research-index count. The existing issue owners and shared registry/score files are unchanged. The PR body records the immutable science and final remote output commits; its independent review records its own reviewed SHA. No self-merge is requested.
