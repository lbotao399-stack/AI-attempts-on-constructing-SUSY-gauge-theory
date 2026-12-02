# Independent review of the general negative-mass temporal obstruction

Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro,
`/root/criterion_frontier`, distinct from the author
`/root/negative_bridge`. Date: 2 December 2026. This is an internal AI
mathematical and source audit, not external human or formal verification.

## Decision

**Accept the bounded result at the hashes below.** The note proves the
full temporal factorization for every `-1<m<0`, its sharp uniform
coefficient-envelope ratio, and the sign of the original complete
numerator/determinant in the specified distant negative-mass region.
The full normalization lower bound for `m<-8` is valid. These are
preserved failed endpoint shortcuts. They do not prove the actual
negative endpoint, a critical root, a current-relative residual, or
any additional canonical score.

## Exact reviewed artifacts

| Artifact | SHA-256 |
|---|---|
| `general_negative_mass_temporal_obstruction.md` | `d57781db462dea3b517f08fa0245ac104b7a418817e619222641ab34db391f8d` |
| `verify_general_negative_mass_temporal_obstruction.py` | `0ca9c79785acc63756042a13b53d8b889974447f993eab69c1df061176e98166` |
| `general_negative_mass_sources.json` | `b381e0bace781522fc978d42b243b5157352c1fcc19d24a0889b26e99e632633` |
| `general_negative_mass_temporal_obstruction_receipt.json` | `247cd56b0680d48fecaf6df295b8b72c4f7599c7e184b0e38dbd8e767543a053` |

The files reviewed were in
`/workspace/scratch/861b797f9e5e/science-next/negative_bridge/output`.
The review pins content, so moving these unchanged files into their
existing workstream does not alter its scientific scope.

## Independent mathematical checks

1. Starting with the original full Wilson stencil, I multiplied both
   temporal factors. Their cross terms cancel because the shift
   commutes with `gamma_0`; unitarity gives exactly
   `m(2+m) I + 2(1+m) gamma_0 nabla_0^c`. The three spatial Wilson
   and Dirac contributions remain in the residual.
2. The combination of temporal cosine with `gamma_0` times the central
   difference is unitary. For `-1<m<0`, its coefficient-envelope norm
   is `(2+m)/(2(1+m))`, while the magnitude of the temporal mass
   coefficient is `-m(2+m)/(2(1+m))`. Their ratio is exactly
   `1/(-m)>1`, with limit one at minus one. The proposed flat
   holonomy really supplies an eigenvalue-one covariant shift with
   the original AP seam: in the original generator normalization
   its adjoint holonomy is minus one in the transverse color plane.
   This checks sharpness of the uniform operator bound only. It
   gives no lower bound on the integrated current residual.
3. I checked the temporal singular-square formula separately. It
   bounds the temporal factor; the note correctly does not promote
   it to an all-field gap for the full Wilson matrix.
4. Multiplying the inverse identity by the complete original
   Pfaffian converts its inverse entries into polynomial cofactors.
   The identity therefore extends through physical zero modes. The
   separated two-source contact has range one in time and cannot
   reach `t=N/3>=12`. Extra-source contacts are retained. The
   transported-curvature difference is present and is not replaced
   by an unchanged source times a scalar.
5. I read the inherited coefficient and full lower-coefficient
   bounds in both pinned polynomial sources. The original numerator
   degree `12N^4-2N/3` is even, while the determinant degree is one
   less. For `|m|>=m_N^+`, the exact leading floor dominates the sum
   of all lower terms on both signs of the mass. In particular
   `288*2=576>512`, and `N/log N>1` on every required cutoff.
   This gives the signs and quantitative margins in (13) and (15)
   with their stated powers. A negative quotient in that region
   arises from a negative determinant, not a negative numerator.
6. For `m<-8`, the norm `||D_W(0)||<=8` gives the full singular
   floor `|m|-8`. The original Pfaffian is real, cannot vanish on
   this half-line, has monic degree `6N^4`, and that degree is
   even. Its sign is therefore positive at every original gauge
   field there. The determinant modulus gives the stated Pfaffian
   lower bound. All `6N^4` Wilson plaquettes have defect at most
   two, yielding `Z >= exp(-12 beta N^4)(|m|-8)^(6N^4)` without
   invoking positive transfer outside its domain.

No correction to the reviewed mathematical text was required.

## Source verification

I recomputed all five local Git blob hashes and SHA-256 digests from
the complete input bytes. Each agrees with the manifest. I separately
fetched the four repository source headers at their immutable commits;
the connector's whole-file blob hashes match the manifest. The
November Calibration source was separately fetched and read in this
review lane, again with the same blob hash.

| Source | Git blob |
|---|---|
| Original `current_and_ward.md` | `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` |
| PR #292 `native_heavy_spin_residual.md` | `077fc4d3bf04a1b9ab7bdcd376d2a9c358a4ad36` |
| `complete_heavy_mass_polynomial_margin.md` | `0178745115361ae7ba320b086b4eeb1d8d71af35` |
| `full_ward_numerator_calibration.md` | `7045cdbdfecc4a2fb134032bbe202d44d89764ef` |
| November QCD `Calibration.lean` | `8302b0a7d1e41c3c48877bc86c54815501490b69` |

The QCD `Matches` definition requires near-profile invertibility and
jet matching of the actual marked/unmarked ratio. The note correctly
does not treat that definition as a signed Majorana physical-current
bound.

## Executable replay

I read the entire verifier and independently ran:

```sh
python -I -B /workspace/scratch/861b797f9e5e/science-next/negative_bridge/output/verify_general_negative_mass_temporal_obstruction.py
```

Observed result: **PASS, 19 exact assertions**, with the proof and
verifier hashes in this review. The symbolic Laurent checks retain
both gamma eigenvalues and check identities valid on their whole
commuting operator span. The finite replay checks algebra and exact
arithmetic. It evaluates no interacting Haar integral and verifies no
continuum limit.

## Acceptance boundary

The canonical scientific score remains `1012/25 = 40.48`. The actual
negative current numerator at `m=-1/2`, compatible signed mass tuning,
and all remaining original B08.3 conditions remain open. The review
does not approve a map split or any conversion of these failed-route
results into completion credit.

## Publication-only manifest binding

The source manifest was subsequently cleaned by removing its five
unpublished `local_input` paths. I read the resulting manifest and
checked that all five repository, commit, source path, Git blob, byte
count, SHA-256, and verification fields are unchanged. The publication
manifest has SHA-256
`55a98085f7e7aaf563b3e7bb2cede859f7c887de501ef87940ebbbe789b73a9a`.
This digest supersedes only the manifest digest in the artifact table.
The proof, verifier, and receipt remain at their reviewed hashes.
Removing local lookup paths changes neither a mathematical statement
nor the source binding or acceptance boundary of this review.
