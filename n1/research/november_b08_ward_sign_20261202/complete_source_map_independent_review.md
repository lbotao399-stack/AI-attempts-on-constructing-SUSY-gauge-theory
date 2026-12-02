# Independent review: complete canonical and hopping source-map determinants

Task cliff40-16, Wilson–Majorana B08, Issue #150. Human operator: Li Botao. Reviewer: ChatGPT GPT-6 Astra Pro, `/root/acceptance_audit`, distinct from the author `/root/ward_mass`. Current-head attribution is pinned to PR #292 at `510bba3054d5e6e555561947b875ad2d2da67017`.

**Verdict: accepted as an exact finite source-algebra certificate.** The raw canonical, normalized canonical, raw hopping and normalized hopping determinants have the stated values on the complete original source algebra for every `m>-1` and every spatial gauge field. This is an explicit determinant certificate, not a new proof of physical current positivity or of the negative Ward numerator.

## Reviewed bytes

| File | SHA-256 |
| --- | --- |
| complete_source_map_determinant.md | `b040f9387c1da40302559c961ac3acaa8c23e54f3ef44088d3ae35f8d231d296` |
| verify_complete_source_map_determinant.py | `880ba977ab510a100d37ba8d9a592e6f86e5be14accc03ae5c285e1a65029aa3` |
| complete_source_map_sources.json | `6208b8a24a311eb5bbd632c310c70ccee3df08333c6814ae12b47f36330e2ea6` |
| complete_source_map_receipt.json | `9bec8c6cdae65e2638bcd023c966a2ad499fb6d4df0950e0a685e222a458c4d8` |

I independently checked all six source Git-blob hashes against the cached bytes and read the imported source formulas. In particular the complete graded source-transfer blob is `75324f1cb1179284b54652d2eb2dc8f16e2087a5`, the canonical normalization blob is `5505e61ed4326ebadd3e537e5408bbbfdee324da`, and the already-published current-domain theorem is blob `593f72a6af25a2f269276baf11e03be727cd3e24` at the stated current head. The renamed verifier uses the new manifest and hashes the new proof, verifier and manifest filenames correctly.

## Mathematical audit

The exact relation `kappa=1/[2(m+4)]` makes `0<kappa<1/6` equivalent to `m>-1`. The full spatial bounds `(m+1)I<=B_m<=(m+7)I` guarantee positivity of the complete canonical density. The pairing factors are invertible adjoints and retain every Fock state. No invertibility of a many-time physical Majorana matrix is required.

On the entire canonical Grassmann algebra, multiplication by the full quadratic exponential is degree triangular with unit diagonal. Complementary Berezin monomials then supply every coherent matrix unit with its original sign. Their composition therefore has raw determinant of modulus one. The density determinant follows by counting every occupied subset: each one-particle eigenvalue appears `2^(q-1)` times, while the scalar `det B_m` multiplies `2^q` states. The nilpotent pairing generators have trace zero. This gives exactly

\[
 \det F_m^{\rm can}=(\det B_m)^{2^{q-1}}.
\]

On the full Fock matrix algebra, congruence by two factors of `(F_m^can)^(-1/2)` contributes `(det F_m^can)^(-2^q)`. Thus the complete normalized canonical map determinant is

\[
 (\det B_m)^{-2^{2q-1}}.
\]

I also checked the newly displayed hopping identities, including odd degrees. The full Berezin measure contributes `(2kappa)^q`, and a degree-`k` hopping source contributes `(2kappa)^(-k/2)`. Each of the `2q` generators occurs in exactly `2^(2q-1)` monomials. Summing over the complete source basis gives the raw hopping exponent `q2^(2q-1)`. Combining this with `F_kappa=(2kappa)^q F_m^can` gives the normalized hopping determinant

\[
 (2\kappa)^{-q2^{2q-1}}(\det B_m)^{-2^{2q-1}}
 = (\det B_{\rm hopping})^{-2^{2q-1}}.
\]

No source or vacuum normalization factor is missing. The one-mode contact in equation (11) agrees with the original graded source convention: the jointly inserted source differs from the product of separately normalized insertions by `-b^(-1)I`. The map is linear and is not used as an algebra homomorphism. All higher contacts, odd orderings, source degrees and original spinor components remain in the complete map.

## Independent execution

I inspected the refactored implementation and executed

```sh
python3 -I -B verify_complete_source_map_determinant.py --source-cache /workspace/scratch/5efe8a5d4b15/source-cache --json
```

from its directory. It completed with exit code zero and **660 exact rational assertions**: **336 complete source coefficients**, **12 full source-map determinants**, the additional **24 hopping normalization/Jacobian checks**, and **six source-blob checks**, together with the retained contact, Clifford and two-orientation controls. The direct graded Berezin implementation is distinct from the operator-factorization implementation. Nonzero pairing, non-diagonal spatial matrices and all source monomials are included in the stated finite fixtures. The general determinant proof, not an extrapolation from those fixtures, supplies the arbitrary full-slice result.

## Novelty and physical boundary

The live `510bba3054d5e6e555561947b875ad2d2da67017` theorem already proves physical current positivity on `m>-1` by the original complete faithfulness argument. The refactored note explicitly credits that result and does not republish it as a new supplier. Its distinct contribution is the complete canonical/hopping determinant certificate with exact normalization and replay.

The source-map determinant is different from the two-by-two determinant of integrated current readings. Its nonvanishing supplies no lower current correlation rate, no current-matrix error estimate, and no sign at the prescribed running coupling. The original two-history normalization remains `2Z_N^2 p_+ p_-`. No physical field, clover leaf, thermal orientation or independent history is replaced by this one-slice algebra calculation. B08.3.3, mass-root conditioning and the compatible critical trajectory remain open. No ledger change, score increase or Lean verification is claimed.
