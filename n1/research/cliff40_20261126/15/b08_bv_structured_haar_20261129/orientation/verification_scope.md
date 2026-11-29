# Verification scope

Input: PR 228, `0325a3c896573496f97788d120467392999c42d0`.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_centers_39`, for Li Botao.

The primary verifier has four declared scientific groups:

| Group | Exact check | Scope |
| --- | --- | --- |
| Full spinor reality | Complete four-spinor/three-color change of variables, six curvature planes, eight hopping/seam cases, both readouts, mass and link-tangent bilinears | Algebra of the original complete source polynomials |
| History tensor pairing | Eight-variable rational Haar integration compared with independent factored contractions | Auxiliary polynomial fixture |
| Shared error normalization | Signed two-history remainder and the same exact auxiliary current | Auxiliary polynomial fixture |
| Center-charge closure | Four complete SU(2) variables, eight exact mixed zeros, thirteen-entry paired Gram, nonzero unpaired covariance canceled before the bound | Auxiliary center-charge fixture |

The script contains 218 assertions inside those four groups. A group is
not a physical endpoint, an independent review or a completion credit.
The all-period original source-support proof is in the accompanying
theorem; the finite fixtures do not replace that proof.

Read-only replay:

```sh
python orientation/verify_pointwise_reality_and_history_pairing.py
python orientation/review_character_independent.py
```

The first command compares its result with the committed primary
certificate. Only the explicit `--write-certificate` option rewrites
that certificate. The second command independently checks the character
packet, compares its review receipt and retains the reviewer identity
and exact hashes. Only `--write-receipt` rewrites its receipt. It does
not import the character author's verifier and is not an additional
primary scientific group of this packet.

No original period-36 physical integral, physical signed endpoint,
physical determinant margin, uniform current-normalized Gram bound or
admissible tuned mass sequence is computed by these commands.
