# Physical protectors for bounded products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/987ab7c73226ecca1382f16e40ede0a80d4bfec4) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/736ab57f595e4b6d4184933e6bee2aa9f6030c91) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). The hard extension on pp. 139–141 and 153–156 now gives a whole-space estimate for the finite protected products below. The ordered derivatives are derivatives of the physical signed integral with the selected moving Mayer factors.

## Support and exact insertion

For each occurrence the plan records its form, width \(c>0\), held group inputs and free noise inputs. The coefficient can read only these inputs. The union of the group lists is precisely the held set. Different occurrences can use the same link.

On a displacement \(v\) take the smooth radial transition in \(|v/t|^2\) from \(c^2\) to \(4c^2\). It equals one through \(ct\), vanishes from \(2ct\) on and has modulus at most one. Write \(P\) for the product over one occurrence's held list. The two protected values are
\[
 zP,\qquad \exp(-zP)-1.
\]
Multiplication by the intact chart product makes the extension exact if twice the chart width is strictly below each protector width. A wider hold cutoff with width strictly above twice each protector width equals one on a neighborhood of the contributing displacements. The nesting lemma applies to closed support.

For each nonzero product the actual displacement of every held link has maximum norm at most \(2ct\) for a corresponding occurrence. Requiring \(2ct\) at most the chart collar radius therefore proves the inner support condition on the entire array. The delay lemma establishes the collar inequality for each fixed positive width at sufficiently small \(t\).

## Ordered derivatives

On returning a held link, the new mean cancels before differentiation. Its actual displacement is the translated old one. The physical velocity bound carries one \(t\) at every positive order and pays for \(t^{-1}\) in the profile. One compact derivative bound works through the prescribed order independently of the array. Rates add across lists and factors. The respective value prices are
\[
 \lVert z\rVert,\qquad \lVert z\rVert\exp\lVert z\rVert .
\]
The marked exponential argument retains the full coefficient even at zero. An exponential ceiling enters its derivative rate. No value constant is charged for each unvaried protector.

The admitted stage proves integrability near the ordered word, the successive derivative identity and both aggregate bounds of the observed integral on the full array. Hypotheses retain central measurability, the joint pointwise bill, exponential ceilings and the implication from simultaneously nonzero coefficients to each requested old tail event. The latter is empty for an empty old set. Physical stencil completeness beyond the declared plan, actual seed and owner caps, the remote companion expansion and the remaining factors of (12.9) need further work. There is no all-stage RG or score claim.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ProtectedIntegral
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,385 upstream and 16 local modules use 101 library imports. Replay counted 11,426 constants, 5,461 named roots including 63 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `2abb9f55c6bed00b6ba926985968dd4add751fe8c631996dcde45523a806c40a`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
