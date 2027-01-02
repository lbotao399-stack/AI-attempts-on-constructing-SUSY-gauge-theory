# The frozen logarithm and ordered left derivatives

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 31 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0370e8b1743d656ae3a1bcebc45c4934091e6059) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/75a387ee93116ac8fcc969cd269a7d297c0098d8) · [Internal AI review](REVIEW.md).

[November §10, (10.10), (10.16)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02) · [Centered copies](../AxialCopies/README.md) · [Selected moving window](Native.lean).

## Agreement on the identity sheet

Use the original [profile](Profile.lean) $\chi$, equal to one on $[0,1]$ and zero on $[4,\infty)$. For $U\in SU(2)$ let $a$ be the smooth ambient logarithm of its fundamental matrix. Write $\mathrm{square}(a)$ for the sum of the three squared real color coordinates. At $c,t>0$ the [radial factor](Clip.lean) is

$$
t\,\mathrm{clip}(t^{-1}a)=
\chi\!\left(\frac{\mathrm{square}(a)}{(ct)^2}\right)a.
$$

The local logarithm alone cannot distinguish the identity from the opposite sheet. The [chord factor](Gate.lean) is $\chi(\mathrm{chord}(U)^2/\mathrm{sheet}^2)$ for the fixed [sheet radius](Sheet.lean). For $2ct\le\mathrm{inner}$, the [product](Exact.lean) equals the preceding radial formula on the double sheet radius, vanishes beyond the sheet radius and recovers $a$ at $\mathrm{link}(a)$ for $\mathrm{square}(a)\le(ct)^2$. Its norm is bounded by $2ct$ on all inputs. [Equivariance](Equivariance.lean) and [reversal](Rotate.lean) respect the relative link orientation.

## Motion and costs

[Transfer](Transfer.lean), [ordered products](Product.lean) and [return](Return.lean) change to the Hilbert operator norm before multiplying the unitary letters and change back after the product. [Directions](Directions.lean) uses $j$ separate parameters for the two ordered left variations, with step norms bounded by $D$. For $0<t\le1$, the mixed derivative of the relative frozen logarithm at zero, on the ordered unit directions, is bounded in norm by

$$
(\mathrm{slope}(j)\,\mathrm{orderedRate}(j,D))^j\,
\mathrm{cost}(\chi,j,c)\ t^{1-j}.
$$

The order-zero case is included. [Array](Array.lean) treats simultaneous moving copies. [Constants](Constants.lean) proves equality of the selected affine constants as germs under the original chord bound, the ceiling condition and the stated delay. The moving window derives the frozen prices and still uses admission, inactive paths, row prices, a matching moving array with derivative bounds, direction, radius and scale estimates. The original sector bound and common interacting history remain open at this stage. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) verifies original Git blobs before applying the two specified Lean 4.32 compatibility edits to `FlatPatchGap` and `AxialWitnessGenerator`. It checks a separate digest over the compiled versions. Use an absent directory outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/FrozenLog
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The staged audit and empty-stage trust-zero replay agreed on 825 frozen and 30 local modules, 8,288 constants and 3,613 named roots including 151 local. Both skipped 41 compiler-generated partial recursors. Individual and joint reports matched at SHA-256 `e5ada97818f2759d431d3b3c68a5a509d77591ec6a72e1eac4ea4ba000f44fa2`. Permitted axioms were `propext`, `Classical.choice` and `Quot.sound`.
