# The moving principal marginal and its ordered density score

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fb678455d53cc279be22249e510dcf5eade9c598) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/62dfe2a537cd1d4b18c8ea51ce681b7b07dfcc1f) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [Actual](Actual.lean) supplies the [stage](Stage.lean) on the selected support, including a sector detected by a nonzero ordered derivative. The output, frozen offset data, selector policy and mask are those of [RatioDerivatives](../RatioDerivatives/Actual.lean).

For a compatible injection of all three colors of each link, let $I$ be the real coordinate set and $s$ the held links. Given a set $X$ of projected sites containing the coordinates and the anchor, let $d$ be its minimum connected $r$-ball count. [Geometry](Geometry.lean) gives

$$
3|s|\le |I|\le d(2r+1)^4\,12l^4,\qquad
\tau\le ((2r+1)(1+d))^P .
$$

The [principal covariance](Matrix.lean) is restricted before inversion. [Mean](Mean.lean) uses the selected displacement. [Copy](Copy.lean) keeps internal links constant and varies crossing links at their parents. On the supplied protected domain, [Return](Return.lean) fixes the held group values and all free Gaussian blocks on one neighborhood for all arguments.

With $C$ this principal covariance, $z'$ the transported position, $j_i$ the Haar densities and $p$ the normalized Lebesgue density, [Literal](Literal.lean) and [Scale](Scale.lean) prove the identities used in (12.6),

$$
f = \frac{g^{-3|s|}}{\prod_{i\in s} j_i}p_{g^2 C^{-1},\beta}(z'),\qquad
p_{g^2 C^{-1},\beta}=p_{C^{-1},\beta g^2}.
$$

The second equality includes the complex partition integral. Here $g>0$ and $\Re\beta>0$. The positive comparison law uses $\beta g^2=1$. The center Jacobian cancels exactly on return.

For $n\le N$, [Score](Score.lean) proves $f(V)\ne0$, regularity in the original ordered directions and the pointwise estimate in (12.7), with $D$ the explicit `scoreRate`,

$$
\left|\frac{\partial_{h_1}\cdots\partial_{h_n} f(V)}{f(V)}\right|
\le D^n\left(1+\sum_{i\in I} z_i^2\right)^n.
$$

[Supply](Supply.lean) also provides the motion, a smooth representative of the density quotient, and for $N\ge1$ nearby derivative bounds with any strictly positive Gaussian reserve. The coordinate roster, protected set and physical premises are inputs. A uniform neighborhood radius is unnecessary. Identifying every actual protector, integrating the full differentiated component in (12.9) and supplying the all-stage recursion remain open. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/MovingWindows
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,332 upstream and 17 local modules use 101 library imports. Replay counted 11,149 constants, 5,292 named roots including 56 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `46babf5355856fa0952ed02c84fa3a3c36b820a44076fccfc4c945dbc3588eb1`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
