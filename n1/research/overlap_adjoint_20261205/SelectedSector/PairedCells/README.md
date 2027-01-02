# Absolute variation of massless spectral assignments

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/82488ef323513408d51a51bb5ce52c148cb33a22) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2e35459f9601445d2a38240c2571be4947777bd2) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). On an even lattice take the original massless U01 ordered word at $k$ positions, at a field with nonzero gauge density. Label the eigenvalues of $D^\dagger D$ by an arbitrary function to a finite set. A cell is the whole orthogonal projection for one label. Equal eigenvalues stay together.

## Which assignments survive

[Reflection](Reflection.lean) applies an independent sign to each cell. The resulting matrix preserves the charge bilinear form and the massless Majorana bilinear form. Its determinant is one, by the Pfaffian of the charge form at unit mass. This argument works even where the massless vacuum vanishes.

[Squares](Squares.lean) splits every ordered row into its cell projections. Summing the projected words over all assignments recovers the given word. A nonzero summand is fixed by the product of the signs of its labels, for every sign choice. In particular each used label occurs an even number of times.

[Count](Count.lean) pairs the first position with each possible matching position and deletes both. Pairing possibilities give an upper bound, since a given assignment can occur more than once. Each selected pair costs one Cauchy–Schwarz inequality in the labels. Define the pairing count by $1$ at degree zero, $0$ at degree one and multiplication by $k+1$ from degree $k$ to $k+2$.

## Absolute variation at zero mass

For the [comparison basis](../ModeProduct/README.md) at any positive row scale, the cell projections commute with the change of basis. Parseval therefore recovers the transformed row norm exactly from the sum of its projected squares. [Mixed](Mixed.lean) then optimizes the product over the row scale.

At any $j$ unrestricted positions bound the Euclidean row norms by $B_i$. At each other position require the row to be $fD$ with $\|f\|_2\le B_i$. For assignment $b$, write $W(b)$ for the undivided projected word without the gauge density. With the fourth roots $w_i$ of Gram eigenvalues in increasing order and with multiplicities, for $j\le N$ the estimate is

$$
\sum_{b\in\mathrm{ordered\ assignments}} |W(b)|
\le
\left(\prod_{\substack{j<i\le N\\\mathrm{Gram\ modes}}}w_i\right)
\left(\text{pairing count at degree }k\right)
\prod_{i\in\mathrm{source\ positions}}B_i .
$$

The optimized product is zero for $j>N$. Every assignment vanishes if the nullity exceeds $j$. Any joint multiplier of modulus at most one is permitted inside the sum of words.

No factor counts the cells. The absolute value is outside each full projected word. Cancellations among contractions sharing the same ordered labels are retained. This does not give an absolute sum over separately marked Wick plans or a cutoff-uniform bound for unrestricted rows. No grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/PairedCells
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 2,052 upstream and 4 local modules use 128 library imports. Replay counted 20,466 constants, 8,285 named roots including 43 local, and 55 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `78b5779661760d32c0688f0ec0c792632474f29ba41935c273ea6752561c817b`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
