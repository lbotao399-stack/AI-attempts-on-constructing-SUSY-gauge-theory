# Global frame growth and measurable original predictor tags

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 2 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/75a8ba4307c1e26dda7de57dbbca22bdb892ee7c) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a1b083359315a86548ce5be002c01087adbc25fa) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For the pair average of November §§7.1 and 8.7.2, [RowSymmetry](RowSymmetry.lean) covers both the zero quaternion mean and a unique nonzero projection. Keeping the frozen self term, [Cancel](Cancel.lean) uses reversal of order labels to cancel the two endpoint variations. The [exact trace increment](Remainder.lean) leaves a triple product. [RowBound](RowBound.lean) bounds every row and column by $10p_0\delta_F^2$ by transporting a comparison frame from an arbitrary other row.

Write $W$ for the array of ordered pair words and $h$ for a global minimum. The comparison frame must dress every word to chord at most $\delta_F$. Orders have nonnegative unit total weight, equal weights under the reversal bijection, and identity diagonal words. For $d_i=g_i h_i^{-1}$ the [pivot average](Pivot.lean) gives

$$
(1/2-20\delta_F^2)\sum_{i,j\in D_y}r(d_i d_j^{-1})^2
\le \mathrm{totalCost}(W,g)-\mathrm{totalCost}(W,h).
$$

Here $\mathrm{totalCost}$ is the original Lean sum of squared chords, $2p_0^2 F_y$ in the November convention. If the coefficient is positive, [Unique](Unique.lean) fixes the minimizer uniquely at a prescribed root. For a second array $V$ with $\mathrm{totalCost}(V,g)\le\mathrm{totalCost}(V,h)$, [Stability](Stability.lean) bounds the same pair sum multiplied by the **square** of the coefficient by four times the order-weighted sum of squared distances between the two arrays, without a small-field condition on $V$.

[Paired](Route.lean) specifies the strict numerical condition, empty self paths, endpoints and label reversal. [Rooted](Rooted.lean) specializes the argument to the successful original raw frame test. [Frame](Frame.lean) proves continuity there by projecting from the compact frame space. The [connector](Connector.lean), [selected bond](Predictor.lean) for $\delta_Q\le 1$, [axial eligibility](Eligible.lean), [tag weights and relative likelihoods](Weight.lean) are Borel for each complete tuple, including fallback at equality.

Of the 21 new upstream files, eight have checked compatibility changes. These adjust unused instances and proof steps, use the identical existing site abbreviation, and import the fine-center core in place of the full replica module. Strict checks required a separate plaquette-continuity lemma after a direct proof exceeded the elaboration limit. Physical geometry, availability of eligible tags, analytic derivatives, gauge covariance and integration remain separate. The result gives no normalization after moving-field substitution and no grade change.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the explicitly listed upstream compatibility changes in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/NativeTags
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,753 upstream and 23 local modules use 125 library imports. Replay counted 15,153 constants, 6,932 named roots including 60 local, and 51 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `e0dc5cd69ae98ffa7fe30bd040d3de03b6d61a0648784bc3816b4669ad57a668`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
