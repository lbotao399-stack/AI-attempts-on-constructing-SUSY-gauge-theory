# One component with distinct tails and a uniform cover allowance

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0799555f77e1c21626c0978381200282c1bddac6) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6c0cc71442d5636bcf50e7acee07dd853bcdcd60) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For (12.5)–(12.9), §12.2 and (19.1), [Actual](Actual.lean) estimates the signed component after frozen Haar and predictor averaging. Write $f$ for the sum of the minimum connected native cover numbers of the supplied supports. The disjointness and projection hypotheses give $|I|+3|\mathrm{fr}|\le 12l^4(2r+1)^4 f$. On the complex disk with real part at least $M/3$, [Disk](Disk.lean) bounds the Gaussian phase and all positive frozen chart ratios together by the product of the constituent cover charges when $27c^2l^4(2r+1)^4M^{-2\varepsilon}\le\eta$. The component uses the Gaussian part alone because the incoming seed price already includes frozen costs.

For $K>0$, $12K\le R^2$, $0\le x_i\le1$, a length-$n$ ordered word and old set $S$, the unsplit bound in [Estimate](Estimate.lean) is

$$
e^{\eta f}D^n B\left(\prod_i e^{2+8K}x_i\right)e^{-R^2 |S|/(32K)}
\sqrt{(2n)!\,e^{3/4}}\,[4(1+K)(|I|+1)]^n.
$$

The exact added-edge estimates replace $S$ by its union with the new set, $B$ by $B e$ and $D$ by $D'$. With the same two price replacements, the joint exponentially marked bound retains $S$ and uses $2\eta f$ in place of $\eta f$. Every new block has rate at least $R^2/(64K)$ after the marking. [Delay](Delay.lean) pays the sum of these weights for $R=t/(32g)$ and $M=(g_0^2)^{-1}$ uniformly over the comparison band, with the mark bounded above by any fixed polynomial monomial in $\log M$. The disk, projected supports and marginal inputs are separate hypotheses.

[Component](Component.lean) uses the common seed bill from [SeedIntegral](../SeedIntegral/Actual.lean), with the three seed counts at the base output. For $D\le Z(1+f)^q$ the additional $\rho f$ in the exponent absorbs the dimension and derivative powers. At order zero the remaining prefactor is exactly $e^{3/8}$.

These are conditional estimates for one word. The normalized Haar and predictor law is fixed. The hypotheses include the translated fixed-sample estimates, joint measurability of the undifferentiated integrands and the same prices on those suffixes. The argument does not identify every physical support, coordinate, insertion or seed bill, or derive uniform physical derivative rates. Tree averaging, the full regular and flagged hierarchy, connected summation and analytic continuation remain open.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/ComponentBound
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,614 upstream and 19 local modules use 101 library imports. Replay counted 13,685 constants, 6,267 named roots including 45 local, and 50 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `877bcaf55b794b5d2c69e52aa18fda333d21a8252b7c2c7c78c30db4998a237a`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
