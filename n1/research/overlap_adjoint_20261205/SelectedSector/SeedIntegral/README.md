# Signed compulsory product and mixed protection on the full Gaussian space

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/441567a4ce48e1a3648231871141c5e0c5507d83) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a1d7fe75e29250d68f944ba7b2976d60dba49b83) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). For pp. 152–156, (12.5)–(12.9), fix one regular component, its frozen links and its tag sample. The input has a common neighborhood for each ordered word of length $0\le n\le N$. All seven fields of the owner reading are evaluated on the same moving Gaussian argument. The actual compulsory multiplier retains the derivative rate $Z$ and the value price
$$
 \exp\!\left[-\frac{\delta\,c}{4}(t/g)^2
 (|S_f|+|S_n|+|\operatorname{Bad}(V)|)\right]
$$
with $\delta$ from the comparison band and $c$ the positive energy reserve in the choices. The exponent counts the original labels, including different labels at the same site.

[Standalone](Standalone.lean) permits the seed alone to protect the held set. [Joint](Joint.lean) and [Actual](Actual.lean) use the seed, every selected ordinary coefficient, the entire ratio product, and one normalized complex Gaussian. [Combined](Combined.lean) gives whole-space integrability near the word origin, the signed uncut derivative as the integral of the returned jet, and both absolute bounds. The precision uses the inverse **after** compression of the covariance. The effective parameter on return is $\beta g^2$.

The finite sum of principal and companion integrals is exact throughout the neighborhood. The successive derivatives agree at the center. Branch bounds use the union of old and newly marked physical edges. The sum marked by any real $\mu$ counts each fresh edge once. Only the split estimates pay the extra $\exp(1)$.

The full plan covers every held link. In any occurrence, omit a cutoff when its argument is read by a live required broad profile within $304r$ and its plateau contains that profile's support. [Redundant](Redundant.lean) includes equality of the radii. [Equal](Equal.lean) keeps the actual coefficient arguments and every ordered guard read, including inside a nonlinear exponential. When the mandatory factor vanishes, the identity uses multiplication by zero. The derivative rates and chart-fit tests still use the full plan.

Inputs include the physical identification of moving profiles, row jets, stage energy data and readouts, the local comparisons and budgets, the identified cylinder, window supply and ratio estimates, and the coefficient bill and event implication. The exclusion proof may use a sample-dependent zero neighborhood only at the central jet. Realization of all inputs, the outer frozen and tag averages, the full uniform (12.9), interacting RG and scoring remain open.

During development the first source check rejected a stale axiom query for a deleted declaration. The query was removed and every remaining named declaration checked.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/SeedIntegral
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,578 upstream and 19 local modules use 101 library imports. Replay counted 13,515 constants, 6,163 named roots including 39 local, and 48 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `b26e08889cdfc914ede80b7b20288c7af432ec700c74186402195b4d65792f27`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
