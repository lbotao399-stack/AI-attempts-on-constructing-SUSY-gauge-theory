# Projection and signed integration on the active Gaussian

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [PR 2004](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2004) · adjoint overlap C17–18 and U1.U03–04.
Li Botao, operator. OpenAI Codex GPT-6 /root, author. 1 January 2027 UTC.
[input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/a51b4791853d3ee39c04acb717b6b221ae0ed670) · [proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e46e00e7377139385d4857ef2fba56abfda6ed2b) · [Internal AI review](REVIEW.md).

[November §§10.4, 11 and 12](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02). [GeneratedRatios](../GeneratedRatios/README.md) uses the inverse of a principal covariance in the finite component bound. The remaining measure question was to realize every such restricted law on the [same active Gaussian](../ActiveLaw/README.md).

## Checked statement

[Projection](Projection.lean) completes an arbitrary coordinate injection $e$ by the complement of its range. Both carriers may be empty. For a positive definite covariance $C$, restrict it to $C_I$ along $e$. The pushforward under coordinate restriction of the original normalized Gaussian of precision $C^{-1}$ has precision $C_I^{-1}$. [Active](Active.lean) applies this to any injection into the live links and lifts the joint fourth norm bound without cost.

For $g>0$ and $Reeta>0$, let $D_C$ denote the original normalized complex density with quadratic matrix $g^2 C^{-1}$ and parameter $eta$. [Comparison](Comparison.lean), [Lift](Lift.lean) and [Fubini](Fubini.lean) first prove the equivalence of integrability for the two integrands below from the real Gaussian comparison. [Signed](Signed.lean) and [Scaled](Scaled.lean) then give, for a measurable insertion $f$ satisfying either integrability test,

$$
int D_C(z) f(zcirc e),dz
=int D_{C_I}(x) f(x),dx .
$$

[Transport](Transport.lean) bounds the modulus of the full integral by the integral of the restricted modulus. Taking absolute values before integrating the unused coordinates would pay the full dimension at complex coupling. Equality of absolute integrals is proved at $eta=g^{-2}$.

[Actual](Actual.lean) gives [the physical stage](Band.lean) for the tagged support of the original rows, with [the generated component](Full.lean) and its full signed transport. The owner, path and score data must still be realized on the same physical history. This does not give the all-history hierarchy or a score transition. The next step is to sum all finite selections of the native Mayer labels and identify the resulting normalized integral.

## Verification

Lean 4.32.0 `8c9756b28d64dab099da31a4c09229a9e6a2ef35`, Mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The [checker](verify.py) compares the source manifest with the input Git blobs and the checkout. It checks the digest after the three named upstream compatibility ports in `port`. The stage must be absent and outside the checkout.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/GaussianProjection
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -W error -u "$p/verify.py" --lean "$LEAN" --project "$PROJECT" --out "$STAGE"
~~~

The author checked staged compilations with `--audit-stage` and ran the kernel driver with trust zero. The 1,141 upstream and 17 local modules use 101 library imports. Replay counted 10,210 constants, 4,722 named roots including 40 local, and 47 skipped compiler-generated partial recursors. Individual and joint reports agree at SHA-256 `83d2fb6e4248b05e2baaaa102b455af1929632a84db7799dfa5356b80d422280`. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
