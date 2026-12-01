# Independent source review: every-history filters and complete alias budgets

**Decision: accepted as a bounded source-mathematics reconstruction, after one source-attribution correction.** This review does not certify completion of the fresh Lean replay or of the remaining Laurent continuation and coefficient estimates.

- Task: `october-pure-reproduction`, [Issue 112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112).
- Human operator: Li Botao.
- Author of the reviewed unit: ChatGPT, GPT-6 Astra Pro, `/root/ym_proof_understanding`.
- Independent AI reviewer: ChatGPT, GPT-6 Astra Pro, `/root/pure_ym_replay`.
- Review completed: 25 November 2026, 13:56 UTC.
- Project input: `682f6360f0271a86f725d44f710d76970e974520`.
- Committee source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, `submissions/openai-20261028`.
- Standalone comparison: `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`.

## Frozen accepted files

| File | SHA-256 |
|---|---|
| `understanding/all_history_filter_alias_derivation.md` | `064e98ad3de60e4c84c137a5409df5efc1efd90b071cae9b6ba7e204547138e2` |
| `understanding/all_history_filter_alias_source_registry.json` | `3161d7270c67d4addf95a414c6d9ce2ff1876ee24755e21f0ece41d30693924a` |
| `understanding/all_history_filter_alias_registry_check.json` | `ebcb922ea3b5b8289cfb061045a6a65619a250688aaad0077ec8340d565bbdcc` |
| `review/all_history_filter_alias_registry_independent_result.json` | `ebcb922ea3b5b8289cfb061045a6a65619a250688aaad0077ec8340d565bbdcc` |

The submitted note had SHA-256 `4adbbff102df8367becc24f1ad580057ee90a3ed939e856bd27d90f022fd0ef1`. Section 7 initially attributed all its declarations to `AliasWeights.lean`; its odd-side reversal is supplied by `decay_negate` in `Reserve.lean`. I reported this before any edit. The author corrected that sentence and added the exact `Reserve.lean` link. No formula, proof, registry entry, or scope claim changed.

## What I independently checked

I read the complete derivation and the complete critical original files `Aliases.lean`, `AliasWeights.lean`, `Chip.lean`, `Lines.lean`, `Train.lean`, `Feed.lean`, `Reserve.lean`, and `Moderate.lean`. I also checked the underlying site, centered-lift, momentum, alias and patch definitions, and the stated consumer interfaces in `Bend.lean`, `Heart.lean`, `Glue.lean`, and the Laurent files. The source checks used the pinned local committee source, with whole-file archive comparisons rerun separately.

1. **The common constants precede history specialization.** `Moderate` and `Firm` choose one positive thickness and bound for the full index type. `Train j` allows every finite history with `j ≤ P.J ≤ j+1`; `RG.Patch` supplies `P.J ≥ 4`, odd `P.L`, and `P.L ≥ 3`. The note correctly fixes `j` before its estimates. It does not claim uniformity in unbounded `j`, constrain the physical torus to odd side, or restrict the history length.

2. **The line estimate keeps coefficient one.** I checked the separate `chip z = 0` branch of `rail_bind`, the centered-average identity, and the actual proof of `principal_plank`. The proof first obtains

   \[
   \|\mathrm{plank}\ M\ z-1\|
   \le \mathrm{meter.high}\,\mathrm{domainRadius}\,M/L,
   \qquad
   \mathrm{plankMin}\le\|\mathrm{plank}\ M\ z\|.
   \]

   Multiplication by the positive exponential gives exactly

   \[
   e^{-\mathrm{plankCost}M/L}
   \le\|\mathrm{plank}\ M\ z\|.
   \]

   No fixed prefactor is lost at each history step. The `Tracker` proof uses the divided slope on the full disk of radius `3π/2`, including its nonzero value at the origin, and excludes every nonzero exponential period by its norm. Its chosen constants remain existential source constants.

3. **The history induction has the exact mass ratio.** I checked the two possible exponents `P.J-j = 0` and `P.J-j = 1`. With the source-local `K = P.L * v.mass`, `3*v.mass/L ≤ K/L` yields

   \[
   4+8/3=20/3\le8.
   \]

   The upper and negative-exponent lower inductions therefore retain `8*zone` and `8*plankCost`. The resulting principal lower exponent is exactly `-(4*j+8)*plankCost`; the full alias upper constant is `B^(4*j)*exp(8*zone)` times the complete product decay weight.

4. **Every centered alias and all four factors remain.** I checked both odd-side centered intervals, the complete mixed-radix bijection, and the exact nested-alias identity. The product-sum bound uses injectivity of each centered representative and then four finite product factors. It does not multiply a worst-case bound by `L^4`. The supplemental numerical estimate is valid:

   \[
   1+2\sum_{i=1}^{\infty}(i+1)^{-2}
   \le1+2\sum_{i=1}^{\infty}\bigl(i^{-1}-(i+1)^{-1}\bigr)=3,
   \]
   \[
   \left(1+\sum_{i:\mathbb Z}'\mathrm{priceAxis}\ i\right)^4
   \le4^4=256.
   \]

   The note labels this numerical estimate as rederived arithmetic, and preserves the original source's series witness.

5. **The reciprocal collar has the correct domain and coefficient.** I checked the scaled `seedQ` cancellation, the four-term upper bound for `blow`, and the real lower bound on a nonzero alias using an axis attaining `grade`. `Moderate.kept` uses the original supremum norm on `Momentum`: `dist p (rpart p) ≤ r`, and the ball of radius `η/2` stays in the original cube. The Schwarz estimate is applied to the entire scalar function on that ball, with image radius `2*C*w i`. Thus its variation is at most `(c/2)*w i` when `r ≤ c*η/(8*C)`. Substituting the explicit upper and lower witnesses gives exactly

   \[
   \frac{(\mathrm{meter.low}\,\pi/4)^2(\pi/4)}
        {32(\mathrm{meter.high}\,2\pi)^2}
   =\frac{\mathrm{meter.low}^2\pi}
          {8192\,\mathrm{meter.high}^2}.
   \]

   This is a valid explicit witness for the source implication, not an assertion that an unspecified existential choice is definitionally that number. The zero alias is excluded from this inverse estimate. Real ellipticity is not used to assert absence of a complex zero without the common-collar argument.

6. **Counting normalization, zero alias and every earlier noise are intact.** The `shuttle` normalization is exactly `mass^(-2)` for the complete `mass^4` alias sum. `bind_feeds` uses the complete radix bijection and periodicity, with all signs and both `yen` factors retained. The `nozzle` is a list, and its sum retains multiplicities. Its price recurrence is exactly

   \[
   \mathrm{tapMoney}((\mathrm{hop}\ P\ h\ h'\ v).\mathrm{nozzle})
   =1+(P.L)^{-2}\mathrm{tapMoney}(v.\mathrm{nozzle}),
   \]
   \[
   1+2/3^2=11/9\le2.
   \]

   The `noise_budget` proof obtains its feed bound once for `Train j × Axis`, before induction over the list. The high-alias, feed, noise and drain estimates retain their full multipliers. The final drain bound follows with the displayed factor `512*B^(8*j+2)*exp(16*zone)` and the bracket containing `(meter.low*zone)^(-2)` and the literal penalty inverse norm. The zero alias is separated algebraically using `blow_zero`; totalized inverse at zero is explicitly distinguished from the regular harmonic values of `pulse` and `vault`.

## Independent registry execution

Executed:

```sh
python3 -I -B understanding/verify_source_registry.py \
  --source-root /workspace/scratch/6d835fcd6675/ym-replay/openai-20261028 \
  --archive-root /workspace/scratch/9d222de56083/ym_archive/OpenAI-YM-20261028-main \
  --registry understanding/all_history_filter_alias_source_registry.json \
  --output review/all_history_filter_alias_registry_independent_result.json
```

Result: **PASS**, 19 whole source files, 308 exact declaration locations, 19 archive comparisons, and 354 referential supplier edges; lexical negative controls passed. The registry records 87 definitions/contracts, 213 inspected proof bodies, and 8 explicitly retained imported contracts. The independently generated receipt is byte-identical to the author's receipt.

These are lexical and whole-file identity checks. They do not elaborate Lean, establish the semantic validity of every listed supplier edge, resolve namespaces, or authenticate a remote Git history. This review is a separate reading and mathematical check by another AI agent, not external human refereeing or a second formal implementation.

## Accepted boundary

The accepted result is the displayed uniform scalar filter, alias, reciprocal and earlier-noise calculation, with the original full field-space consumer preserved in the companion metric derivation. The unit explicitly retains the global Laurent overlap/gluing and contour/Fourier reconstruction at its frontier, and imports the general compactness, divided-slope, exponential-zero, series and Schwarz library theorems it identifies.

At the last replay observation during this review, 13:56:27 UTC, the original official `all` remained running, with 2,407 freshly built project modules, 47 source warning lines and zero errors. None of this review's acceptance language asserts that the source build, 43 review modules, native Comparator endpoints, or supplementary audits have completed.
