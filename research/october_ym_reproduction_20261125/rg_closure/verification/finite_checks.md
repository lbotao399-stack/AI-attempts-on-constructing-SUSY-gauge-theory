# Exact checks of the factorials, cancellations, and repeated addresses

Task: [Issue 112](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112), `october-pure-reproduction`. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `/root`. Input project commit: `b2ba9e673f985dfd852b977a58725540593ff1a6`. Source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`, October submission. These are exact finite checks and an explanation of the combinatorics; they are separate from the full Lean replay and from the analytic physical-input estimates.

## 1. The factorial payment can be checked without the source implementation

The source's `Fin m` is a set with `m` elements; `Option (Fin m)` adds its distinguished root. Its `children p i` counts the children assigned to vertex `i` by the parent map `p`. Grouping the maps by their complete list of child counts gives

\[
\begin{aligned}
\sum_{p:\operatorname{Fin}m\to\operatorname{Option}(\operatorname{Fin}m)}
\prod_{i:\operatorname{Option}(\operatorname{Fin}m)}
  (\operatorname{children}(p,i))!
&=m!\binom{2m}{m}\\
&\leq m!\sum_{i=0}^{2m}\binom{2m}{i}\\
&=m!\,4^m.
\end{aligned}
\]

For each fixed list of child counts, the multinomial number of maps cancels the product of child factorials and leaves `m!`. There are exactly `binom(2m,m)` such lists, since `m` children are distributed over `m+1` vertices. This is the content of `Trees.total_fanout` and `Trees.parent_fanout`; it includes all parent maps, so admitting only the ranked maps needed for trees cannot increase the nonnegative sum. [Parent.lean][parent]

The independent program enumerates each parent map explicitly:

| `m` | Parent maps enumerated | Sum of child-factorial products | `4^m m!` |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 2 | 2 | 4 |
| 2 | 9 | 12 | 32 |
| 3 | 64 | 120 | 384 |
| 4 | 625 | 1,680 | 6,144 |
| 5 | 7,776 | 30,240 | 122,880 |
| 6 | 117,649 | 665,280 | 2,949,120 |
| **Total** | **126,126** | — | — |

The closed identity is justified by the counting argument above. The enumeration independently checks its implementation for precisely these seven values.

## 2. Sum the graph signs before taking the absolute value

The October `coefficient` is the signed sum over all connected subgraphs of the actual incompatibility graph. Vertices are numbered occurrences, so repeated occurrences of one address are distinct vertices with exclusion edges between them. The source's `blocked` includes same-address incompatibility explicitly. [Ursell.lean][ursell]

For five mutually incompatible occurrences, exhaustive enumeration gives:

| Number of edges | Connected graphs | Signed contribution |
|---:|---:|---:|
| 4 | 125 | 125 |
| 5 | 222 | -222 |
| 6 | 205 | 205 |
| 7 | 120 | -120 |
| 8 | 45 | 45 |
| 9 | 10 | -10 |
| 10 | 1 | 1 |

Thus

\[
125-222+205-120+45-10+1=24,
\qquad
125+222+205+120+45+10+1=728.
\]

The source's tree bound is satisfied as

\[
|24|\leq125.
\]

Replacing the absolute value of the signed sum by the sum of absolute graph weights would instead require the false inequality `728 <= 125`. The cancellation in `Graph.pay` is therefore indispensable to this particular bound. [Graph.lean][graph]

The verifier enumerates **all 1,099 simple incompatibility graphs on one through five labelled vertices**, and all **59,809 edge-subset cases** over them. For each graph it calculates the signed connected sum, the number of spanning trees by enumeration, and an independent exact determinant of the corresponding Laplacian minor. Every tree bound and every tree-count comparison passes.

## 3. Repeated occurrences are required by the exact logarithm

The source divides the `m+1`-occurrence cluster by `(m+1)!`. For a single address, the incompatibility graph is complete and its signed coefficient is

\[
(-1)^m m!.
\]

This identity also has a direct all-arity proof. Decompose each graph by the connected component of its distinguished root. The signed sum over the exterior graph vanishes whenever the exterior has at least two vertices, because its unrestricted edge sum contains a factor `1-1`. For `m+1` vertices, only an empty exterior or one exterior vertex survives; the latter vertex has exactly `m` choices. Thus the complete-graph coefficient at arity `m+1` is `-m` times the coefficient at arity `m`, starting from `1` at arity one, which proves the displayed factorial identity by induction.

Consequently its complete contribution at that arity is

\[
\frac{(-1)^m m!}{(m+1)!}\,w^{m+1}
=\frac{(-1)^m}{m+1}\,w^{m+1}.
\]

For `|w|<1`, summing every arity gives precisely

\[
\sum_{m=0}^{\infty}\frac{(-1)^m}{m+1}\,w^{m+1}
=\log(1+w).
\]

This is already enough to see why summing only distinct addresses would fail: with one address it would give `w` and lose every higher term. The source's rooted occurrence bound uses `m!`, whereas the unrooted logarithm uses `(m+1)!`; neither denominator can be replaced by the other. [Clusters.lean][clusters] · [Log.lean][log]

To test the full multiplicities independently, the program uses two algorithms:

1. It enumerates every compatible *distinct-address* subset to construct the exact finite gas polynomial, then calculates every coefficient of its formal logarithm through total degree eight using rational polynomial multiplication.
2. It calculates each connected-graph coefficient from the root-component decomposition of all graphs. The multiplicity for choosing the root's component is calculated with integer binomial coefficients, retaining all repeated occurrences. It divides by the product of the repeated-label factorials, which is exactly what remains after summing the ordered tuples and dividing by the total arity factorial.

Every coefficient, including zeros, is compared. There are **75 models**: all simple incompatibility graphs on one, two, three, or four labelled addresses, with same-address incompatibility in every model. This gives **33,024 exact coefficient comparisons**. For arity at most five, **8,485** of those comparisons are also checked against the independently exhaustive edge-subset enumeration in Section 2.

The full coefficient tables retain the address multiplicities, integer connected coefficient, numerator and denominator of each logarithmic coefficient. They are in [coefficient_tables.json.gz](coefficient_tables.json.gz). The summary, complete parent-map histograms, and data hashes are in [exact_combinatorics.json](exact_combinatorics.json).

Each model is also evaluated at the explicitly listed signed rational weights. These are finite diagnostic controls, not physical activities from a Yang–Mills block. The test does not infer the applicability of `Ready`, `Bikes`, or the physical Gaussian estimates from these examples.

## 4. What this establishes about the closure calculation

The preceding checks independently test the factor `4`, the order of cancellation and absolute values, and the logarithmic factorial normalization used in the analytic derivation. The separate derivation retains the actual support weights, derivatives, regular activity budget, forced activity budget, and physical suppliers.

At the source's admitted ratio `1/2`, the exact geometric calculation is

\[
\sum_{j=m}^{\infty}\left(\frac12\right)^j
=2\left(\frac12\right)^m.
\]

This explains the regular bound's factor `2` once the hypotheses of the analytic theorem have been supplied. The forced-budget arithmetic multiplies the source's factor `10` by its restoration factor `2`, giving `20`; its exponential warning weight remains intact. Neither elementary calculation proves that a physical block satisfies the hypotheses.

## 5. Reproduce

From this directory:

```sh
python3 -I -B verify_exact_combinatorics.py --output /path/to/new-results
```

The program uses only Python integers and `fractions.Fraction`; there are no floating-point tolerances. It writes a deterministic compressed table and a summary containing the program hash and both compressed and uncompressed data hashes. This is a finite mathematical verification, not a Lean theorem check, a fresh full October replay, or an award of supersymmetric construction credit.

[parent]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Parent.lean
[ursell]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Ursell.lean
[graph]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Graph.lean
[clusters]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Clusters.lean
[log]: https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Push/ABSOLUTE_SUMS/Log.lean
