# Ordered products of localized charges on the original local domain

For task #305, adjoint overlap. This is the conditional operator step in
[Operators, Theorem 4 and Corollary 1](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md)
and [Norm charges, Theorem 2 and Corollary 2](../overlap_adjoint_20261205/overlap_norm_charges_dec26.md).
It addresses the product and limit parts of F02 and F05 and uses the single-field action relevant to F06.
No change to an assessment is proposed.

## Exact statement

[ProductClaim.lean](ProductClaim.lean) imports only [GoT.Defs](../gap_of_theory_20261227/GoT/Defs.lean).
For each theory, take a real exponent $p\ge2$, $R_0\ge3$ and
$R_{n+1}\ge\exp(R_n^{2p})$. Use one compact spacetime test $g_n$ at
each index for every row, in the original spin frame. Let $w$ be a finite
ordered list of distinct **positions**. Labels, spin indices and fixed factors
can repeat. A subset $S$ marks the moving charge positions. Fixed factors
belong to the complex span of words in compactly smeared fields, including
the identity. For every $v$ in the original `Theory.localVectors` and every
$k$, there are $C\ge0$ and $N$ such that

$$
 \|(1+H)^k(w_s-w)v\| \le C R_{\min_{j\in S}s(j)}^{1/2-p}
$$

for **all** assignments $s$ injective on the nonempty $S$ with each $s(j)\ge N$
there. The global word $w$ has the corresponding $Q$ or $\bar Q$ in those slots.
The theorem allows unused positions in $S$, which can only weaken the bound.
With no moving positions the words agree identically.

[UniformConclusionProof.lean](UniformConclusionProof.lean) proves
`LocalCharge.exchange_on_core : LocalCharge.UniformConclusion`.
The only input predicate is `SingleData`. It contains the schedule, compact
support and a linear diameter bound in the spacetime diamond, the single-field
localized rule with $2\rho+\tau<R_n$, a one-current vacuum bound in each
graph norm, a bound on each finite set of Schwartz seminorms, a fixed-label
field bound, annihilation of the vacuum by the global rows, their single-field
variation, and one global row bound per graph norm. It has no product
estimate, mass hypothesis, or `SYM` field. It is sufficient to supply the
vacuum bound eventually, by increasing each constant on the finite initial
segment since the weights are positive. The Lean input uses all indices.

## Source to theorem

Source text at `d961b79957032effab09e37f6815ff60fd41ccd7`. The Operators and
Norm charges blobs are `5fdc4007b02847b5bae766d53876d553a19fee4e` and
`1e98715c10fbfb5ad50f63ccba0405e9e37b9994` respectively.

| Source step | Lean location | Scope |
|---|---|---|
| Operators (5), (8), (9) | [SmoothOperators](SmoothOperators.lean), [LocalSmoothCore](LocalSmoothCore.lean), [LocalTwist](LocalTwist.lean) | Assume the field estimate and single-label actions. Derive stability of the local span and the twisted rule for products. |
| Norm charges Lemma 2(c), Operators (10) at the identity | [ProfileFromTests](ProfileFromTests.lean), [ExactVacuum](ExactVacuum.lean) | Use the profile growth and vacuum rate as inputs. With eventual graded commutation of the error, graph convergence on the vacuum is equivalent to graph convergence on the local core. |
| Norm charges (12) | [Exchange](Exchange.lean), [WinningSlot](WinningSlot.lean), [OrderedEstimate](OrderedEstimate.lean) | Split according to a largest index. Move global rows through the suffix by variation. Slide the localized error to the vacuum across the smaller supports. |
| Norm charges (11), Operators (28) | [UniformWord](UniformWord.lean), [CoreBound](CoreBound.lean), [CoreLimit](CoreLimit.lean) | One pair of constants works for all index orders. Apply the estimate on the original algebraic core, including the vacuum, then on every cofinal filter with eventual distinctness. |
| Norm charges (13) | [ChargeSigns](ChargeSigns.lean), [ChiralLimits](ChiralLimits.lean) | Under the global algebra the two equal-chirality limits vanish. In this frame the mixed limit is $-a\sum_\mu\sigma_\mu P_\mu$, with $\bar Q=-Q^*$ on smooth vectors. |

For the optional specialization, [OpConclusion](OpConclusion.lean) gives
`profile_limit` and `profile_pairs` under `SYM T` and `ProfileData`.
[Analytic](Analytic.lean) extracts the field, variation and energy inputs.
[ChargeMovement](ChargeMovement.lean) uses the translation argument of
[GoT.Lib.Move](../gap_of_theory_20261227/GoT/Lib/Move.lean) and
[ChargeEnergy](ChargeEnergy.lean) commutes the rows through energy powers.
In the measured dependency traversal the two specializations use ten `SYM`
projections, namely `a_pos`, `charge_anti`, `charge_mixed`, `charge_star`,
`charge_vacuum`, `cyclic`, `field_bound`, `field_trans`, `vacuum_trans` and
`variation`. Their declared assumption remains `SYM T`.

The separated schedule absorbs the smaller profile growth
$C R^C\exp(C(p\log R)^3 R^{3p/2})$. At a fixed word length one may lose any
fixed power of $\exp(R^{7p/4})$ at the previous radius. Its logarithm is
dominated by $\log R_{n}\ge R_{n-1}^{2p}$. For the last moving position
there is no smaller moving profile cost.

The analytic supply of these profiles and estimates for the selected
four-axis AP, trivial-background, $e=0$ functional remains upstream.
No change of physical normalization, boundary conditions, cutoffs or
order of physical limits is made. The argument concerns smooth-vector
products. It does not construct the continuum functional, prove a
coincident Euclidean prescription, identify finite-radius Hilbert adjoints,
or claim equal-radius convergence, operator-norm convergence or uniformity
in the word, vector or graph power.

## Replay

With the pinned Lean 4.19.0 and the libraries of
[the formal project](../mass_gap_formal_20261227/lake-manifest.json) available, run

```sh
python3 -I -B -W error products.py --sources-only
python3 -I -B -W error products.py --jobs 8
```

The first command checks the sources and assembles the replay client.
The second compiles them in a temporary directory with `--trust=0` and
runs the kernel. Repeat `--library` for explicit library roots if needed.
`--replay-only STAGE` takes the corresponding source and object tree,
skips its build and still recompiles the two statement files apart.
The verifier pins four project imports and adapts the original
[replay client](../gap_of_theory_20261227/Replay.lean) in memory.
It checks each [declaration](declarations.tsv) for its origin and kind,
checks the exact terminal type and sends their combined dependency closure
to a fresh kernel.

The release run compiled the 60 modules in a clean tree with the pinned
compiler routine (32 workers), then ran the replay-only check on that tree.
The two independently rebuilt statement objects were byte-identical.
The client checked 8,004 modules including libraries and 34,822 constants.
All 187 declaration reports (126 theorems, 49 definitions, two abbreviations,
nine structures and one inductive predicate) matched a separate dependency
traversal. Only `propext`, `Classical.choice` and `Quot.sound` occurred.
Client SHA-256 `71fac87baed72d0d8b56e6e810632c1a9e66d8aa92d5a0da3d65375d0e55b165`.
