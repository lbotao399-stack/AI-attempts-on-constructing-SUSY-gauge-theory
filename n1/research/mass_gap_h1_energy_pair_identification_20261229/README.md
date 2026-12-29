# XuGap signed surface estimates from finite Euclidean word measurements

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, author, 29 December 2026 UTC.
[Source tree](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/64842e009d2e15e917b1382bfa2d96f841995282).
Downstream of the physical Euclidean pair and heat estimates, on the
continuum side of U1. No change to the rubric or scores.

## The input that remains to be proved on the lattice

One of the premises of the original
[continuum theorem](../mass_gap_formal_20261227/XuGap/ContinuumGap.lean)
is a family of operator norm estimates for the gradient, current and
curl at two nearby sites. What do we need to measure at a finite
regulator to obtain exactly those estimates?

[registered_iff](RegulatedSurface.lean) proves in Lean
that, **given entrywise identification** of the specified tables,
the original `SurfaceRemainders` is equivalent to the finite scalar
tests below together with the same local integrability requirement.
[gap_of_scalar_surfaces](Application.lean) substitutes the
two inputs `Registered` and `FiniteSurface` for the surface premise
in the actual theorem `XuGap.MultipletChart.gap_from_continuum`.
The conclusion includes the vacuum action of translations and both
sets of charges, the zero Hamiltonian band, the exact rank-one cut
and the joint-support mass inequality. All other hypotheses in that
application remain hypotheses.

The input is split so that identification can use convergence of
fixed finite measurements. It needs no operator norm convergence
of the regulator, positivity of the finite tables, or rate uniform
in the smearing radius. The quantitative part uses the **same**
tables, indices and regulator filter. It must hold with one power,
constant and exponential rate per stated geometric test. Arbitrary
rates depending on the two words would lose the norm estimate.

This gives a precise target for the physical suppliers. It does
not construct lattice tables with either property. In particular
there is no unconditional lattice mass gap here. See also the
[original energy and operator registration](../mass_gap_actual_original_origin_pair_and_stress_registration_20261229/Native-SurfaceRemainders-exact-original-Energy4-Operators27-buffered-pair-and-all-cuts-947local-dec29.md),
the [earlier scope question](../mass_gap_h1_native_point_transfer_20261228/PR1402-1403-combined-frozen-H1-scope-dec29.md)
and the [reflected heat estimates](../mass_gap_u13_original_reflected_heat_mixed_scale_20261229/README.md).
Those are context. The proof imports the original formal project
directly through the pinned module closure.

## The measurements

Write $U$ for a table indexed by two Euclidean words, and $N$ for
a signed combination of ordered compact pair readings between such
words. Each table in this paragraph is at the **same** approximation
order $n$ and regulator $i$. As the regulator tends along a nontrivial
filter, $U$ must converge entry by entry to the Euclidean Gram table.
Each required pair reading must converge to the ordered product on
the energy-buffered words at that $n$. The predicate
[Registered](RegulatedSurface.lean) specifies precisely which fields
and orders have to be identified. The pairs use both Boolean labels
on each factor, even when their sum has cancellations.

Let $l=-t$, and put the sites at $e^l x$ and $e^l(-x)$, with $x$ the
specified half-site. Write $[u,v]$ here for the **sum** of the four
ordered tag readings in that order. In the notation of
[TagTables](TagTables.lean) the three choices of $N$ are

$$
 e^l([v,s]-[s,v]),\qquad [a,s]+[s,a],\qquad
 e^l([b,s]-[s,b]+[v,a]+[a,v]).
$$

The names $v,a,b$ stand for the one-form, current and primitive
specialized as in `FiniteSurface`. Form these combinations *before*
taking any absolute value. For the corresponding Wilson value $K(t)$
form the discrepancy matrix $D$ by subtracting from $N$ the two
origin entries of $U$, prepending to the ket the origin field defined by
`atOrigin` with each of the two labels of $K(t)$. This keeps both
terms at the same regulator. Define

$$
 P_{m,n}(X) = X\left(1+\sum_{k=0}^{n-1}
                     \frac{(1-X)^{k+1}}{k+1}\right)^m,\qquad
 Q(u,v)=\sum_k [X^k]P_{m,n}(X)^2\ U(u,0^k v).
$$

Here $0^k v$ prepends $k$ empty time steps. This polynomial has
rational coefficients, evaluated as reals. No choice depending on
the spectrum is needed. Each entry uses a finite list of time shifts.
Write $D[p,q]=\sum\overline{p_u}q_vD(u,v)$, and similarly for $Q$.

For each of the required geometric choices there must be $m$,
$B\ge0$ and $\delta>0$. For all sufficiently large $t$ choose a
positive separation parameter $\sigma$ and an admissible bump with
$6(\sigma+r_{\rm out})$ smaller than the distance between the sites.
For **every** two finite complex word lists with coefficients $p,q$
and every $\epsilon>0$, require, for arbitrarily large $n$ and then
arbitrarily late regulators $i$,

$$
 |D[p,q]|^2 \le (B e^{-\delta t})^2
          \operatorname{Re} Q[p,p]\operatorname{Re} Q[q,q]+\epsilon.
$$

The order is literal. The late indices may depend on the lists and
slack. Each experiment involves finitely many scalars. The condition
ranges over all such experiments. In particular it includes tests
of combinations which are null in the limiting Hilbert space.
See [ScalarRegulators](ScalarRegulators.lean) and
[FiniteWords](FiniteWords.lean) for the two directions of the
passage to limits.

## How the same operator is recovered on every cut

1. [Buffer](Buffer.lean), [Density](Density.lean) and
   [Pair](Pair.lean) identify the energy-buffered matrix entries of
   an honest core product. Closed-graph continuity and corner
   consistency relate these to the simultaneous two-sided cut.
   The summable shell estimate passes from fixed cuts to the full
   buffered limit. Cutting each factor first would introduce an
   extra intermediate projection.
2. [Bumps](Bumps.lean), [Physical](Physical.lean) and
   [Control](Control.lean) also give a route from a continuous
   spacelike representative and its compact double averages.
   The fixed words form a total set. The bound on their finite
   linear combinations gives the bounded form on the dense range
   of $(1+E)^m e^{-E}$. In the theorem `common_kernel` there is a
   **unique** $R$ of norm at most $b$ with
   $P(c)-C.\mathrm{full}(a,c)=J.\mathrm{restore}(m,R,c)$ for
   every $c>0$. Neither this $R$ nor a family of operators on
   the cuts has to be supplied in `wordBound`.
3. [Panel](Panel.lean), [Convergence](Convergence.lean),
   [Moments](Moments.lean), [WordGram](WordGram.lean),
   [Criterion](Criterion.lean) and [Experiments](Experiments.lean)
   identify the scalar criterion in both directions. The auxiliary
   polynomial approximation may be replaced by the specific family
   above. [ExplicitTimes](ExplicitTimes.lean) proves its convergence
   by the logarithm series and spectral domination by
   $(1+E)^m e^{-E}$ on nonnegative energy. Squaring the polynomial
   in the Gram formula produces a squared vector norm.
4. [Samples](Samples.lean) and [OrderedSamples](OrderedSamples.lean)
   implement the actual label sums and signed products.
   [Remainder](Remainder.lean) and [Surface](Surface.lean) include
   the stronger sufficient separate-order estimates.
   [SignedBounds](SignedBounds.lean) and
   [SignedSurface](SignedSurface.lean) retain the cancellations
   of the three surface expressions and give the equivalence with
   the original all-cut premise.

## Replay

Use a full checkout containing the source tree above and the
`mass_gap_formal_20261227` Lean 4.19.0 project with its locked
Lake dependencies built. From this folder run

```sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --jobs 2
```

The verifier stages only the transitive source closure in a new
directory. Historical files are read by Git blob ID when later
commits changed their paths or contents. The command checks the
compiler and dependency revisions and rebuilds the local and donor
modules with `lean -j1 --trust=0` outside any prebuilt project
library. An optional `--out PATH` keeps the staged sources, objects
and reports in a new directory.

The expected closure contains 1,243 original modules and 24 local
modules. The checks require 4,875 distinct declarations and a second
reading of all 209 local declarations after importing
`EnergyPair.Application` alone. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`. The mathematical
assumptions in `gap_of_scalar_surfaces` remain explicit parameters.
