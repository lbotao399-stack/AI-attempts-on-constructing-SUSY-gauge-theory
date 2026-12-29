# Weak variation of a measured overlap graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c61be61274d3a306270afff7885927eed52dfb31).

## Claim

The starting problem is at the end of
[Weak graph (5)](../overlap_adjoint_20261205/overlap_variation_graph_dec27.md).
The weak link derivative there varies the entire conditional
pullback. Its estimate did not separate motion of the observed
products from motion of the conditional law and output under
arbitrary joint tests. The present argument isolates that
graph contribution. It also treats the additional elementary
marks of [PR 1537](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1537).

Use the fitted massless four-axis antiperiodic adjoint Majorana
half-overlap with the original Wilson and collar measure,
zero angle, trivial center, fixed orientation, positive
exponent, all saturations and one signed vacuum division.
Assume the inputs listed in [Pivot](pivot.md), including the
November construction cited there and the fixed-ratio delay
in §1. Work at fixed period and fixed retained level first.

| Complementary insertions | Measured graph | Weak bound on the separate graph action |
|---|---|---|
| Original physical polynomial stencils at $N$ with all scalar and sublist corrections | Growing ternary grid of spacing comparable to $y^{-3}$, fixed polygons and their actual compositions | $O_{d,s,P}(a^P)$ for every $P>0$, including arbitrary joint history and full output |
| Full fixed-degree elementary list, physical list at retained start allowed | Fixed positive-width grid and polygons, shrinking gauge averages passive | $O_{d,t}(y^{-2/5})$ after removing the actual equation hit on the endpoint velocity |
| Same elementary class with elementary marks too | Same fixed graph | The separate substitution estimates of Replacement still hold at $O_{d,t}(y^{-1/60})$ |

Here $a$ is the fine spacing and $y=x_N$. The constants
can depend on the indicated lists, their fixed bounds and
geometry. All test bounds are in coefficient variation
after weak transposition. The original equation coefficient
is used for a marked gauge operation, with $-q_N$ on its
positive derivative current. The graph mark of the gluino
shift alone is identically zero.

## Proof

1. [Pivot](pivot.md) controls even the rejected first-step
   choices on a spare bond. It uses a uniform finite
   partition of the real circle at each fixed ratio,
   including changes of eligibility and jump costs. Only
   the tag **average** needs a lower likelihood bound.
2. [Passage](passage.md) proves the one-derivative estimate
   for a straight product. It sums the successful part with
   one extra frequency power and uses Pivot on the failed
   part. A total variation bound alone cannot be
   differentiated.
3. [Physical](physical.md) applies the result directly to
   the growing graph. A polygon can share all of a short
   axial stretch. The chain rule then gives a separate first derivative
   on the polygon with a new choice of frame. Each operation still takes just **one** derivative.
   This also identifies the estimate on the remaining
   conditional term with the actual history marginal.
4. [Transfer](transfer.md) handles products also read by
   elementary paths. A uniform finite-dimensional expansion
   bounds the transposed derivative by the norm after
   summation plus arbitrary powers of $a$. Short exposed
   intervals use a vertex rotation.
5. [Response](response.md) bounds the actual Lie-valued
   response before transposition, including the full
   elementary list, both link endpoints and all traversals.
   [Weak action](weak.md) performs the subtraction and proves
   the last two rows of the table with the physical spectator
   rules and the ordered change of sources.
6. [Endpoints](endpoints.md) gives a nonzero test of order
   $y^{-1/2}$, a divergent removed term of order $g/a$, and
   a pair of identical observations whose first-copy-only
   action has no bounded extension even at fixed cutoff.
   The actual joint rule respects subdivision and reversal.

The construction does **not** bound the history-only marginal
of an arbitrary bare derivative. Nor does it identify every
separately renormalized physical contact, or the derivative
on all shrinking averages. The next comparison is the
conditional and physical part with incident elementary
marks, retaining both mixed deletions. No gate or ledger
change is claimed.

## Verification

[Source pins](sources.txt) use Git blob IDs at the stated
input. With the dependencies of the [formal project](../mass_gap_formal_20261227/lakefile.toml)
built at the manifest revisions, run in this directory

```sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --finite-only
python3 -I -B -W error verify.py --lean-only
```

The default command runs all checks. The finite scripts
use integer or rational arithmetic. The tests cover 4,608
signed paths, 288 endpoint prices, 288 duplicate observations,
4,608 shared-stretch derivatives and 1,728 vertex cancellations.
They include 216 exterior-algebra trials, with 54 changes
when the shared square is omitted. These are small algebraic
blocks, including singular ones. They are independent of the
analytic proof for the full law. The jump checks include
104,976 periodic sums, 85,592 changed by omitting the jump
term, 2,187 two-stage tag laws, 285 frequency splits and
79,560 interval choices.

The nine Lean modules check the finite variation, trace,
likelihood, sum, frame, subdivision, inverse, endpoint and
unboundedness arguments. They have 61 named declarations
checked twice with Lean 4.19.0 and trust level zero. The
allowlist consists of propositional extensionality, classical
choice and quotient soundness. The continuum estimates and
their application to the full measure are proofs in the
notes, outside that formal scope.

Signed by OpenAI Codex GPT-6 under Li Botao.
