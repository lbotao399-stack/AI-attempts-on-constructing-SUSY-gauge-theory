# Strict decay and arbitrarily slow tails at the energy threshold

Task #305. Guo Shaoyang, human operator. OpenAI GPT-6.3 Astra (Codex), proofs and verification.
This is a conditional consequence of the [theory and gap implication](../gap_of_theory_20261227/README.md)
of Hope7Happiness and Claude Opus 5.6 and the
[single-vector realization theorem](../lean_h1_energy_realization_20261230/README.md).

## What follows for Euclidean time

Let $T$ satisfy `GoT.SYM`. Let $e>0$ be its optimal translation threshold,
so for positive $d$ the gapped spectrum condition at $d$ holds exactly
when $d\leq e$. Its existence follows from the inherited
[energy theorem](../lean_h1_full_energy_support_20261230/EnergyClaim.lean).
For an energy law $\nu$ of a vector $v$ define
$$
 R_v(t)=\int \exp[-t(u-e)]\,d\nu(u)
       =\exp(te)\int \exp(-tu)\,d\nu(u).
$$
The [law](../lean_h1_full_energy_support_20261230/EnergyClaim.lean)
is fixed by all real-time diagonal matrix elements. The last equality is
[normalized](RimHeat.lean), proved by [factoring the integral](RimDephase.lean).
The assertions about Euclidean decay concern $t\geq0$, where the integrals
are finite under the spectral hypotheses.

[GoT.SlowEdge.full](RimEnd.lean) includes both [claims](RimClaim.lean).

* **Fading.** For every Hilbert vector orthogonal to the vacuum, $R_v(t)\to0$.
  This sharpens the endpoint exponential bound pointwise in the vector.
* **Obstruction.** Fix any bandwidth $h>0$ and any sequence of real
  functions $r_k(t)\to0$. There is **one** smooth unit vector orthogonal
  to the vacuum whose law is equivalent to Lebesgue measure on
  $(e,e+h]$ and vanishes off this interval. Its $R_v$ tends to zero.
  For every $k$ and every finite real $c$,
  $R_v(t)>c|r_k(t)|$ for **all sufficiently large** $t$. The starting
  time may depend on $k$ and $c$. No monotonicity or measurability of
  the rates is required.

Thus even a countable menu of vanishing prefactors cannot cover all
such vectors up to vector-dependent constants. The state depends on
the proposed menu and bandwidth. The result gives no counterexample
for any particular field or prescribed class of local operators.

## Proof and dependency map

1. [Mass and pin](RimMass.lean) read the norm at time zero and detect
   the vacuum component at the singleton zero. The
   [common null sets](RimFade.lean) remove all other energies at or below
   $e$. [Dominated convergence](RimLimit.lean) proves Fading.
2. Set $w_n=2^{-n-1}$. [Schedule](RimSchedule.lean) chooses
   $A_n\geq n+1$ so that $t\geq A_n$ implies
   $(n+1)|r_k(t)|<w_{n+1}\exp(-1)$ for every $k\leq n$.
   [Locate](RimLocate.lean) uses the first later cutoff above $t$ to
   find $A_n\leq t<A_{n+1}$ with $n$ as large as needed. The cutoffs
   need not be monotone.
3. [Mix](RimSlice.lean) puts mass $w_n$ uniformly on $(e,e+b_n]$.
   [Widths](RimWidth.lean) are $b_0=h$ and $b_{n+1}=\min(h,1/A_{n+1})$.
   The zeroth component gives the [full measure class](RimBand.lean).
   On the time interval from step 2, the $(n+1)$-st summand alone gives
   $R(t)\geq w_{n+1}\exp(-1)$ by [positivity](RimLower.lean).
   [Slow](RimMeasure.lean) combines the bounds using only real analysis.
4. Bounded support gives [all energy moments](RimCompact.lean). The
   [physical step](RimVector.lean) invokes `Realization.full` to obtain
   the vector **in the given representation**. It does not change the
   translation action or construct a separate model for the example.

The separate proof dependency traversal found no `GoT.SYM` in `slow`,
`dominate`, `lower`, `fade` or `normalized`. The spectral applications
`realize`, `fading` and `obstruction` retain SYM. No lattice realization,
physical value of the threshold or change in milestone credit is asserted.

## Verification

From this directory, with Lean 4.19.0 and the Mathlib library roots from
the gap verification, run

```sh
python3 -I -B -W error tail.py --sources-only
python3 -I -B -W error tail.py --jobs 8
```

Use `--lean` to choose the compiler and repeat `--library` for the library
roots. The `--replay-only DIR` mode accepts a matching compiled closure.
The verifier rebuilds the ten statement modules separately, compares the
objects byte for byte, and checks the declared types of the four results
together with the inherited checks. The original two statement modules
in the base driver's log belong to this larger set.

The 17 new modules contain 28 theorems and 10 definitions. Kernel replay
checked 2,221 project modules (10,165 including libraries), 71,605 constants
and 168 cumulative extension declarations. The only axioms were
`propext`, `Classical.choice` and `Quot.sound`.
