# Stress Ward identities from reflected lattice pairs

Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
Adjoint overlap · [#305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305)
· [#1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686)
· U1.U11, U12, U13, U18 · 31 December 2026 UTC.

[`conditional_of_pairs`](SectorGap/Application.lean) removes the
separate stress Ward assumption from the [reflected current
application](reflected-panel.md). This includes stress insertions
beside **every** separated spectator word. The additional measurement
uses ordinary two-point functions at the same two positions as the
current test. Its size grows with the classical dimension.

The supercurrent identities still have to be proved. The new
estimate has to hold on the interacting measure. Under the other
hypotheses it is equivalent to the stress identity together with
the two current inputs. This is a conditional reduction.

## Finite measurements

Keep the same selection, renormalization, adjoint, derivative,
variations and field names as in the [current test](reflected-panel.md).
Use its $K$, the regulated reflected reading at times $-1$ and $+1$,
its two sums $D,C$, its residual $L$ and its scalar $H_\eta$.
For nonnegative integer $m$ let $d_m$ be the complex dimension of
`Label.dim m`, the classical fields through dimension $m/2$.
Take the fixed basis in [ReverseRows](SectorGap/ReverseRows.lean).
It is a mathematical choice made before reconstruction. No estimate
on its condition number is assumed.

At level $m$ take the following target and column lists $u_m,v_m$.
The matrices $t^\nu$ are those of [`GoT.tm`](../gap_of_theory_20261227/GoT/Defs.lean).
The two improvements use the signs of the original convention.

| Multiplicity | Target | Column |
|---|---|---|
| $16$ | $\sum_\nu t^\nu_{\alpha\beta}(\Theta_{\mu\nu}+\tfrac12 C^1_{\mu\nu}+\tfrac14 C^3_{\mu\nu})$ | $\bar\delta_\beta J_{\mu\alpha}$ |
| $4d_m$ | $\sum_\nu t^\nu_{\alpha\beta}\partial_\nu V$ | $(\bar\delta_\beta\delta_\alpha+\delta_\alpha\bar\delta_\beta)V$ for each basis field $V$ |

The stress rows reverse the direction of the previous fit. Take
**one real number for all rows at this level**,

$$
 b_{m,\eta}=\frac{\Re C(u_m,v_m)}{\max(0,D(v_m))+\eta}.
$$

For $k\ge 0$ the [finite scalar](SectorGap/ReverseTally.lean) is

$$
 A_{k,\eta}=H_\eta+\sum_{m=0}^k L(u_m,v_m,b_{m,\eta}).
$$

Counting repeated evaluations, this takes
$137+3\sum_{m=0}^k(16+4d_m)$ pair readings. A positive $\eta$ keeps
all denominators defined, regardless of the signs at finite cutoff.
Use the following estimate for each selection,

$$
 \forall\epsilon>0,\quad
 \exists^{\rm freq} k\,
 \exists^{\rm freq} r\,
 \exists^{\rm freq} j\,
 \exists^{\rm freq} i\,
 \exists^{\rm freq} N,\quad
 A_{k,1/(r+1)}(j,i,N)\le\epsilon .
$$

Each frequency is on its own natural-number tail. From the inside
these indices mean cutoff, period, smearing resolution, reciprocal
ridge width and field weight. The cutoff and period use the original
selected maps. There is no exchange of limits.

## Why a single bound suffices

1. At fixed $k$, the inner limits give the corresponding exact
   scalar. [ReverseCost](SectorGap/ReverseCost.lean) includes a
   singular limiting column. There $C=0$ and the target norm remains
   fully charged. A zero fit then forces the target to vanish.
2. Only after those limits do we use positivity. Every term is
   nonnegative and each earlier term persists in all later sums.
   If one limiting term were positive, taking half its value as
   $\epsilon$ would contradict the estimate for every larger $k$.
   This also avoids an issue with moving bases. A nonzero defect
   tested only on $2^{-k}V$ could appear to disappear.
3. At each weight the column fit is now exact on the read fields.
   Linearity extends it to the filtration subspace. A nonzero
   column at one level fixes $b$ at all larger levels. For an
   arbitrary second level restrict the fit at their maximum.
   When all columns vanish one can use $b=0$ everywhere.
   [ReverseGlobal](SectorGap/ReverseGlobal.lean) thus obtains
   a common real multiplier on every field. The label map is
   surjective and every classical label has finite weight.

The converse uses exact fits at each fixed $k$ before taking more
weights. It needs no common convergence rate across levels.

## Recovering the translation law

Fix a compactly supported test $g$, a surrounding cutoff $F$ equal
to one on a neighborhood of its support, and a separated word $W$
away from $F$. Write $S(X)$ for
$\sum_\mu\omega(X_\mu(\partial_\mu F)V(g)W)$, with the order as shown.
The nested supercurrent identity of `WardLabels.nested` gives

$$
 S(\bar\delta_\beta J_{\cdot\alpha}) =
 \omega\big((\bar\delta_\beta\delta_\alpha+
                  \delta_\alpha\bar\delta_\beta)V(g)W\big).
$$

[ReverseNested](SectorGap/ReverseNested.lean) first applies this to
the two parity components and then uses linearity at the surrounded
position. No permutation across $W$ is needed. The multiplier $b$
takes the left side to the improved stress and the right side to the
derivative. The fluxes of $C^1$ and $C^3$ vanish separately by the
antisymmetry of their potentials, as proved in the pinned
`WardLabels.flux_C1` and `WardLabels.flux_C3`.
[ReverseFlux](SectorGap/ReverseFlux.lean) therefore yields

$$
 \sum_\nu t^\nu_{\alpha\beta} S(\Theta_{\cdot\nu})
 =\sum_\nu t^\nu_{\alpha\beta}\omega((\partial_\nu V)(g)W).
$$

The four components separate by `WardLabels.comp_eq`.
[ReverseLaw](SectorGap/ReverseLaw.lean) gives the requested identity
for each $\nu$. No division by $b$ occurs. This direction works
even when $b=0$. The current spin and the half multiplet come from
the unchanged $H_\eta$ part. The [forward proof](SectorGap/ReverseRecover.lean)
takes place before invoking the same-chirality square or the positivity
of the charge normalization.

For necessity [ReverseExtract](SectorGap/ReverseExtract.lean) starts
from the old stress and current laws. The charge action, the [mixed
square construction](mixed-square.md) using #2414 and nontriviality
from the short-distance frame give $a>0$. Now $b=1/a$ fits all
the reversed rows. [ReverseSupply](SectorGap/ReverseSupply.lean)
constructs a witness for the converse. It tests the forward implication
on every admissible reconstruction. In [ReverseProgramme](SectorGap/ReverseProgramme.lean)
the application calls only the forward implication.

## An observable consequence on the original lattice

For every fixed label $V$, spectator word $W$ and plateau as above,
the estimate implies

$$
 \sum_\mu \operatorname{corr}_{i,N}
    (\Theta_{\mu\nu}(\partial_\mu F),V(g),W)
 +\operatorname{corr}_{i,N}(V(\partial_\nu g),W)
 \longrightarrow 0 .
$$

The plus sign comes from moving the derivative to $g$.
[StressWords](SectorGap/StressWords.lean) passes from any further
cofinal pair giving a limit to the original selected tails via
the separated-word comparison. [StressWeak](SectorGap/StressWeak.lean)
checks the supports. [StressEquivalent](SectorGap/StressEquivalent.lean)
proves convergence on those tails, and proves that even the one-sided
frequent upper test on the norm recovers the stress identity under
the stated background hypotheses.

## Verification and scope

[`check_dipoles.py`](check_dipoles.py) exercises the spin frame,
both improvement cancellations and 72 reversed tests over Gaussian
rationals. Eight have a zero multiplier. All 72 single-component
corruptions and 72 inconsistent separate fits are rejected. These are
algebraic fixtures. The [reader](ReplayTail.lean.in) checks the input
and the recovery path separately and rejects a forward dependency
on the converse. The [replay record](replay.md) distinguishes
incremental checks from a complete verification.

This work uses the Ward and current lemmas of the pinned adjoint
overlap decomposition by Hope7Happiness and Claude and the charge
square result by Shaoyang Guo and Astra. The original supercurrent,
short-distance, mass-selection and other physical [inputs](closure.md)
remain outstanding. No score change is claimed.
