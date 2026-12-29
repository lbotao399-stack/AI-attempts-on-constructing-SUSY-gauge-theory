# A high kinetic complement for the original growing observer

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task
`overlap-adjoint-20261205`, adjoint overlap D01.2, separate
U1.U07 diagnostic. Li Botao, operator. OpenAI Codex GPT-6
`/root`, AI author, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/ba64a1944b343e59a89f1c3bd82b450d1ce49f5e).

## Conditional result

Let $D$ be the massless adjoint half-overlap, $a=a_N$ the
microscopic spacing and $y=x_N$ the original running variable.
On the common positive-sea sequence below, take the **original**
intermediate product $B_{t,N}$ at
$t=N-\lfloor\gamma\log y/\log L\rfloor$ with ratio $L$
on the last plateau and a fixed $\gamma>0$ as in
[History](history.md). Normalize its full uncut output Gram by
$Q_t=(B_{t,N}B_{t,N}^\dagger)^{+1/2}B_{t,N}$ using the
Moore–Penrose inverse square root. Set
$E=\mathbf1_{[0,a^{2-1/256}]}(D^\dagger D)$.
At every fixed selected period, outside an event of probability
at most $a^{1/256}$ eventually,
$$
 \begin{aligned}
 EQ_t^\dagger Q_t E&\ge(1-y^{-16\gamma})E,\\
 Q_t v=0\quad&\Longrightarrow\quad
   a^{-2}\|Dv\|^2\ge (1-y^{-16\gamma})a^{-1/256}\|v\|^2 .
 \end{aligned}
$$
These estimates hold for every vector on the same event.
There are at most $y^{-3\gamma}$ times as many output
coordinates as fine coordinates. No coordinate rows on bad
sites are added. The exceptional event has vanishing original
absolute weight on every prescribed fixed-degree list, even
with all heights subdivided before averaging. The uncut Gram
recovers all earlier retained rows exactly. A common bounded
rule recovers the other ordinary spectral rows at vanishing
absolute error, with the actual contacts kept.

1. [Tilt](tilt.md) pays the physical mass of one complete
   microscopic line after the common scalar extraction.
2. [Concentration](concentration.md) sums the low trace at
   sites of strong action. At the other sites a localization
   of the small-ball bound permits simultaneous estimates
   without a volume loss.
3. [History](history.md) counts all potentially irregular
   input sites in each microscopic box, with the true
   nonlinear predictor, repair and raw conditional draws.
4. [Angle](angle.md) uses a variance of the native transported
   paths to control the full observer and its uncut kernel.
5. [Sources](sources.md) gives the source comparison, units,
   exceptional weights and order of selection.

## Scope

The action uses one adjoint $SU(2)$ Majorana Pfaffian, the
original periodic links, four antiperiodic spin signs, smooth
gauge collar and Wilson weight, trivial imposed center and
angle zero. Keep $D_m=D+m(1-D)$ with $m=a\rho>0$ in the sea
and physical readings, with both $m$ and $\rho$ tending to
zero. Use [Start](../../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
and the [mass-dependent local prescription](../../mass_gap_d01_common_residual_trajectory_20261229/limits.md).
The reference fit is unchanged. The proof is conditional on
the named startup, marked integration, trajectory, cubical
index and local concentration estimates, including the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
PDF blob `693327be07b624cd7c98344da10f6c6bab533fbb`,
§7.1, §16, §§118–127, in the adjoint applications cited.
In particular (118.11) and Proposition 118.6 use shared
choices and one denominator. The adjoint stencil here has
the actual $J-1$ boxes of [Bands](../overlap_schedule_bands_dec26.md).

[ObserverRank](../ObserverRank/README.md) excludes a bounded
rank on the entire regular fine space under its hypotheses.
The present $B_{t,N}$ has diverging output dimension.
It is exactly a factor of the original fixed-stage product,
and its kernel can be strictly smaller than that of the latter.
This result does not assert a floor on the kernel of the
fixed-stage product. The earlier
[guard construction](../../mass_gap_complete_history_moving_observer_magnetic_chart_sources_20261230/U13/U13-actual-guard-augmented-moving-observer-full-low-angle-and-kinetic-split-dec30.md)
uses extra rows. The new estimates require neither these rows
nor a participation hypothesis. The separate
[frozen scope review](../../mass_gap_d01_global_observer_joint_low_review_dec29/U07-U09-frozen-scope-hold-half-global-observer-and-joint-low-dec28.md)
and diagnostic rubric remain unchanged. No unconditional
lattice existence, Hamiltonian gap, exactly massless sharp
comparison or grade transition follows here.

## Formal extension

[The finite implication and replay](formal.md) include a single
measurable reading, its normalized output coefficient and an
expectation bound for the joint sharp error under the stated
path, geometric and moment inputs. See the [core review](FORMAL_REVIEW.md)
and [Borel extension review](BOREL_REVIEW.md).
