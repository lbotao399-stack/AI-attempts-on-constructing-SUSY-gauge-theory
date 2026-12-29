# One measurable reading for every sharp source request

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), task
`overlap-adjoint-20261205`, adjoint overlap D01.2 and U1.U07.
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
29 December 2026 UTC. The [written argument](README.md) at
`d773030182e7375a5b4a6ad6c15dd214901c8e85` entered main in
[#1703](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1703).
The formal workstream uses integration input
`af6c3a31a418c3cb5db46b4435b4d54227b8d883`.

## 1. The finite implication

[MovingTheorem.moving_observer](MovingTheorem.lean) in namespace
`XuGap.MovingObserver` starts at a literal `ActualU1ResidualStage`.
The measurable links must have the original product Haar pushforward.
[Sea](../PositiveHistory/finite.md) uses the original gauge density
and one adjoint Majorana Pfaffian at $0<m=a\rho<1$. Keep the four
antiperiodic spin seams on periodic gauge links. Use the massless
$D$ for heights and $D_m=D+m(1-D)$ for the massive inverse. At
fixed fine side $n$ write $B_{t,N}$ for the original measured
product including its wave. In the theorem `C ω` is this product,
`B` the geometric exception, `E` the total exceptional set and
`e` its probability budget. Use $E$ below for the closed low
projection of [Angle](angle.md), as in the written proof.

Take $h>0$, $m^2\le h^2\le1/2$, $0<\varepsilon\le1/2$.
Assume measurable path weights, transport actions and wave. Supply
[Data](MovingData.lean) on admitted histories outside the geometric
exception. This includes the stochastic row and column identities,
the strong-site test, box occupancy, a local spectral bound, the
cutoffs and their commutator estimate, the gradient bound, direct
transport comparison, edge loads and the final scalar threshold.
The contraction deficit follows by [variance](MovingVariance.lean),
[localization](MovingLocal.lean) and [edge summation](MovingEdges.lean).

For each microscopic coordinate $i$ assume integrability and an
expectation bound $P$ for $Z(i)\|e^i K_m\|^2$, with $Z(i)$ the
nonnegative site weight of [Tilt](tilt.md). Here $e^i$ is a
coordinate covector and $K_m=(1-D)D_m^{-1}$. Let $r\ge0$ satisfy
$1\le rZ(i)$ on the strong sites, and $M>0$ be the trace allowance.
[Trace](MovingTrace.lean) uses $4h^2K_mK_m^\dagger$ to majorize $E$.
[Selection](MovingActual.lean) uses a measurable hull of the union
of the geometric exception and the event
$$
 4h^2r\sum_{\substack{i\\\mathrm{microscopic\ coordinates}}}
       Z(i)\|e^i K_m\|^2>M.
$$
The hull has the same outer measure as this union. The proxy can
exceed the hot trace itself. With the $12n^4$ coordinates counted
once, [the budget](MovingProbability.lean) is
$$
 e=\mathbb P_m^*(B)+48n^4 h^2 r P/M,
$$
where the star denotes outer measure. Off this hull, on every
admitted draw, for $Q_t=(B_{t,N}B_{t,N}^\dagger)^{+1/2} B_{t,N}$,
$$
 \begin{aligned}
  EQ_t^\dagger Q_t E&\ge(1-\varepsilon)E,\\
  Q_tv=0&\ \Longrightarrow\
      \|Dv\|^2\ge(1-\varepsilon)h^2\|v\|^2 .
 \end{aligned}
$$
The theorem includes the floor in original wave units and
`HiddenGap` for every lower cutoff and every threshold through
$(1-\varepsilon)h^2$. [Kernel](MovingKernel.lean) applies
contraction to $Ev-\varepsilon v$ before imposing any regular cut.

## 2. Measurability through changing rank

The reading $F$ acts on the column $x=f^\dagger$ of an ordinary row
$f$. On the admitted good branch [Equation](MovingEquation.lean)
gives witnesses $z,w$ for $y=Fx$ with
$$
 B_{t,N}z=0,\qquad y=B_{t,N}^\dagger w,\qquad
 D^\dagger D\bigl(z-(x-y)\bigr)=h^2(x-y).
$$
For two witnesses the differences satisfy
$\langle\Delta z,\Delta y\rangle=0$. Pairing the difference
equation with $\Delta z+\Delta y$ gives
$$
 \|D(\Delta z+\Delta y)\|^2=-h^2\|\Delta y\|^2 .
$$
Thus $y$ is unique. The fallback uses the identity in place of
$D$ and $z=(1+h^2)(x-y)$. [Graph](MovingGraph.lean) keeps $w$
inside the closed relation. Restricting all variables to successive
compact balls makes the projection of every closed output test a
countable union of compact sets. [Branch](MovingBranch.lean)
uses the admitted overlap extension and the two existence proofs.
[Paths](MovingPaths.lean) reconstructs the full operators from
measurable columns in a fixed basis.

In [Sources (3)](sources.md), fixing a row on the original kernel
means $T(f)E_0=fE_0$ on the good branch, where $E_0$ projects
onto $\ker D$. Indeed $AE_0=0$ in [Sources (1)](sources.md).
The stronger $T(fE_0)=fE_0$ can fail. The test below checks
$E_0 F=E_0$ and $F E_0\ne E_0$ in the same example.

For the uncut output [Root](MovingRoot.lean) decomposes
$B_{t,N}x$ into Gram components. A component $u$ with Gram
eigenvalue $\lambda^2$, $\lambda\ge0$, satisfies
$Q_t B_{t,N}^\dagger u=\lambda u$. Apply the same compact
projection argument to lists of these components, including zeros.
[Output](MovingOutput.lean) proves measurability of $Q_t$.
On both branches [Lift](MovingLift.lean) gives the measurable
coefficient $Q_tF$ and, on admitted draws,
$$
 Q_t^\dagger Q_t F=F,\qquad
 \|Q_tFx\|=\|Fx\|,\qquad F B_{t,N}^\dagger=B_{t,N}^\dagger .
$$
Every earlier adjoint image remains fixed by composition.

## 3. Joint variation

[Projector](MovingProjector.lean) and [Resolvent](MovingResolvent.lean)
use the two-sided inverse on the complement of the entire nullspace
of $D^\dagger D-c^2$. [Sweep](MovingSweep.lean) descends through
distinct nonnegative heights with sentinel $-1$, so the kernel
appears once. [Tuple](MovingTuple.lean) includes degree zero.
The compact projection and strict-endpoint method follows the U08
antecedents
[ProjectedClosed](../../mass_gap_u08_spectral_20261228/ProjectedClosed.lean),
[MeasurableProjection](../../mass_gap_u08_spectral_20261228/MeasurableProjection.lean),
[SupportedHeight](../../mass_gap_u08_spectral_20261228/SupportedHeight.lean),
[FiniteSweep](../../mass_gap_u08_spectral_20261228/FiniteSweep.lean),
[BorelHeights](../../mass_gap_u08_spectral_20261228/BorelHeights.lean),
[BorelSweep](../../mass_gap_u08_spectral_20261228/BorelSweep.lean) and
[BorelTotal](../../mass_gap_u08_spectral_20261228/BorelTotal.lean).
These are source references. The present declarations work with
unsquared heights on the actual positive history.

[Line](MovingLine.lean) keeps the centered and unit flags at each
original height, with the physical $1-m$ already in the centered
part. For a matching and height tuple together write $i$ for the
assignment, $b_i$ for the cell and $v_i$ for its signed weighted
difference. For an occupied cell let $n_b$ be its number of
assignments. [Fiber](MovingFiber.lean) proves
$$
 \sum_{\substack{b\\\mathrm{cells}}}
      \left|\sum_{\substack{i\,:\,b_i=b\\\mathrm{assignments}}}v_i\right|
 =\sum_{\substack{j\\\mathrm{assignments}}}
      \frac{1}{n_{b_j}}
      \left|\sum_{\substack{i\,:\,b_i=b_j\\\mathrm{assignments}}}v_i\right|.
$$
Thus even uncountable label spaces require only jointly measurable
equality across assignments and finite coverage on each draw.
[Cells](MovingCells.lean), [Flags](MovingFlags.lean) and
[Support](MovingSupport.lean) need measurable rows, both flag tests
and the complex tuple weights. The admitted set has full sea measure.

For $2d$ ordinary ends of norm at most $R$, $d\ge1$, and weights
of modulus at most $V$, [Joint](MovingJoint.lean) proves
integrability and bounds the expectation of the displayed variation by
$$
 (2d-1)!!\,V(5R)
    \left(\frac{25R^2}{m}\right)^{d-1}(2dR)
    \left(\frac2h+\frac em\right).
$$
Here $(2d-1)!!$ counts matchings. The error is zero at degree zero.
The exception and reading precede all these choices. There is no
remaining assumption on measurability of the total error.

## 4. Scope and reproduction

The [core review](FORMAL_REVIEW.md) concerns
`862bf0d1ddd68dc867373be171450137a034077d`.
The [extension review](BOREL_REVIEW.md) concerns
`46c86d67c9a11f4ad63b0c61a150a504318b865b` and covers all 20
additional modules. Both are separate same-family AI reviews.
The [verifier](verify.py) pins the 41-module Lean revision
`44cd8ced0b0d14ab706b32b6849f3934cdda0c92`, both sets of
scientific inputs and the earlier receipts. Use a full Git checkout
with the pinned Lean 4.19.0 and Mathlib project.

```sh
python3 -I -B -W error check_exact.py
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --project ../../mass_gap_formal_20261227
```

The [finite test](check_exact.py) gives 5,901 exact checks in 46
groups. It includes repeated and zero heights, a singular Gram,
noncommuting cuts, complex rows, all four flags, matching-dependent
cells and antiperiodic transport on four axes. It uses dyadic upper
bounds for norms with their squared inequalities checked. The
matrices are finite algebra tests. The replay comprises 185 earlier
modules and 41 here, with 1,159 and 149 theorem reports respectively.

The scalar recurrences in [Tilt](MovingTilt.lean) leave their
field-theoretic inputs explicit. The startup and fitted trajectory,
tilted estimates, geometric data, physical path and contact caps,
and common delayed onsets still require the written arguments and
their hypotheses. This finite implication gives neither a kinetic
floor on the larger fixed-stage kernel nor a constant critical
annulus bound. No grade change or Hamiltonian gap is claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
