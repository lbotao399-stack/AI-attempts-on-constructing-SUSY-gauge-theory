# Fixing the measured links in the two supercurrent actions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/65f1dab44d68e0795e32594a45d3216d77240772).

Previously the comparisons in
[Physical draw](../overlap_e12_physical_draw_actions_20261229/README.md)
were on a fixed graph in total variation. This controls
all bounded observations but need not control a reading
at a given value of the links. Here one can first fix
all resolved graph values, even a different value at
every cutoff, and compare the individual actions there.
The result is conditional on the adjoint estimates and
the November input in [Space §1](space.md).

**Result.** At every fixed derivative order and sufficiently
late cutoffs, the indicated normalized coefficient has
a continuous density on the resolved graph in the
variation norm of its other retained arguments. Its
distance in that derivative norm to a fixed finite set
of representation blocks is exponentially small in
$y^{3/2}$ for the logarithmic schedule variable $y$.
For the original vacuum the density differs from one
by this order, so at a prescribed graph value the
quotient in [Conditioning (2)](conditioning.md) is
well defined. It includes contributions at configurations
where a microscopic Pfaffian vanishes.

[Marks (3)–(4)](marks.md) compares two procedures at
the same graph value. The first changes the conditional
physical reading inside the full measured integral.
The second marks the microscopic polynomial product
at $N$ and uses the conditional coefficient of the
whole elementary list as a passive multiplier.
For a mark on elementary arguments one uses the
corresponding **replacement** lists. Agreement is
in every fixed $C^r$ norm on the selected local
observations. It holds also on arbitrarily small
positive-measure sets after division by their vacuum
mass. For instance the elementary clover and ordinary
word in Marks §3 has vanishing unvaried coefficient
but two nonzero opposite current readings. Taking
a derivative of its conditional mean would miss both.

## Proof guide

1. [Space (1)–(2)](space.md) gives the geometry,
   class of integrals and density theorem.
   [Passage (1)–(3)](passage.md) increases the number
   of segments and reserve bonds. The old arbitrary
   power bound by itself does not pay for all the
   frequencies in the inversion here.
2. [Kernels (1)–(2)](kernels.md) uses the supported
   density for the bare forces and controls mixed
   derivatives of the other smooth factors.
   [Pivots (1)–(3)](pivots.md) puts successive
   derivatives on different bonds in the right
   order, with a separate bounded variation
   likelihood at each angle. There are jump terms.
   Tag probabilities are restored after taking the
   mixed suprema.
3. [Inversion (1)–(4)](inversion.md) sums the long
   frequencies with derivatives, then resolves each
   short interval by a free vertex rotation. The
   rotation also moves neighboring long variables.
   [Conditioning (1)–(4)](conditioning.md) identifies
   the normalization and the actual elementary
   coefficient.
4. [Families (1) and §§2–3](families.md) checks the
   hypotheses on the pure equations, six breakings,
   elementary changes, transposed graph action,
   physical marks and the several-equation limits
   of #1542 and #1551. It preserves the measured
   domains of those results. For the conditional
   derivative the exact identity is $D_\alpha=
   B_\alpha+(K_\alpha-A_\alpha^{\rm obs})$.
   Control of the last difference, including a
   possible hit *inside* a transporter, is essential
   before passing from the calibrated to the varied
   comparison.
5. [Marks (1)–(4)](marks.md) gives the two readings,
   their comparison and both signs. The target
   agrees in the successive local limit. There is
   no identification of different null projections
   at a finite period.

## Reproduction

Run the following here from a full clone with the input
commit and the dependencies of the neighboring mass gap
project at its pinned revisions. The checker uses the
Lean 4.19.0 toolchain and Mathlib compiled at those
revisions. It does not fetch, install or modify them.

```sh
python3 -I -B -W error verify.py --sources-only
python3 -I -B -W error verify.py --finite-only
python3 -I -B -W error verify.py
```

[verify.py](verify.py) binds the external inputs by
[sources.txt](sources.txt), runs the finite checks,
then builds the eight local Lean modules in an empty
directory with trust zero. It checks all 58 public
axiom reports and requests them again together,
allowing only propositional extensionality, choice
and quotient soundness.

| Module | What is checked |
|---|---|
| [FourierPrice](FourierPrice.lean), [Rates](Rates.lean) | Dimension counts, truncation, summable tails, exponential and length budgets |
| [AngleBox](AngleBox.lean) | Iteration of the angular inequality, mixed subsets and restoration from the tag averages |
| [Orbit](Orbit.lean) | Two-sided group action, joint bijection, finite integral change and evaluation kernel |
| [Projection](Projection.lean) | Norm transfer on sums and differences, including after transposition |
| [Conditional](Conditional.lean), [Jets](Jets.lean) | Vacuum division, saturation, small subsets and bounds for ordered derivatives of the inverse |
| [Agreement](Agreement.lean) | Comparison with two period readings, small errors, addition of marks and current signs |

[Graph](check_graph.py) tests a noncommutative finite
group with 432 joint entries and 46,656 ordered moves.
[Likelihood](check_likelihood.py) tests 17,126 mixed
transpositions through order six, including zero branches
and jumps at seams. [Signed](check_signed.py) tests
6,615 signed comparisons, 15,435 subset normalizations
and 1,331 coarser fibers in rational arithmetic. These
are checks of identities, including deliberate wrong
orders and wrong normalizations. The analytic estimates,
application of the cited inputs, group Fourier analysis
and limiting physical statements are in the notes.
They are not machine verified by these tests.

## Scope

Use the fixed graph **before** composing repeated paths,
and deterministic input rows before the external Borel
multipliers. The new norm controls neither a derivative
in a direction separating copies nor point conditioning
on the hidden history. It is not uniform in a growing
number of graph variables. One prescribed derivative
order can require a later cutoff. The prescription of
Physical draw for allocating contacts is retained.
This work does not select it from all prescriptions
using the total current alone. The several-equation
application has exactly the weight and observation
restrictions of the three inputs in Families §3.
No grade is assigned.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
