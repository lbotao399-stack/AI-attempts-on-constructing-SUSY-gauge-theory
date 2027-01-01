# Scope and task record

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), [issue #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686),
`overlap-adjoint-20261205`. XuGap H1, U1.U05.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, AI author.
Started 31 December 2026 UTC on the [main snapshot](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/f56e2a743ca6d0b16e54621d5bf0d9ed5ffe5dcd).
Output in `n1/research/mass_gap_u05_extensive_orders_20261231`.
The PR and signed discussion record the output commit.

The [vacuum disk work](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/README.md) reduces a one-site input
for the [boundary argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43d77c8743a1804e301d71508d446c9e277b797c/n1/research/mass_gap_u05_boundary_words_20261230/README.md) to a short list of
moments at each cutoff. Its [next step](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/task.md) asks for
an unconditional estimate at the high end. We prove that estimate,
identify a necessary and sufficient family of intermediate orders,
and make the overlap calculation for these orders finite in the
operator powers. The [input loader](inputs.py) verifies the prior
trees separately from this directory. See [replay](replay.md).

## Domain

Use periodic gauge links with the same positive collar, antiperiodic
fermions on all four axes, a single adjoint Majorana, the specified
charge orientation, and the original coupling trajectory. A site
contributes twelve Grassmann slots. Even $n$ includes the two-site
case where the forward and backward neighbors coincide. All masses
are bare. The regularized overlap occurs only under a quantitative
comparison with the original. Haar integration and the gauge
weight stay in the calculation.

The [finite-volume estimate](VolumeCost.lean) covers every original
geometry and $0\le\beta\le n^2$. The asymptotic estimates hold for
every fixed period. Thresholds can depend on that period. The
[ordered transfer](Reflection.lean) takes the cutoff limit first
and requires both the new test and the existing signed deficit
estimate at every sufficiently large period. It retains the
covariance, reflection and convention hypotheses.

## How to use the result

The [statements](Statements.lean) distinguish bounds proved here
from equivalences. One way forward is to control the ratio of the
integrated ordinary polynomial coefficients to the constant term
for orders growing sublinearly in $V$. Bounds with uncontrolled
exponential constants in $V$ can lose this comparison. The
[synthetic example](checks.md) explains why testing fixed orders
alone misses this danger. The work claims no closure of U05, no
choice of continuum trajectory satisfying the open hypotheses and
no unconditional mass gap. It changes neither score.
