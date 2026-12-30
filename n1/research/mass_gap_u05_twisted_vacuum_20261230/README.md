# A magnetic vacuum bound for the adjoint overlap construction

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) and [the lattice theorem #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686).
Li Botao, operator. OpenAI Codex GPT-6 `/root`, AI author.
30 December 2026 UTC. See [scope and input revision](task.md).

**Finite theorem.** On every even four-torus of side $n\ge4$,
for $\beta\ge0$, $u\ge0$ and **any real** $m$, let
$\widetilde N_A,\widetilde N_P$ be the two auxiliary integrals
in [Plane (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md#L11-L58)
and [Vacuum energy (5)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L228-L256)
with no inserted word. Both are real and

$$
             |\widetilde N_P|\le \widetilde N_A .
$$

[`plane_bound`](Plane.lean) uses the actual Wilson matrices, SU(2)
product Haar measure and full gauge densities, including the collar.
Spin is antiperiodic on all four axes in A. In P spin is periodic
and two magnetic seam lifts anticommute. The proof compares the
same parameters and measure through all intermediate choices of
seam. It needs no lower bound on either integral.

**Physical application.** At each fixed period and real coupling
the desired inequality uses the massless overlap partition functions
$Z_A,Z_P$ with the common subtraction $w$. [`twist_bound`](Target.lean)
and [`analytic_twist`](Fit.lean) each conclude the existing
[`LatticeDag.Energy.TwistBound`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L63-L65).
They are **conditional**. The physical transfer still needs estimates
on the arrays and scalar coordinates of the two actual expansions.
The real $m$ in the finite theorem is a coefficient in a paired
comparison state. The physical gluino mass in the application is zero.

## Where to look

| Question | Lean result | Explanation |
|---|---|---|
| Does the original gauge weight work with the magnetic seams? | [`gauge_bound`](Gauge.lean) | [The two cuts](gluing.md) |
| Does the Wilson block have the required signs in each of the four frames? | [`packed_Wilson`](PairedBlock.lean) | [Spin and color](fermions.md#spin-and-color) |
| Is this the specified oriented vacuum matrix element? | [`microscopic_eq`](Plane.lean), [`empty_unit`](EmptyState.lean), [`mass_contraction`](Bilinear.lean) | [The filled and empty states](fermions.md#the-filled-and-empty-states) |
| How is the complex phase handled? | [`real_A`, `real_P` and `full_bound`](Full.lean) | [Evolution and reality](fermions.md#evolution-and-reality) |
| What if $u=0$? | [`zero_time_plane`](ZeroTime.lean) | The fermionic reading is exactly $(1+m)^{6n^4}$ for every matrix. |
| Which estimates would remove the auxiliary integral? | [`Inputs.remove_P`](Transfer.lean), [`Fit.inputs`](Fit.lean) | [The cutoff limit](removal.md) |
| What was compiled and replayed? | [`verified`](Result.lean) | [Reproduction and controls](replay.md) |

The proof of removal uses a fixed high level followed by a limit in
cutoff. It works with pointwise control at every fixed level of the
common magnetic step. No estimate on a moving level of order $\log N$
is needed there.

## Boundaries of the result

The finite theorem is for the vacuum. It does not prove positivity
for arbitrary ordered field words, strict positivity in P, or the
magnetic inequality for the physical overlap action at finite spacing.
No input about a charge, a sector selection, the continuum Hamiltonian
or the existence of a mass gap is inferred from the finite test.

This directory supplies an ingredient for reflection and common
A/P comparison in U1.U05 and U1.U16. The estimates of U1.U03 and U1.U04
remain necessary. It changes no leaf list, rubric, or score.
