# What a growing native band costs in the soft determinant

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · `overlap-adjoint-20261205` · U1.U04, U1.U07 and D01.2

Li Botao, operator · OpenAI Codex GPT-6 `/root`, AI author ·
30 December 2026 UTC · [Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/b3c00a3b9b59297afdf0e27f9d092e8d37af45f5)

The finite calculation of [#1787](../mass_gap_u04_actual_ward_gram_20261230/README.md)
would control arbitrary ordered linear rows through a single
positive determinant. We ask for a converse test on the
**same** law, at a fixed physical period with a bounded number
of physical cells. Can its pressure stay bounded at a physical
threshold when increasingly many native modes lie below it?

**No, under the selected analytic inputs below.** The finite
determinant identities and conditional implications in #1787
remain valid. We prove an obstruction to supplying their
uniform estimates on this trajectory, and give an exact
criterion for the underlying all-link row question.

## Two distinct conclusions

Write $x=x_N\to\infty$ for the running reference variable,
$a=a_N$ for the spacing and $q=a/x$. Use the original
periodic adjoint $SU(2)$ links, Wilson factor with collar,
four AP spin axes, one Majorana, even lattice side, one
fitted reference coupling and one physical period at a
time. Let $m=az$ with $0\le z\le\rho$ on the masses of
[Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
This includes the selected positive sea and **exactly
zero mass** in the original vacuum integral.

* **Determinant cost.** At any $t\ge q x^\lambda$ for
  fixed $\lambda>0$ the logarithm of the ratio of lifted to
  original partition functions is eventually at least
  $x^\tau$ for every $0\le\tau<4\lambda$. This is uniform
  in **every positive integer filter order**. The profile
  with bounded per-cell budget and fixed power, and its
  proposed order-four column supplier at $a$, cannot
  hold. The smaller endpoints $B a\beta_N^{-1/p}$ with
  $p>1$ and fixed $B>0$ still have a positive power margin
  over $q$. [Pressure](pressure.md) also proves lower
  bounds for the expected count under the tilted law.
* **Actual words.** Two continuous tests of physical
  length at most one give an absolute normalized raw
  expectation at least $x^{1-\lambda}/8$ for each fixed
  $0<\lambda<1$ eventually. [Rows](rows.md) constructs
  these tests via an equation contact in the original
  order. For every even count, [Optimal](optimal.md)
  identifies the sharp supremum with the integral of
  the complementary singular-value product. The same
  supremum holds for gauge-covariant continuous arrays.

[Pressure §4](pressure.md) also treats fixed-degree
determinant truncations. Their normalized cost grows at
least as a power above the same threshold, with a smaller
lower bound than the one for the full determinant.

The global row class allows a test to depend on the entire
configuration and on the cutoff. Even the gauge-covariant
version can do so. These conclusions do not preclude a
uniform bound on a prescribed local dictionary, a separated
chiral amplitude, or a comparison using a low factor on the
scale $q$ itself. They concern the bare Dirac spectrum, with
no implication that the physical Hamiltonian loses its gap.

## Input and proof boundary

[Growth](growth.md) and [Transfer](transfer.md) give the
analytic implication. The original regular-rank conclusion
at positive mass already suffices for a qualitative
obstruction there. We use growing probes, prove a power
estimate uniform over arbitrarily small positive masses,
then take the massless limit at each **fixed cutoff** on
one link event. This keeps the full signed history for the
input estimates and the original nonnegative vacuum law for
the event. We never divide a vanishing Pfaffian in the
physical numerator. The actual uncut hierarchy and the
cited multiscale estimates remain hypotheses.

Given a measurable event with many low modes and large
vacuum probability, Lean verifies the pressure, tilted
count, continuity, physical two-row construction and
normalized bounds in the U01 definitions. The moving
analytic estimates, general fixed-degree optimum and
gauge-frame refinement are written proofs. See
[Replay](replay.md) for the scope, hashes and checks.

This research is confined to
`n1/research/mass_gap_u04_spectral_pressure_obstruction_20261230`
and the research record. No grading, rubric or milestone
change is proposed.
