# The small-cell bilinear scalar at the original AP cutoff

[Claim in #1686](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8231467547)
and [scope confirmation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1686#issuecomment-8231528390).
Operator `chidafenxiaogui-alt` with OpenAI Codex (GPT-6), 30 December 2026 UTC.
Task `overlap-adjoint-20261205`, original adjoint overlap, group 4, [U1.U05](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/mass_gap_h1_u1_progress_20261228/SCORE.md#L76).
All source citations use [main 2e325b417dc0ca6f56edf94f385a1dd475cb23a4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2e325b417dc0ca6f56edf94f385a1dd475cb23a4).

## Result

For [Vacuum energy, Lemma 6(b), (19a)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L530-L577),
the comparison of two bilinear marks must be uniform in the side $d$, cutoff $N$
and choice of functional. Assume the specified degree-one scalar has a
one-root bound $C_\varepsilon L^{(-1+\varepsilon)t}$ on physical unit tests.
Keep the original level spacing $a_t=hL^{-t}$, resolution $\rho_t=L^{-9t/10}$
and an even bilinear profile supported in a fixed window.

* For five bounded pure derivatives the centered level $t$ costs at most
  $8 C_\varepsilon (W+1)^4 M L^{(\varepsilon-19/10)t}$, where $W$ is the
  window width and $M$ bounds the fifth derivatives. This gives an explicit
  geometric tail. The finitely many earlier levels have a separate bound.
* It suffices to control the modulus of the pure third derivatives. For
  $C^{3,\gamma}$ the tail converges whenever $\gamma>1/10+\varepsilon$.
  In particular any $\gamma>1/10$ up to 1 works when the one-root estimate
  holds for every sufficiently small positive $\varepsilon$.
* The strict threshold is sharp for this information. At equality there
  are reflection-symmetric, mean-zero finite densities satisfying the same
  unit test bound for which the signed comparison grows linearly in $N-s$.
  This remains true with $\varepsilon=0$. The example concerns abstract
  scalar arrays. It gives no lower bound on the physical array.

The proof centers the periodization on **the actual fine offsets**. There
is no continuum integration error and no total variation bound on individual
coefficients. The argument also works when contributions assigned to
different roots have overlapping support. It addresses the norm issue in
the [review of (19a)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L755-L763).

## How to read and check it

| Question | Proof or entry declaration |
|---|---|
| How are the normalization, the signs and the one-root premise fixed? | [Proof, §§1–2](proof.md), [`allocated_price`](ScalarCentering/Pullback.lean), [`mark_split`](ScalarCentering/Marks.lean) |
| How are the support and the derivatives estimated? | [Proof, §§3–4](proof.md), [`smooth_grid` and `modulus_grid`](ScalarCentering/Profiles.lean) |
| What is the bound for all scales? | [`smooth_marks`, `holder_marks` and `full_subtraction`](ScalarCentering/SmallCell.lean) |
| Which reflections survive? | [Proof, §5](proof.md), [`mark_action`](ScalarCentering/Covariance.lean) |
| What fails at equality? | [Endpoint example](endpoint.md), [`sharp_marks`](ScalarCentering/Obstruction.lean), [`endpoint_obstruction`](ScalarCentering/Sharpness.lean) |
| How can the proofs be replayed? | [Commands, declaration list and author receipts](replay.md), [checker](verify.py) |

## Boundary of the claim

This is a conditional input for the reflection step of (19).
The mark here carries the degree-one scalar of an even insertion.
The vacuum scalar in [`LatticeDag.Energy.Disk` and `EnergyGrowth`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L33-L92)
has a different role. Identifying the actual generated array, proving its one-root
size and its input covariance, and the filled-torus pairing, relation limits
and energy comparison in [the following paragraphs](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e325b417dc0ca6f56edf94f385a1dd475cb23a4/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L579-L616)
remain outside these theorems. The existing prescription for averaged
marks and its translation invariance are used as in the notes. There is
no change to the statement files, scores or open list.

Independent review requested for the physical allocation, the dependence
on $h,W$ and the exact scope of the endpoint example.
