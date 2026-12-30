# Logarithmic running in the sectors of the selected mixture

The conclusion is [`Programme.RunningSectors`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean#L415-L435).
In particular the six fields, the connected holomorphic
functions and the two sequences used in
[`LogRunning`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean#L162-L185)
must work simultaneously. A sequence selected separately for
each pair of matrix entries would be insufficient.

## 1. Hypotheses of the Lean reduction

Take a programme with `Tie`, `FieldOperators` and `LorentzRestored`.
Use [the two analytic facts](positivity.md) about theories with
fields and positive energy. The remaining input
[`RunningInput`](Nodes.lean) involves the **mixture** and its
finite-lattice readings alone.

For each selection with zero energy it asks for one [batch](Observations.lean).
The batch fixes six physical representatives $V_p$ of filtration
level six, self-adjoint after `read`. It specifies two sequences
of lengths $r_n,s_n$ in $(0,1)$ tending to zero with
$$
   s_n/r_n\longrightarrow0,\qquad
   \log(1/r_n)/\log(1/s_n)\longrightarrow1/2.
$$
At each index use a dimensionless positive bump radius $\rho_n$
at most $1/16$ and at least $s_n/r_n$. The specific construction
[by matching](matching.md) has $\rho_n\to0$. The abstract
implication itself only needs the inequalities and the accuracy
of the two smoothed values.

For $d=r_n,s_n$ put $D_d=\mathrm{diag}(\ell_d,\ell_d,1,1,1,1)$,
$\ell_d=\log(1/d)$. For every $p,q$ and $z=1,-1,i,-i$, use
$$
       W=d^3((D_d)_{pp}V_p+z(D_d)_{qq}V_q).
$$
Measure $W^*,W$ at the two profiles with dimensionless gap
$t\pm4\rho_n$ at $t=1,2$. Also measure the real part of the
reflected product of the pair with itself. The target of the
first reading is
$$
       c=t^{-6}\left(2+2\delta_{pq}\operatorname{Re} z\right).
$$
The second target is $|c|^2$. All these readings are of ordinary
products. No connected subtraction or sector average has been
inserted at finite volume.

[Grid](Grid.lean) requires that for each tolerance the bounds
hold for all sufficiently late $n$, then periods and then
cutoffs, allowing the thresholds to depend on preceding choices.
Using the selected limits, [grid_iff_fits](Finite.lean) proves
equivalence to convergence of the two readings of the selected
Schwinger family to these targets. [Grid.transfer](Finite.lean)
uses `Tie` to convert those values to the mixture integrals.

## 2. Control of the sector errors

Fix any decomposition $D$ satisfying `Decomposes`. At one
batch index and one row, write $U$ for the first reading and
$B$ for the second reading of the mixture. Write $b_a$ for
the smeared pair in the theory of sector $a$. Use zero on the
exceptional set where its operator clauses fail.

The common compact approximation gives words $w_j$ for which
the two mixture readings converge to $U,B$ and the first
reading in almost every sector converges to $b_a$.
In [the fourth-cumulant estimate (1)](../proof.md) replace the
left integrand by its minimum with one. The integral only
decreases. Dominated convergence now gives
$$
 \int\min\{|b_a-c|^2,1\}\,d\mu(a)
    \le B+|c|^2-2\operatorname{Re}(U\bar c).               \tag{1}
$$
This also proves the measurability needed for the truncation
up to null sets. In Lean [Truncation](Truncation.lean) supplies
the bounded convergence argument, [Read](Read.lean) proves
the inequality and [Selected](Selected.lean) constructs the
required limits from the original labels. In particular there
is no interchange of an unbounded limit with a sector integral.

The right side of (1) tends to zero as $n$ increases. For
each $\epsilon>0$, divide the left estimate by
$\min(\epsilon^2,1)$ to bound the probability of
$|b_a-c|\ge\epsilon$. There are only
$2\cdot2\cdot6\cdot6\cdot4\cdot2=1152$ indices, covering
both scales, both central gaps, ordered label pairs, four
phases and both inequalities. Successively extract a subsequence
of almost-everywhere convergence, retaining the previous limits.
[common_readout](Simultaneous.lean) does this for any finite
index set. Along that same subsequence and on one set of full
measure, all the first readings have the stated limits. The
subsequence may depend on $D$.

## 3. The exact four time pairs

In one such sector take the common uncentred continuation $G$
and define the matrix
$$
 A_d(x,y)=d^6 D_d G(xe_0,ye_0) D_d
$$
at Euclidean points. By [expand_mix](Family.lean), the point
function of $W^*,W$ is $Q_z(A_d)=A_{pp}+z A_{pq}+\bar z A_{qp}+A_{qq}$.
The [positive spectral bound](positivity.md) puts it between
the two readings of §2 whenever $|(y-x)/d-t|\le\rho_n$.
The same measure works for all translations of the time pair.
Consequently $Q_z(A_d)$ tends to $c$ for every phase.
The identity
$$
  A_{pq}=\tfrac14\big(Q_1-Q_{-1}-i(Q_i-Q_{-i})\big)
$$
holds even for a nonsymmetric matrix. [Polarization](Polarization.lean)
and [Target](Target.lean) give convergence of the whole matrix
to $t^{-6}I_6$.

Use this with $r=r_n$, $s=s_n$ as follows.

| $d$ | $x$ | $y$ | $(y-x)/d$ | $t$ | limit |
|---|---|---|---|---|---|
| $r$ | $0$ | $2r$ | $2$ | $2$ | $I_6/64$ |
| $r$ | $r$ | $2r$ | $1$ | $1$ | $I_6$ |
| $r$ | $0$ | $r+s$ | $1+s/r$ | $1$ | $I_6$ |
| $s$ | $r$ | $r+s$ | $1$ | $1$ | $I_6$ |

The third row uses $s/r\le\rho_n$. The fourth may have
a large common translation in units of $s$. No uniform
continuity in that translation is needed. These are the four
applications in [Cyclic.lean](Cyclic.lean).

## 4. Removing the one-point terms

Write $v_p$ for the constant expectation density of the fixed
label in this sector. The connected continuation is
$F_{pq}=G_{pq}-v_pv_q$ by [the original Continues.connected](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d1253f15e1c9806f4c9092b5649d124b4c277787/n1/research/lattice_gap_statement_20261229/LatticeGap/Nonfree.lean#L136-L163).
The scaled rank-one subtraction tends to zero entrywise since
$d^3\ell_d\to0$ and $d^3\to0$. The proof needs no bound on
$v_p$ uniform in the sectors. See [Scale](Scale.lean),
[Subtract](Subtract.lean) and [Raw](Raw.lean).

All four limits therefore hold with the **same** connected
functions and $M=I_6$. Its determinant is one and it commutes
with every `twoFour`. [Running](Running.lean) constructs the
literal `LogRunning` witness and [Batch.ae](Sector.lean)
supplies it almost everywhere. [grid_running](Nodes.lean)
quantifies over all the selections and decompositions required
by the node. Combining with the fourth-cumulant argument gives
[nonfree sectors](Nodes.lean), and
[finalNonfree](Conclusion.lean) passes this to the existing
mass-gap theorem with all its other construction hypotheses
still explicit.
