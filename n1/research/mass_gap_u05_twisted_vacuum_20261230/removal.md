# Removing the auxiliary comparison

The unconditional finite estimate is between **two auxiliary**
integrals. This file describes the conditional passage to the physical
comparison in [Vacuum energy, Lemma 2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L258-L328).
The large-period limit plays no role here.

## Quantifiers and observables

Fix a [coupling family and disk](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/lattice_gap_dag_20261229/LatticeDag/Energy/Family.lean#L23-L66),
a period index $i$ and $\delta$ in the real interval. Let $N$ grow
through the original cutoffs. Use the two quantities **as defined**
by `Energy.ZA` and `Energy.ZP`. In particular $Z_A$ uses the norm
and $Z_P$ the real part. Both have physical mass zero.
The original subtraction $w_N=S.w(\delta,i,N)$ is common to the two.
A [schedule](Schedule.lean) selects $u_N\ge0$ and $m_N\in\mathbb R$.
Both auxiliary integrals use that schedule, the original size and
the original bare coupling. The auxiliary subtraction $v_N$ is also
common. The trajectory laws give nonnegative coupling and eventually
even size at least four, using positive physical side and $a_N\to0$.

For these choices the Lean objects [`Inputs`](Transfer.lean) and
[`Fit`](Fit.lean) specify **sufficient hypotheses**. The latter
implies the former. The theorem [`Inputs.compare`](Transfer.lean)
actually gives, for each $\epsilon>0$ and all sufficiently large $N$,
$$
  |e^{-w_N} Z_P(N)| \le e^{-w_N} Z_A(N)+\epsilon .
$$
Dropping the absolute value is exactly [`twist_bound`](Target.lean).
The two criteria quantified over boxes and real couplings are
`LocalBounds` and `PacketBounds`. Neither asserts that the same
choice works at different periods or that the family itself exists.

## Data needed on a common lift

Write $a,b,p,r$ for the original A, auxiliary A, original P and
auxiliary P arrays. Each lives in the same measured coordinates
at a given $(s,N)$, and the space may vary with both indices.
Use the distances in those coordinates. The estimates must include
the exceptional rows and the scalar coordinate extracted at that
step. The scalar functional $\pi_{sN}$ is the same for all four.
[Extraction](Extraction.lean) asks for a Lipschitz bound $W_s$ on
$\pi_{sN}$, which may include the multiplicity of the roots.
Here $W_s$ denotes our proof weight below, independent of the
allowance of the same letter in Gram trajectory.

Choose $B\ge1,\ c>0,\ b_*>1$, independent of $N,s$. They may
depend on the fixed period and coupling. [Scale](Scale.lean)
uses
$$
 L_s=e^{B(s+1)},\qquad W_s=e^{B(s+1)^2},\qquad
 E_s=B e^{-c b_*^s}.
$$
A fixed power of volume growth fits under $W_s$ after adjusting $B$.
The quantities $L_s$ are bounds on **one** step.

| Hypothesis of `Inputs` | What it requires |
|---|---|
| `comparison` | $d(a_{sN},b_{sN})\to0$ at each fixed $s$. |
| `seam`, `other_seam` | For $(a,p)$ and $(b,r)$, write $D_{sN}$ for the pair distance. Require $D_{NN}\le E_N$ and $D_{sN}\le E_s+L_sD_{s+1,N}$ whenever $s<N$. |
| `same_step` | For each fixed $s$ and all late $N$, $d(p_{sN},r_{sN})\le L_s d(p_{s+1,N},r_{s+1,N})+\eta_{sN}$ where $\eta_{sN}\to0$. |
| `terminalA` | The difference of the two A readings after their respective subtractions is bounded by a fixed multiple of $d(a_{0N},b_{0N})$. |
| `terminalP`, `sizeP` | After the two additional P corrections defined below, the P readings differ by at most a fixed multiple of $d(p_{0N},r_{0N})$ and the auxiliary P reading is bounded. |

## Fixed-level argument

[Decay](Decay.lean) proves $C=\sum_s W_s^2 E_s<\infty$ and
$\sum_s W_s^{-1}<\infty$. Indeed $9B s^2<c b_*^s$ eventually.
Both $W_s L_s\le W_{s+1}$ and $W_s^2 L_s\le W_{s+1}^2$ hold.
Multiplying the seam recursion by $W_s^2$ and summing down from
the bare level gives
$$
   W_s^2 D_{sN}\le\sum_{s\le t\le N} W_t^2 E_t\le C.
$$
[`SeamBound.expense`](Winding.lean) retains the finite-sum
inequality. In particular $W_sD_{sN}\le h_s=C/W_s$ with $h$
summable, for both pairs.

Now put $d_{sN}=W_s d(p_{sN},r_{sN})$. At a **fixed** high
level $k$, the triangle inequality through $a,b$ bounds $d_{kN}$
eventually by every number strictly larger than $2h_k$. At any
fixed lower level $s$, the common step gives
$d_{sN}\le d_{s+1,N}+o_N(1)$. For a proposed strict upper bound
choose a strictly smaller intermediate bound still above $2h_k$.
The error eventually fits in this slack. Descend through the finitely
many levels to $s$.

Given $\epsilon>0$, first choose $k\ge s$ with $2h_k<\epsilon$,
then take $N$ sufficiently large. [`fixed_level`](Descent.lean)
therefore gives $d_{sN}\to0$. This replaces the moving intermediate
level in (7c) and (7d) for this limit statement. It yields no
$2^{-N/4}$ rate and requires no uniform limit of the step errors
over a growing range of $s$.

## Scalar correction and terminal readings

Set
$$
 x_N=\sum_{s=0}^{N}\big(\pi_{sN}(p_{sN})-\pi_{sN}(a_{sN})\big),\qquad
 y_N=\sum_{s=0}^{N}\big(\pi_{sN}(r_{sN})-\pi_{sN}(b_{sN})\big).
$$
Each summand is bounded in absolute value by $h_s$. At a fixed
level the difference of these two summands tends to zero by pairing
$p$ with $r$ and $a$ with $b$. Extend both summands by zero above
$N$. Dominated convergence with bound $2h_s$ gives $x_N-y_N\to0$
by [`Extraction.limit`](Scalars.lean). Both corrections are bounded.

The terminal P readings are
$$
 d_N=e^{-(w_N+x_N)}Z_P(N),\qquad
 f_N=e^{-(v_N+y_N)}\widetilde N_P(N).
$$
The hypotheses now give $d_N-f_N\to0$ and bounded $f_N$.
The sign of the correction on restoring the common A subtraction
is **positive**. The restored difference equals
$$
 e^{x_N}\{d_N-f_N+(1-e^{-(x_N-y_N)}) f_N\}\longrightarrow0 .
$$
This is [`Inputs.remove_P`](Transfer.lean), the comparison (7a).
Either scalar correction may oscillate. For A the terminal estimate
already gives convergence of the difference after subtraction.
Apply the common positive factor $e^{-v_N}$ to the finite theorem
and split the two errors at $\epsilon/2$.

## A sufficient route from local estimates

The fields of [`Fit`](Fit.lean) allow a second entry to the argument.
They do not assume convergence in the cutoff.

1. [Feedback](Feedback.lean) uses the local update inequalities of
   [Gram trajectory §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_gram_trajectory_dec25.md#L160-L199).
   The last two levels cost at most 2 in the fitted units. Below them
   the regular step, mass step and lower triangular coupling sum each
   have the stated $1/64$ bound. Take a maximizer of the excess of
   $e_j$ over $4(1/2)^{N-j}$. A positive maximum is below the last
   two levels and gives $e_t\le2e_j$ for $t\le j+1$. Every update at
   $j$ is then at most $e_j/32$, impossible. This proves
   [`Feedback.rate`](Agreement.lean).
2. [Cover](Cover.lean) asks for two expansions into a common index
   set with agreement below cost $c b_*^s$ and an absolute sum of
   the differences weighted by the exponential of that cost at most
   $B$. This gives $E_s$. In [`SeamSteps`](Steps.lean) the intermediate
   array is meant to be the magnetic step applied to the A input.
   The cover estimate compares outputs at fixed input. The other
   comparison changes the input in the magnetic step.
3. [Line](Line.lean) uses an analytic line through both outputs,
   at parameters $0,t$. Its open disk of radius $R$ has norm bound
   $H$, the second output has norm at most $H$ and $2H\le L R$.
   Schwarz's lemma gives distance at most $Lt$ when $0\le t<R$.
   For $t\ge R$ use the diameter bound. In [`PairSteps`](Steps.lean)
   the input distance also includes $C_s(e_s+e_{s+1})$ for the
   fitted numbers. Only a fixed-level constant $C_s$ is needed.
4. [Bra](Bra.lean) asks for representations of both terminal readings
   as real parts of integrals over one space. A pointwise holomorphic
   line bound and an integrable majorant of uniformly bounded integral
   control the difference and the second reading. This suffices for the
   terminal estimates. An argument that bounds the integrated readings
   directly can instead use `Inputs`.

## Remaining construction

For a scientific application, fix the heat trajectory, the common
lift, the actual regular and exceptional arrays, and the scalar
coordinates **before** testing the inequalities. In particular the
periodization bound must count winding supports even in the first
heat step. The P corrections must include the extracted short constants
and all scalar terms of the reset and entry operations. A normalization
fitted separately to the P partition function would not implement
the comparison of the notes.

The Lean interfaces allow witnesses. They do not construct these
particular arrays or certify their provenance from the microscopic
expansion. See the required winding and input estimates in
[Vacuum energy, Lemma 1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L160-L211)
and [Lemma 2(i)–(v)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md#L267-L328).
The finite inequality and fixed-level deductions stand independently
of whether those estimates are eventually supplied.
