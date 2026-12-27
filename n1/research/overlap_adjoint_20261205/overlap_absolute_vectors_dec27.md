# The charged vector quotient in bare units

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b08e9fc95c559b3cebf4e21390c6cc5df74c95af**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Rank §§1–4](overlap_physical_current_rank_dec26.md)
  **680870b84f434651c43bf73965bf221847f8dded**.
* [Stencils (1), Lemma 1](overlap_composite_step_dec25.md)
  **00e1f47fca40616f1b903db9a731aa1e24dd7e00**.
* [Equations (6)–(14a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (3)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Breaking (1), (14)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Fields (3)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Charge §§1–4](overlap_schedule_charge_equivariance_dec27.md)
  **774f7d196de902755b396a1c8f978bb5ead849b0**.
* [Step (3)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Trace (2)–(4)](overlap_regulator_trace_dec27.md)
  **ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b**.
* [Witness (15)–(22)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Contact (2)](overlap_regulator_contact_dec27.md)
  **0ffe727ea77ee197c1e3dd19444332640ebde5b7**.
* [Reflection (13)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Selection (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.


## 1. The quotient needed at the upper endpoint

Take the increasing schedule of Step and
Selection, with the same delays and the
same almost-every-coupling and energy
selections. Use $a_s$ for the spacing at
level $s$, $N$ the top depth, $h_N$ its
slot weight and $\beta_N$ the common top
inverse coupling of Trace, before the
collar shift. The period $d$ is fixed
in the cutoff limit. All tests below use
the original normalized functional
$\omega_{d,N}$ in field order.

Take $g$ smooth and compact in one
coordinate chart and $W$ a separated
charge-two bilinear test of Rank §4,
in a bounded reference vector. One can
also use a fixed separated product of
bounded local reference labels of that
total charge. Use only separations with
a fixed positive margin. The charge is
the excess of plus over minus centered
letters modulo four. Let $X$ denote the
centered letter and $P_\pm$ its two
chirality projections. In the order of
Contact (2), with $C$ the spin charge
matrix and the dot the adjoint pairing,
put
$$
 \begin{split}
 \mathsf M_\pm(o)&=\tfrac12 X(o)^T C P_\pm X(o),\\
 \mathsf M_\pm[g]&=
    \sum_{\substack{o\\\mathrm{fine\ sites}}}
                  g(a_No)\mathsf M_\pm(o),\\
   -a_N\mathsf M_\pm[\partial_\mu g]
     &=-\sum_{\substack{o\\\mathrm{fine\ sites}}}
               a_N(\partial_\mu g)(a_No)\mathsf M_\pm(o).
 \end{split}                                                       \tag{1}
$$
The last line represents the derivative
of the field.

Take a vector row $R_N(g)$ of charge two
with the site sum as in (1), **without**
a slot divisor. We need the following
two cases.

* A combination of bare weight-four
  stencils and the two profile terms in
  (1), with bounded coefficients.
* A raw row with two slots, profile at
  the root, satisfying the one-label
  bounds of Equations, Lemma 2(a), after
  division by $h_N^2$. A fixed displacement
  of the profile in lattice units is
  allowed. For a chain keep the profile
  at the root and track the actual
  support. Assume the same moment and
  tail bounds at the short reading as for
  Rank (5).

Use the vector transformation under proper
signed rotations, allowing the fixed spin
matrix isomorphism from a pair of opposite
outputs to a vector. Take the readings of
$h_N^{-2} R_N$ in the stencil basis of
Columns, with $a_N$ as the length in the
profile coordinate. In particular the
slot tests multiply back by $h_N^2$.
Suppose the readings converge. In the
limit use integration by parts and the
free Dirac equation on the two slots.
Write the result as the combination of
$\partial_\mu\mathsf M_+$ and
$\partial_\mu\mathsf M_-$ with coefficients
$\lambda_+$ and $\lambda_-$, respectively,
in the same output frame.

**Proposition.** For each such component,
$$
 \begin{split}
 \frac1{\beta_N}\omega_{d,N}(R_N(g)W)
   ={}&-\lambda_+\,
            \omega_{d,N}\left(
             \frac{a_N}{\beta_N}\mathsf M_+[\partial_\mu g]W\right)\\
      &-\lambda_-\,
            \omega_{d,N}\left(
             \frac{a_N}{\beta_N}\mathsf M_-[\partial_\mu g]W\right)
            +o_{d,g,W}(1).
 \end{split}                                                       \tag{2}
$$
In particular (2) applies with both
coefficients zero when the readings
go to zero. For a bounded list of
readings one can use its free quotient
at each $N$ in place of the limit.
The assertion concerns separated
tests. A contact with $W$ would change
the equations used below.

## 2. Six copies before transport

Use the two vector copies of (1).
For the other four use the two
summation-by-parts rows of Rank (2)
and **twice** the two equation rows
of Rank (3). All six are now taken
with the common divisor $h_N^2$.
Thus for one of the two alternating
spin pairs $\alpha,\beta$ of a
chirality, the first row at site $o$ is
$$
 g(a_No)(K_{\alpha\beta\mu}-K_{\beta\alpha\mu})(o)
 +\tfrac12\big(g(a_N(o+\mu))-g(a_No)\big)
                         \ell_{\alpha\beta\mu}(o) .                \tag{3}
$$
Here $K_{\alpha\beta\mu}=h_N^{-2}
X_\alpha\cdot\nabla_\mu X_\beta$, where
$\nabla_\mu$ in Stencils (1) is the
central parallel difference with no
inverse spacing. The link bilinear
$\ell$ of Rank is $h_N^{-2}$ times
the difference of $X_\alpha(o)$ paired
with the forward transport of $X_\beta$
and the expression with the spin labels
exchanged. Take its signed rotation
average as in Rank. At flat links on
constants $\ell$ reads $2X_\alpha\cdot
X_\beta$. Thus the free reading of (3)
is exactly
$$
    g\,\partial_\mu(X_\alpha\cdot X_\beta)
       +(\partial_\mu g) X_\alpha\cdot X_\beta                     \tag{4}
$$
in microscopic units. Indeed the two
slots anticommute. The lattice sum
vanishes identically by reversal of
transport, with the seam signs included.

For positive input the equation row is
$$
   2h_N^{-2}g(a_No)\,X_\alpha(o)\cdot
                 (P_- D P_+ X)_{\dot\beta}(o),                    \tag{5}
$$
with $\dot\beta$ a negative output
component and $D$ the half-overlap.
For negative input exchange the
chiralities. The symbol of $2D$ to
first order in momentum $p$ is
$\mathrm i\gamma^\mu p_\mu$, where
$\gamma^\mu$ are the Euclidean Clifford
matrices. The diagonal band has no
first moment. Rank (5) gives the free
reading $g X_\alpha\cdot(\gamma^\mu
\partial_\mu X_+)_{\dot\beta}$, where
$X_+=P_+X$, with an error tending to
zero from the tail of the chain.
There is no profile reading, since
the profile is at the root. Rank (4)
gives on $W$ a bound
$C_{d,g,W}a_N^{-C'}\exp(-c\delta_0/a_N)$
with margin $\delta_0>0$. In particular
the internal deletion multiplies the
matrix element of $W$ alone, zero by its
charge on each link configuration. The
other deletions reach $W$.

Rank §1 counts six vector copies.
There are two profile copies, and
the two differentiated spin factors
at each chirality contribute the
alternating and symmetric copies. A
curvature product has charge zero and
a weight-three charged bilinear is a
scalar. The symmetric projection of
(5) on the stencil with equal spin
labels has coefficients
$(\gamma^\mu)_{\dot\beta\alpha}$.
Some such coefficient is nonzero,
and the projection is injective by
irreducibility. Its counterpart has
disjoint input chirality. The alternating
parts of (3) give the other two copies
on a constant profile. The last two in
(1) are independent on affine profiles
since $C$ restricts to a nondegenerate
alternating form on each chirality.
Thus the six limiting vectors form a
basis, with the first four relations
(3), (5) giving precisely the quotient
in (2). In this count Charge, Lemmas
2–4, applies to the full list of low
readings. No equivariance of an isolated
affine spin test is used.


## 3. Elimination at the finite cutoff

Use the one-label proof of Equations
§3 with weight four. We detail the
comparison since an uncontrolled
change of coordinates at the coarse
end could multiply a small error by
an unbounded matrix.

Write $M_{s,N}=a_s/a_N$, $L_i=a_{i-1}/a_i$
and $J_i$ for the observation index at
$i$. Use $a_s$ in the norm of the
profile argument for a single label.
Every profile position is at a descendant
or a fixed microscopic distance from
one. At the ancestor at $s$ the distance
is at most $C a_s$, including (3).
An affine argument at the parent becomes
a constant of bounded norm plus the
affine argument at the child multiplied
by $L_{s+1}^{-1}$. This is why (4) has
coefficient one on its second term.
Using the longer length $b_N^2 a_N$ of
Columns for that comparison and ignoring
the conversion would lose that coefficient.

For any one row with the common divisor
let $c_N$ be its reading in the microscopic
columns. Write $\mathcal D_s$ for the
column lift, $Q_N$ for the difference
from $\mathcal D_N[c_N]$. Recursively let
$z_s$ be the projected coordinate generated
by transporting $Q_{s+1}$ one step,
$Q_s$ the difference from that column, and
$\mathcal L_{N,s}$ the ordered inverse
including the child sums as in Equations
(7). At a fixed reference $r$ above the
weight-four onset, the vector which
reproduces the transported column at $r$
is, in **bare** coordinates,
$$
 \begin{split}
  \mathsf w&=c_N+
        \sum_{\substack{r\le s<N\\\mathrm{levels}}}
                         \mathcal L_{N,s}z_s ,\\
 |\mathsf w-c_N|
 &\le C_{J_N}
        \sum_{\substack{r\le s<N\\\mathrm{levels}}}
          \prod_{\substack{s<i\le N\\\mathrm{steps}}}
                      C_{J_i}^{\,2} L_i^{-1}
    \le 2 C_{J_N}^{\,3} L_N^{-1}\longrightarrow0 .                 \tag{6}
 \end{split}
$$
Here $C_j$ are the pre-ratio bounds
of Breaking (1) enlarged as in Rank (7).
Indeed one inverse step costs $C_{J_i}$
and the transport of a zero-reading row
with the child sum costs $C_{J_i}/L_i$.
The same proof covers a row of the
second type in §1 because it uses just
its norm and the low projection in the
first step. In (1) the profile terms
are themselves microscopic columns.
The finite inverses in §2 are therefore
uniformly bounded also on the six
effective vectors (6).

Solve, at this $d,N$, for the exact
linear combination of the six rows
whose effective vector is that of
$h_N^{-2} R_N$. Every coefficient
is bounded. The last two tend to
$\lambda_+,\lambda_-$ by (6) and §2,
or differ from the free coefficients
on the current readings by $o(1)$
for bounded readings. Subtract this
combination. The effective vector of
the difference is exactly zero.
Equations (8)–(11) bound its array
at $s\ge r$ by
$$
          C_\epsilon M_{0,N}^\epsilon M_{s,N}^{-1}.                \tag{7}
$$
In fact the array is $Q_s$ minus the
lift of the sum of the terms of (6)
from $i<s$, with inverse ending at $s$.
For these terms use
$\|\mathcal L_{s,i}\|\le C_\epsilon
M_{i,s}^\epsilon$ against the decay
$M_{i,N}^{-1+\epsilon}$ of $z_i$,
decreasing $\epsilon$ first. The
remaining sum in $M_{i,s}^{-1+2\epsilon}$
is bounded for $\epsilon<1/2$.

Restore $h_N^2/\beta_N$, bounded by
$C_\epsilon M_{0,N}^\epsilon$ by Step.
The bound becomes $C_\epsilon M_{0,s}^{2\epsilon}
M_{s,N}^{-1+2\epsilon}$. In the larger
profile length of Products the same
bound holds. The proof of Equations
(14)–(14a) now applies directly to
this difference. For clarity, there
is no initial joint mark with the
separated $W$. On the first meeting
use the spare covering decay of Products
(10), retaining the root and all
chain balls, against the fixed power
in $M_{0,s}$. Extract $M_{0,N}^{-1/20}$
from $M_{s,N}^{-1+2\epsilon}$ with
the compensating $M_{0,s}^{1/20}$.
The same decay pays this power, and
the remaining finitely many low steps
and vacuum division are those of (14a).
The one-label scalar and its translation
correction vanish by charge. Hence the
separated error is bounded by
$C_{d,g,W}M_{0,N}^{-1/20}$.

The two rows (3) vanish and (5) gives
the exponential error of §2. The two
surviving terms with divisor $\beta_N$
are bounded on these tests and converge
for convergent reference vectors
by Trace (4), Witness (15)–(22) and
Matching. The field-order sign on two
letters is common to all six rows by
Reflection (13). This proves (2).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
