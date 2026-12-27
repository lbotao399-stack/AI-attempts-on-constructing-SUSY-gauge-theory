# Both action derivatives at the microscopic start of a measured product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3d8c32204ee840a776acbda52310da3ed6335503**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Cells (1)–(7)](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Force (1)–(7)](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Suffix (1)–(5)](overlap_equation_suffix_dec27.md)
  **5fa8743df1527e46395b40f01ea808a230f12692**.
* [Curvature (1)–(13)](overlap_equation_curvature_dec27.md)
  **0e836e7dd081b9be914b7d5d1250124e2c7264eb**.
* [Transport (1)–(4)](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Regular (2)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Placement §1](overlap_channel_step_dec27.md)
  **328d10ad20e7a524510b4b4fa05ad884f96c83eb**.
* [Breaking (1)–(12)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Basis §1](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Fields (3)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Supercurrent (4)–(8)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Equations (7)–(11)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Products §§1–4](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Mixed starts (1)–(5)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Fixed limit §§1–4](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Comparison (1)–(3)](overlap_joint_covariance_evaluation_dec27.md)
  **b05723c06ecd352845b0eed53e1d945ec387f16e**.


## 1. Size of the physical change of basis

Use $r=r_{9/2}$, the fixed reference level
of Curvature. Write $a=a_N$ for the spacing,
$M_{i,l}=a_i/a_l$, $M=M_{0,N}$ and
$y=x_N=x+(11/(3\pi^2))\log M$ as there.
At the microscopic end take the Wilson force
$G_W$ or the whole force $G_W+G_w$ including
the derivative of the smooth face factor,
in the units of Curvature §2. Denote either
row by $G$. Use the physical vector $V$ of
Curvature §1 for the local field
$(\nabla_\mu F^{\mu\nu})\cdot\gamma_\nu X$.
Here $\nabla_\mu=\partial_\mu-iA_\mu$ acts by
the commutator on adjoints, $F_{\mu\nu}$ is
the curvature, the dot uses the real adjoint
metric and $X$ is the centered gluino.
The contraction uses the Euclidean metric
and the Clifford matrices of Supercurrent.
One can also keep any bounded physical vector
in this multiplicity, with the reflected rule
for the opposite output.

Use derivative-profile coordinates in mesh
units as in Curvature §4. Thus the profile
is tested on $a_l\partial f$ at level $l$.
In Columns (6) the change from $\rho_l\partial f$
to these coordinates multiplies the coefficient
by $\rho_l/a_l$. This is done at **both** ends
of each map, so internal conversions cancel.
In these units write $\mathcal L_{N,r}$ for
the original physical lift of Columns (7),
$c=a_r^4\mathcal L_{N,r}V$ and $c_3$ for the
third field component, in the order
$(v_1,v_2;x_1,x_2,x_3)$ of Basis. Retain
all these coordinates, including the two
profile derivatives. Put $Z_N=k_1/(a_N\Lambda_N)$
for the current multiplier of Breaking.
We first prove, for every $\delta>0$,
$$
   |c|/Z_N+\|\mathcal L_{N,r}^{-1}\|Z_N |V|
        \le C_{r,\delta}\exp(C_{r,\delta}y^\delta)|V| .            \tag{1}
$$
A bound by $C_{\epsilon,r}M^\epsilon$ would
not suffice below.

Denote the five-coordinate matrices with
the child sum of Breaking (4) by $\mathcal M_l$.
They may use a different raw right inverse
from Columns. The two raw maps have the same
five readings. Indeed the three field entries
have reading the identity by Fields (5), and
the two profile entries on an affine test give
the two current coefficients. No constant
profile reads an odd field of lower weight
in this channel and there is no three-slot
multiplicity by Supercurrent, Lemma 2.
The choices of Columns §1 respect the slot
number. In particular these five raw columns
are finite one-slot stencils. The difference
from the raw Breaking column on a vector $v$
has zero readings and cost $C_{J_N}|v|$
in Breaking (3), by the finite difference
form and the mesh factor on a profile derivative.
Here $J_l$ is the smoothing index of the schedule.

Propagate the difference down from $N$ to $r$
using the common placements of Placement §1.
For its unread part use Breaking (5), subtracting
the Breaking column with the regenerated readings
at each step. Thus for $r\le l<N$ the newly
produced vector $z_l$ has the bound
$$
             |z_l|\le C_{J_N}|v|
             \prod_{\substack{l<k\le N\\\mathrm{steps}}}
                                   C_{J_k}L_k^{-3/2},
                  \qquad L_k=a_{k-1}/a_k .
$$
This is Breaking (10) with zero initial reading.
The readings at $r$ of the actual propagated
physical column are $\mathcal L_{N,r}^{-1}v$.
Indeed the child count in the forward map is
$L_k^4$ by Columns (4), (7) and the lift at
$r$ reads as the identity on this channel.
In the triangular reading of Columns §4
there are no pairs of unequal total weights
in this multiplicity. All profile conversions
here are identities of readings on affine tests.
No reverse estimate of the full test norm by
the mesh norm has been used. Solving the
recursion for the regenerated readings gives
$$
 \begin{aligned}
 \mathcal L_{N,r}^{-1}v
      &=\mathcal M_r\cdots\mathcal M_{N-1}
           \left(v+
              \sum_{\substack{r\le l<N\\\mathrm{steps}}}
                 (\mathcal M_l\cdots\mathcal M_{N-1})^{-1}z_l
           \right),\\
 \left|\sum_{\substack{r\le l<N\\\mathrm{steps}}}
                 (\mathcal M_l\cdots\mathcal M_{N-1})^{-1}z_l\right|
      &\le C_{J_N}|v|
            \sum_{\substack{r\le l<N\\\mathrm{steps}}}
                    \prod_{\substack{l<k\le N\\\mathrm{steps}}}
                                (4 C_{J_k}/L_k)
           \le |v|/2 .
 \end{aligned}                                                     \tag{2}
$$
Use Breaking (1), (6) with the finite stencil
costs included, taking $N$ sufficiently large.
The last step absorbs $C_{J_N}$ and each
additional one costs at most $1/3$. The
parenthesis in the first line has operator
norm at most $3/2$ and its inverse at most two.

Transport (1) now controls the forward physical
product at scale $M_{r,N}^{-1/2}h_rt_r/(h_Nt_N)$
and its inverse at the reciprocal scale, both
up to factors $2\exp(C S_N^{1/2})$, where $h_l,t_l$ are
the slot and link units and $S_N=\exp((\log\log y)^2)$.
Also $\rho_N=\|\mathcal M_0\cdots\mathcal M_{N-1}\|$
of Transport satisfies
$c_d\beta_N\le \rho_N/(a_N\Lambda_N)
\le C\exp(C S_N^{1/2})$ with $\beta_N$ the
fitted inverse coupling before the collar
shift. Use $k_1=(1+|q_N|^2)^{-1/2}$ bounded
away from zero by Breaking (9). These estimates
with $r$ fixed prove (1) since $S_N^{1/2}$
is below every fixed positive power of $y$.
Here $\rho_N$ in the transport estimate is the
matrix norm, unrelated to the test length of
Columns.

## 2. A microscopic stencil in the measured integral

Use $\mathcal D_N$ for the **physical** raw
column and $\mathsf w(G)$ for the vector in
Curvature (5) obtained from the actual force.
Take the row exactly as in Curvature (6),
$$
  U=\frac{c_3}{\mathsf w(G)_3}\,G+
        \mathcal D_N\!\left[c-
                 \frac{c_3}{\mathsf w(G)_3}\mathsf w(G)\right] .    \tag{3}
$$
The second term has zero third field coordinate.
Both $|\mathsf w(G)|\le C$ and
$|\mathsf w(G)_3|\ge1/2$ hold eventually.
By (1), after taking out $Z_N$, all five
coefficients satisfy the hypotheses of Force
§1. We verify here the use of the added
one-slot stencils in Cells.

* At each prescribed end their cost is bounded
  by $C_\delta M^{1/2}\exp(C_\delta y^\delta)$
  including the weights by Force §2, (1) and
  Fields (4)–(5). All offset sets are finite,
  with the same property for the number of
  roots at the end. On failure the cost before
  these coefficients is polynomial in $y$.
  No cutoff is needed on these stencils.
* On the regular chart the initial norms for
  the two equal-charge copies in Force §3 use
  bounded finite stencils with the incident
  tests of Columns §1. For one derivative of
  a slot, the two neighboring centered slots
  have coefficients of the original size.
  There is no inverse spacing in an unscaled
  mesh difference. For an explicit derivative
  on the profile absorb $a_N\partial f$ into
  a bounded smooth test family, using one
  extra derivative. Thus the per-anchor and
  hit bounds of Force (4)–(5) use the same
  starting powers, with weights $7/2,3$
  for the two possible numbers of labels.
  The positive complete-line calculation uses
  just a chiral row and its partner. It applies
  to these sums of displaced slots. The event
  and probe induction of Force §§4–5 therefore
  gives its (1)–(2) and the omission rule.
* For the projected bound Suffix (1), use
  Curvature (7) with empty complementary list
  for (3) together with Limits (1). There are
  no incident terms on that list and no scalar
  on a single odd insertion. Separately for any of these
  stencils with unit coefficient times $Z_N$,
  the physical vector is
  $a_r^{-4}\mathcal L_{N,r}^{-1}Z_N v$ for a
  unit coordinate $v$, bounded as in (1).
  Its product on the empty list is the actual
  one-label column. Thus Suffix (1) holds also
  separately. The cost of the omitted roots,
  the dependence radius and the early and late
  hits in Suffix are the ones just verified.
  There is no change in the second moment of
  the common prefix in Cells (6).

Consequently Cells (2) holds for (3), with
the direct measured incidences present.
With $t$ the fixed level of that comparison,
choose $s=t$ in Curvature (7) with empty
complement. In the notation of Cells, let
$\mathcal H_{t,N}(V)$ now denote the normalized
output at $t$ with the ordinary physical label
$V$ started at $N$. Write $W_*(\widehat Z\,dH)$
for the measured coefficient of Cells (1) on
the graph $W$, with product probability Haar
$H$. Then
$$
 \boxed{\displaystyle
 \big\|\nu_U-W_*(\widehat Z\,dH)\otimes\mathcal H_{t,N}(V)
                       \big\|_{\rm TV}
       \le C_{t,d}|V|
       \big(\exp(-c_* y^{1/5}\log y)+M^{-1/20}\big).}               \tag{4}
$$
The tests lie in bounded sets of the stated
smooth norms. The tensor sign includes the
permutation of the original odd labels. The
bound is simultaneous on all output coefficients
at fixed $t,d$. The two uses of $V$ have precisely
the same units. At a zero of the face factor use
the weighted derivative, with the removal of the
value cutoff of Force §2 before passage to the
limit.


## 3. Other physical positions

Fix the observing level $s<t$ and period $d$.
Take any physical polynomial list $I$ of Mixed
starts §1, at a positive physical distance from
the distinguished position, with arbitrary
coincidences within $I$. Start $I$ at $t$
including all the prescribed numbers. Use
the exact ordered output operations there on
the left side of (4), then transfer down to
$s$ with its history. Denote the resulting
joint coefficient measure by $\nu^{\rm mix}$
as in Mixed starts. Then
$$
 \begin{aligned}
 &\big\|\nu^{\rm mix}
  -W_*(\widehat Z\,dH)\otimes\mathcal H_{s,N}(V,I)\big\|_{\rm TV}\\
 &\quad\le C_{s,d,I,t}|V|
      \big(\exp(-c_* y^{1/5}\log y)+M^{-1/20}\big)
          +C_{s,d,I}|V| M_{s,t-1}^{-1/20}.                         \tag{5}
 \end{aligned}
$$
Indeed on the tensor factor in (4) these
operations produce precisely the two starts
of Mixed starts (1), since intergroup contacts
have diagonal support. At fixed $t,d$ the
ordered operators on the difference have
bounded norm by Products (12) as in Mixed
starts §4. On the separated groups the second
error is Mixed starts (1) for the entire
$V$-label, with no cutoff-dependent cost of
the vector $c$. On a compact separated joint
test take the product boxes and Fourier
estimates of Comparison (3) with the necessary
extra derivatives in §2. This uses the same
test in the two terms of each difference.

One can replace the physical marginal on the
right of (5) by either of the shrinking loop
products $\mathcal H_{s,t}(V,I)$ of Curvature
(4), at the cost of increasing the second
constant. The two choices there have sides
one and two and the side-two area divisor
four. This proves the comparison with the
continuum force through either choice while
the **measured** insertion on the left uses
the actual derivative on the original links.
No change is made in the measured correction
or in its contractions at any $N$. Take $t$
to infinity after the cutoff estimate at fixed
$t$, or use the slow diagonal of Fixed limit
§2 paying also the first term of (5). Only
then take the selected period limit on the
prescribed local tests. This argument does
not use the simultaneous moving stop of
Curvature (11).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
