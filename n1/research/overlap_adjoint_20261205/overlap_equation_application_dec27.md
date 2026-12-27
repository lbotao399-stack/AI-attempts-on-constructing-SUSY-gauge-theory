# The six terms of the physical Ward identity on measured cells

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

* [Gauge (1)–(7)](overlap_equation_gauge_dec27.md)
  **232e958729f7372077482b5c6c944956b7b68348**.
* [Cells §§1–4](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Hits (1)–(7)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Force §2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Surface §1](overlap_equation_surface_dec27.md)
  **dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
* [Measured (3)–(5)](overlap_equation_measured_force_dec27.md)
  **a029db5a1e91d5e5e0e2a22cd24940dbf71c6840**.
* [Curvature (1)–(11)](overlap_equation_curvature_dec27.md)
  **0e836e7dd081b9be914b7d5d1250124e2c7264eb**.
* [Coefficients (2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Contacts (1)–(12)](overlap_equation_contacts_dec27.md)
  **6cedeb16068724934f00b64d74d5d7a1912d32c1**.
* [Velocity (1)–(4)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Distance §§1–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Rows §§1–2](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Matrix (1)–(4)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Parts (1)–(8)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Rough (1)–(5)](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Weights (1)–(3)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Retained (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Hybrid (1)–(5)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Batches §§1–2](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Events (1)–(6)](overlap_original_current_events_dec27.md)
  **066f39f36f9cdcb43d754ad9b3caa4b87225b948**.
* [Prescription §§1–4](overlap_original_current_prescription_dec27.md)
  **ead8c229f462735691838a261f357c34e3747886**.
* [Ward (1)–(3)](overlap_original_current_ward_dec27.md)
  **5ebe06f7204ec638758fd011d6a364b08e2ecc68**.
* [Ordered (1)–(10)](overlap_gap_ward_ordered_dec27.md)
  **b2bf9f90cbcfe5e63dd023f240339b1b9c12dd95**.
* [Bare (7)–(19)](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Marked (6)](overlap_marked_identity_dec26.md)
  **42e7bd87deb31f5a72dc61563e70c0e81b69614a**.
* [Selection §1](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Fixed limit (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Output (1)–(5)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.


## 1. Six insertions in one measure

Use Selection, first removing the cutoff
at a fixed large selected period $d$,
then taking the selected period limit.
Retain the almost-every-coupling and
zero-energy selections. Let $a=a_N$,
$M=M_{0,N}=a_0/a$, $y=x_N$ and
$S_N=\exp((\log\log y)^2)$ as in Force,
and $Z_N=k_1/(a_N\Lambda_N)$ as in
Matrix. Use a smooth lifted spin profile
$f$. Denote the positive central physical
difference by $\partial^c$.

Use every coefficient in the physical
domain of Gauge §1. In particular keep
the measured graph $W$, bounded Borel
tests, all ordinary, noisy and corrected
equation slots at finitely many fixed
positive nested widths with their shared
paths and noise, and arbitrary further
physical polynomial positions $I$.
Use unrestricted color coefficients of
these sources, in the specified order.
We allow **all** coincidences. In this
note use no additional auxiliary history
observation. The initial measured
diagonal uses the retained placement of
Fixed limit for $I$. The distinguished
stencil will actually be integrated at
$N$. Write $\nu$ for its original normalized
coefficient measure as in Gauge, including
the ordered operations on $I$.

Use $b_i$ in the order of Rows, namely
product, Bianchi, force, collar, kinetic,
overlap, and $\mathcal E_1,\mathcal E_2$
for the gluino and gauge equations with
both charges. Write $q_N$ for the relative
equation coefficient and $e_N^i,\kappa_N^i$
for the gauge and two divergence coefficients
of Parts (2). Use $\mathcal Q(\xi)$ with
the stacked equation sources $\xi$ in Hits
(1), in field order with the associated
source signs. Before polynomial collision
terms, take the insertion
$$
        Z_N b_i-\frac{e_N^i}{q_N}Z_N\mathcal E_1
                          -{\bf1}_{\{i=6\}}\mathcal Q(\xi).
                                                                    \tag{1}
$$
In particular the last subtraction uses
the actual links at the three ends, prior
to taking **any** other coefficient.
Every other one-, two- and three-slot term
remains, including all contacts with the
ordinary rows. The power of $Z_N$ on
$\mathcal Q$ is already present in Hits
(1). When measuring the sixth term with
the opposite sign, reverse this contact.

The target current on $\partial^c f$
at this cutoff is the following explicit
linear combination, written here for
plus output. With $J_N$ the actual current
of Matrix before the final constant
conversion, use its gamma trace
$(J_N^\flat)_\mu=\gamma_\mu\gamma^\nu
(J_N)_\nu/4$ in the Euclidean metric
and $J_N^\sharp=J_N-J_N^\flat$.
The two bare components are $\hat u$,
and $r_N=k_1/(\hat u_1-\hat u_2/2)$.
Use
$$
 \begin{aligned}
 &\left(\frac{e_N^i}{q_N}
       -r_N(\kappa^i_{N,1}-\kappa^i_{N,2}/2)\right)J_N^\sharp
    +\left(\frac{e_N^i}{q_N}-\ell_N^i\right)J_N^\flat ,
                 \qquad \ell_N^i=\frac{k_1\kappa^i_{N,2}}{\hat u_2}.
 \end{aligned}                                                     \tag{2}
$$
Indeed $Z_N\operatorname{div}_N(\kappa^i_N;f)$
has the **negative** profile derivative.
Use Matrix (1) with the second bare current
$T=(T+S/2)-S/2$ and add $(e_N^i/q_N)J_N$
on the positive derivative. This gives
(2) as a polynomial, with the original
smearing of $S,T$. By Coefficients (2),
Matrix (1), Weights (2) and Parts (3),
all the coefficients of (2) are bounded
and tend to $0,-\ell^i$ respectively.
For the opposite output take the reflected
calculation.

Here is the conclusion with the polynomial
contacts specified in §3. Let $T$ now stand
for the physical completed products as in
Prescription, including the same admissible
initial change on every sublist. Let $J$
be the limit current of Matrix and
$\mathfrak m_J$ in Prescription (1) the
elementary measure for the chosen measured
list, using its list index there. To avoid
confusing this index with the current write
that list as $J_{\rm meas}$. In coefficient
measure on the fixed graph and then for
the local tests of Volume, the limits are
$$
 \boxed{\begin{aligned}
  \text{completed (1)}
    &\ \longrightarrow\
      -\ell^i\,\mathfrak m_{J_{\rm meas}}\otimes
                  T\big(J^\flat(\partial f),I\big),\\
    \ell^i
     &=\frac{\xi_i}{\displaystyle
         \sum_{\substack{j=1,\ldots,6\\\mathrm{breaking\ parts}}}
                     \xi_j},\qquad
      \ell^{\rm collar}=0,\qquad
      \sum_{\substack{i=1,\ldots,6\\\mathrm{breaking\ parts}}}
                    \ell^i=1 .
 \end{aligned}}                                                     \tag{3}
$$
The $\xi_i$ in this **ratio** are the
numbers given by the absolutely convergent
differences of Weights (1), independent
of the elementary sources. Use the sign
of the permutation to the requested order
on each tensor product. The same physical
channel constant as in Ward §3 can be
restored on all terms. No limit of a
coefficient of $\mathcal Q$ separately
is used in (3).

## 2. A separated test at the actual cutoff

First keep the physical list $I$ a
positive distance from $f$ and put it
at fixed sufficiently large $t<N$ as in
Gauge. Keep every collision within $I$.
Then for each (1), the difference from
the original insertion of (2) on
$\partial^c f$ on the same list, both
with their elementary incidences, has
variation at most
$$
        C_{t,d,I}\left(e^{-c y^{1/5}\log y}
                                  + M^{-1/20}\right).              \tag{4}
$$
This estimate is prior to taking any
limit of the coefficients in (2).

For $i\le5$ use Cells (2) on the two
linear terms of (1) and on the current.
The central derivative profiles on the
latter lie in bounded smooth sets.
On the comparison side the measure is
$W_*(\widehat Z\,dH)$ times the respective
full output at $t$ without elementary
sources, where $H$ is probability Haar
on the microscopic links and $\widehat Z$
the polynomial of Cells (1). This factor
is bounded at each fixed degree. Use
Contacts (9) with **empty** polynomial
list and observation at $t$. There is
no incident polynomial term there.
The deletion of the whole output is
exactly the gluino equation by Contacts
(2)–(3). Thus the remaining difference
is bounded in variation by
$C_{t,d}M^{-1/20}$. Now apply the retained
operators of Products (12) on the entire
output as in Hybrid §4. At fixed $t,d$
they have bounded cost. This proves (4)
in the first five cases.

For $i=6$, use the identity of Gauge
(7) and its second line of (1). The
result for (1) differs at the first
rate in (4) from the linear insertion
$$
          Z_N(G_W+G_w)-\frac{e_N^6}{q_N}Z_N\mathcal E_1 .          \tag{5}
$$
Here $G_W,G_w$ include the original
Wilson and collar derivatives. Use Cells
on (5). On the comparison side the
difference of (5) from
$Z_N(b_6-e_N^6\mathcal E_1/q_N)$
is $Z_N\mathcal E_2$. Apply Contacts
(9) to the latter breaking combination
before inserting $I$. On the extra
equation **first** apply the retained
operators of $I$. Now Gauge (1) on the
empty measured list gives the first
rate in (4) on this extra term. This
proves (4) on all six parts. One has
not asserted smallness of the bare
gauge equation on an arbitrary full
output at $t$.

For the comparison to the physical
marginal, use Cells on (2) and apply
Hybrid (1) on the bounded current
vectors after extraction of $I$.
At any fixed observation $s<t$ and
then on its empty coefficient this
costs a further
$C_{s,d,I}M_{s,t-1}^{-1/20}$,
$M_{s,t-1}=a_s/a_{t-1}$. Constants
here depend on the separation. The
comparison is to the all-original
polynomial marginal times the measured
factor. Uniformity on test sets with
this separation follows by the product
boxes and smooth tensor expansion of
Hybrid §4.


## 3. Coincident physical positions

Use the following particular choice of
Batches and Events. Keep one distinguished
position. On omission of that position
use just the physical prescription of
Products, including its numerical terms
and translation correction, at the
retained start $t$. An initial admissible
change as in Events §4 always acts first
on the corresponding list. Use the same
assignment for the other positions of
the full list, including stresses and
other currents.

On a current in the distinguished position
use the following linear operation.

1. Apply the initial product change,
   including the numerical exponential.
   If the distinguished position enters
   a multiple block, put all remaining
   labels at $t$. Otherwise use one
   batch of pair events between this
   singleton and every other surviving
   label. Use the same level $q$ on
   all these pairs and the symmetric
   real bumps of Batches (1). The
   coefficients are those of Batches
   §§1–2 for this batch on the indicated
   list. There are no events or added
   batch coefficients on omission of
   the distinguished label. Keep all
   profile derivatives, numbers and
   ordered sublists in that rule.
2. If a multiple field or numerical
   block in this batch consumes the
   distinguished label, again use all
   remaining positions at $t$. In every
   other term keep the distinguished
   current at the original level $N$
   and the entire remaining polynomial
   group at $t$. Indeed now every surviving
   physical argument in the latter group
   is separated from the distinguished
   one by a fixed distance at fixed $q$.
   At a field identification evaluate
   the inherited pairs as in Batches.
   An argument consumed by a number
   has no remaining field there.
   The separation statement follows
   directly from the plateau in (1)
   of Batches, or the partial-event
   version of Events §4. Coincidences
   inside the remaining group use
   Products in full.
3. Use the shared measured integral
   throughout. Mark the distinguished
   position in the same order, keeping
   every chosen mixed measurement
   incidence. Use $\mathsf T_N$ of Ward
   for this prescription with the stated
   retained choices on the other labels.

Here and below the operations can be
read linearly on polarized sums of
currents, with the actual cutoff vectors.
For a fixed batch, step 2 on its surviving
currents has exactly the estimates in
§2 for a linear current, or Hybrid (5).
On terms with no such survivor use the
retained comparison of Fixed limit and
the retained-to-original estimate of
Hybrid (1) for one group. At fixed $q$
all inserted coefficients on the tested
orders are bounded by Batches (3) and
Events §4. One may take the selected
finite-resolution limits as there.
Thus after $N$ and then $t$ the resulting
measure is the elementary factor times
the physical **batch** product. By Events
(6), deleting this batch in the limit
costs at most $C_{s,d,I} M_{0,q}^{-1/8}$
on bounded sets of the necessary test
norms, also for the local period limit
with Events (2). This argument requires
only separation from the one continuing
microscopic position.

For (1) take the following explicit
operation on the initial joint test
$\Phi$ of the distinguished spinor and
$I$, with the measurements understood.
Use $F_q$ for the product of Batches
(1) on the **original** pairs of that
position with $I$, before any change
of products, with the same bump shapes
and level $q$. It is one on the empty
list. No block operation is part of
this multiplier. In a term denoted by
$\nu$ below use the original distinguished
row and just the restricted prescription
on $I$ without a distinguished position.
The formula for the completed value is
$$
 \boxed{\begin{aligned}
 &\omega_{d,N}\big(\mathsf T_N(\text{current (2)},I)
                                      (\partial^c\Phi)\big)\\
 &\qquad+\nu\big(\text{row (1)},I\,;\,F_q\Phi\big)
        -\nu\big(\text{current (2)},I\,;\,
                                   \partial^c(F_q\Phi)\big).
 \end{aligned}}                                                     \tag{6}
$$
Here $\omega_{d,N}$ uses the same
vacuum as $\nu$ and the first line
retains the measured coefficient.
All three terms are operations in the
same integral. In the second line
$F_q\Phi$ has positive distance as in
§2 before applying the unchanged
restricted prescription on $I$. In
particular any profile derivatives or
identifications among those labels
preserve the gap to the distinguished
position on the fields that remain.
A numerical block can be integrated
out with its prescribed profile. A
central difference at the distinguished
position reduces this gap by at most
$a$. At fixed $q$ and large $N$ the
second line is therefore bounded by
(4), with constants now depending on
$q$ as well.

To check locality, subtract from (6)
just $\nu(\text{row (1)},I\,;\,\Phi)$.
By linearity the difference is
$$
 \begin{aligned}
 &\omega_{d,N}\big(\mathsf T_N(\text{current (2)},I)
                                    (\partial^c\Phi)\big)
       -\nu(\text{current (2)},I\,;\,\partial^c\Phi)\\
 &\quad-\nu(\text{row (1)},I\,;\,(1-F_q)\Phi)
       +\nu(\text{current (2)},I\,;\,\partial^c((1-F_q)\Phi)).
 \end{aligned}                                                     \tag{7}
$$
In the first line a continuing singleton
with all its incident event factors
replaced by one is exactly its ordinary
action on the restricted list. Use
the expansion of Ward §2 before any
estimate, with this same extension
of the centered output convention in
the terms after expanding a close
factor. Every term left has an incident
block or close factor, or the prescribed
fine conversion. In particular the batch
adds zero on a sublist with no event.
In the second line each term already has
a close factor or its difference.
For example with the two shifted values
of a multiplier and test denoted by
subscripts $+,-$ at offsets $\pm a$
along $\mu$, the term often missed in
this operation is
$$
 \partial_\mu^c(F_q\Phi)-F_q\partial_\mu^c\Phi
       =\frac{((F_q)_+-F_q)\Phi_+
                    -((F_q)_--F_q)\Phi_-}{2a}.                     \tag{8}
$$
No limiting differentiation of an
event is being used. These changes
are supported on incident diagonals or
within $C_I a_q+a$ of an incident pair
on the original tests. Equal-site
conversions of microscopic and retained
slots have in addition the retained
buffer of Distance §2, shrinking when
$t$ increases. A displaced kernel has
the tail estimate of Force §2 and
Contacts §1, with radius $C a\lceil y^2\rceil$
after an error below every fixed power
of $a$ at fixed $q,t$. A measured contact
has the support of its actual column.
It need not have shrinking physical
width. This verifies the incident
character of the construction without
estimating the individual close terms
in (7) in absolute value.

For fixed $q$ use (4) on the second
line of (6) and the first part of
this section on its first line. In the
current coefficient use
$\|\partial_\mu^c\Phi-\partial_\mu\Phi\|_{C^k}
 \le a^2\|\Phi\|_{C^{k+3}}/6$ by the
centered segment average. Take the
cutoff limit at fixed $q,t,d$, then
$t\to\infty$ and $q\to\infty$. Use
the fixed-level comparisons in the
sense of their upper limits if the
intermediate retained data have not
yet been selected. Equivalently choose
the slow common diagonal of Prescription
§4 paying the errors just listed for
every sublist, using the same level
$t$ on the terms with no distinguished
position. The finite objects of this
construction are independent of the
measured tests. Changes on an incident
block depend on its own entries and
the common fitted data. This proves
(3) at fixed period and then by Volume
on the indicated local tests.


## 4. The variation and the sign of the trace

On the same restricted list take for
the variation the insertion
$$
          Z_N(q_N^{-1}\mathcal E_1-\mathcal E_2)
                                      -\mathcal Q(\xi).             \tag{9}
$$
Its comparison current in (6) is
$-q_N^{-1} J_N$. Indeed Parts (3)
gives the exact sums
$$
 \begin{aligned}
 \sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}}e_N^i
       &=q_N-1,&
 \sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}}\kappa_N^i
       &=\hat u/k_1-(1,0).
 \end{aligned}
$$
Thus the sum of (2) is
$r_N J_N^\sharp-q_N^{-1}J_N$.
By Rows (1), (9) subtracted from the
sum of (1) gives exactly $-Z_NO_1$,
where $O_1$ is the clover divergence.
At the same incidence convention
$-Z_NO_1(f)=r_N J_N^\sharp(\partial^c f)$
by summation by parts and Matrix (1).
The signs at all four seams give periodic
products. This proves (4) also for (9)
by subtraction. More strongly the two
terms of the second line of (6) cancel
**exactly** in this difference, using
$\partial^c(F_q\Phi)$ on both. Thus at
each common finite stage
$$
 \boxed{\begin{aligned}
 &\sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}}
              \text{completed (1)}-\text{completed (9)}
       =r_N\,\omega_{d,N}\big(
                 \mathsf T_N(J_N^\sharp,I)(\partial^c\Phi)\big),\\
 &\text{completed (9)}\ \longrightarrow\
       -\mathfrak m_{J_{\rm meas}}\otimes T(J(\partial f),I).
 \end{aligned}}                                                     \tag{10}
$$
In particular adding the current change
$(1-r_N)J_N^\sharp+J_N^\flat$ on the
first line restores $J_N$ in the same
completed product. The trace has coefficient
one in the change and minus one in the
limiting sum of (3).

We verify (9) also directly as the
variation in the original variables.
At finite cutoff take the restricted
coefficient $O$ before multiplication
by the distinguished mark as in Ward
§1. Include the combined equation
correction and integrate the shared
conditional laws in this coefficient.
In the bare variables $\lambda$ and
with charge matrix $C$, apply the
centering map $\mathsf c$ of Marked
(6) to the distinguished row by itself.
The physical cubic has the following
conversion. Put $A=C\dot D$ for one
of the link derivatives of the massless
half-overlap. In the original spin, site
and adjoint orthonormal frame, contraction
of the three pair corrections with
$A_{jk}$ gives
$$
 \begin{aligned}
 &\sum_{\substack{j,k\\\mathrm{fermion\ coordinates}}}
   A_{jk}\left((C^{-1})_{ij}\lambda_k
        -(C^{-1})_{ik}\lambda_j
        +(C^{-1})_{jk}\lambda_i\right)\\
 &\hspace{40mm}=2(\dot D\lambda)_i
                         -\operatorname{Tr}(\dot D)\lambda_i .
 \end{aligned}                                                     \tag{11}
$$
With $g^2/4$ in $\mathcal E_2$, these
terms cancel both one-slot corrections
of Gauge §2. Thus ordinary multiplication
by its converted row uses precisely
the differentiated action in Bare (15).
The gluino equation converts to the linear
$2\gamma(F)\cdot D\lambda/(h_N t_N)$
with the chosen output, $F$ the clover
and the units of Contacts. For test
$f=\xi_{\rm spin}^T C$ use the commuting
spinor of Ward, distinct from the odd
equation sources. The raw multiplication
by $Z_N(\mathcal E_1-\mathcal E_2)$
therefore gives $Z_Ng Q_{\xi_{\rm spin}}O/
(h_N t_N)$ after integration, by Bare
(13)–(19). This uses the transpose of
Ordered (2) on the **whole** $O$ for
Borel coefficients. In particular the
link derivative includes the response of
the measurement and of its joint law.
The factor $g$ is the original coupling.

For the specified centered products add
exactly the following conversions to
this calculation. Stack the auxiliary
odd column $\theta$ of the original
slots as in Hits (5) and the pulled-back
retained column $z$ of Cells (1).
After the self conversions above,
ordinary multiplication contains the
cross form $\theta^T C^{-1}z$ with
coefficient one. Multiply by
$\exp(-\theta^T C^{-1}z)$ before
extracting the distinguished polynomial
and the affected retained slots. The
difference consists of one to three
actual pair deletions with the signs
of this exponential. This is exactly
the change from the raw product to
$\nu$ in (9). All the mixed forms with
the elementary variables remain. Do
this after specifying each term of the
retained operations but before their
summation. This is also a conversion
rule for the variation, by applying
the raw identity and adding the same
incident difference on its right.
It never differentiates a distribution
against a second distribution.

Finally the term subtracted with coefficient
$1-q_N^{-1}$ is a gluino deletion.
On the raw polynomial it has the kernel
$-C^{-1}$ of Bare (7) in field order,
multiplied by $2\gamma(F)/(h_Nt_N)$
and the test and actual $Z_N$. On the
mutually centered slots add back the
$D C^{-1}$ contraction just described,
giving $-(1-D)C^{-1}$ as in Contacts
(1) in field order. On raw elementary
slots keep the raw rule. This operation
and the identical triple subtraction in
(1), (9) do not change the coefficient of
the link velocity in Bare (11). In particular
(10) does not claim that the two **raw**
terms of Ward (1) have separate limits
after dropping all contacts.


## 5. The rough region and the force

Use the common failed test $\chi_N$ of
Surface §1 at every root, including those
of the cubic shift. The following estimate
precedes any use of the close subtractions
on the physical positions. On the
separated physical tests of §2,
$$
 \begin{aligned}
 &\|\nu(\chi_N\mathcal Q)\|_{\rm TV}
       +\|\nu(Z_N\chi_N\mathcal E_1)\|_{\rm TV}
       +\|\nu(Z_N\chi_N\mathcal E_2)\|_{\rm TV}\\
 &\qquad+
   \sum_{\substack{i=1,\ldots,6\\\mathrm{parts}}}
          \|\nu(Z_N\chi_N b_i)\|_{\rm TV}
               \le C_{t,d,I}\exp(-S_N^{3/2}/2).                   \tag{12}
 \end{aligned}
$$
In particular this estimate on the
failed triple requires no cancellation
with the successful part.

For the first term use Hits (3) both
with the exact shift and with the short
singlet polynomial $\mathcal L_N$ there.
In the latter use the absolute value of
the unmarked mean. For an assigned root
the mean of $\chi_N$ is bounded by
$C_{t,d}(1+b_N)^4 e^{-S_N^{3/2}}$
by the union bound and Retained (1)
on a single flag with empty input and
empty output. Here $b_N=\lceil(\log y)^2\rceil$.
The measure for the mean is nonnegative.
Take absolute suprema of the kernel
blocks **after** their grouping as in
Hits §2. The transports and the two
invariant tensors have bounded entries.
The estimate of Force §2 before
absorption into $e^{C_\delta y^\delta}$
gives
$$
       Z_N/(h_N t_N)
                    \le C M^{1/2}\exp(C S_N^{1/2}).
$$
Each shifted site has its factor $a^{3/2}$
and the sum of the three site costs at
fixed root apart from these factors is
bounded by the absolute sum of the
differentiated chains, times the
preceding estimate and a polynomial
in $1+y$. Thus the entire contribution
on the fixed graph costs at most
$$
 C_{t,d,I}\,a^{9/2}M^{1/2}(d/a)^4
        (1+y)^C\exp(CS_N^{1/2}-S_N^{3/2}).
$$
The mesh powers cancel. The other terms
in Hits have the rate in its (3), which
also suffices. This proves the first
estimate. Gauge (1) now proves the third.

For the first five breaking terms and
the gluino equation use Cells (2) with
the failed restriction, and Rough (3)
on the empty polynomial marginal as
in Contacts after (10). The failed
gluino equation also follows by the
failed charge-minus estimate in Rough
§2 on the whole gauge-invariant linear
row and Support §3 there for charge
plus. For the failed $G_W+G_w$ in
Cells use the identity with
$\chi_N(b_6+\mathcal E_2)$ on the
**unmeasured** marginal and Rough
§§2–3. Equation (7) of Gauge therefore
gives the sixth estimate as well.
Every remainder from Cells is absorbed
since $S_N^{3/2}/(y^{1/5}\log y)\to0$.

For coincidences use (6) with (2) zero
on the failed part, inserting the failed
version of (1) on $F_q\Phi$. Use the
difference from (6) on the successful
part. The change in (7) is still incident.
Use the same split for (9) and the clover
term in their exact difference. Formula
(12) on $F_q\Phi$ shows that the failed
parts vanish, so every limit in (3),
(10) is unchanged on the successful
part. This assertion on (9) splits the
**equation insertion** by its root. In
an integration by parts of that split
the surface term of Gauge §2 is required.

Finally for either $G=G_W$ or $G_W+G_w$
use the microscopic representative of
Measured (3) with the physical vector
$V$ of Curvature (2). With $c$ the
five-coordinate bare lift of $V$,
$\mathsf w(G)$ the actual effective
vector, subscripts $3$ their third
field coordinate, and $\mathcal D_N$
the stencil columns of that note,
the insertion is
$$
 \frac{c_3}{\mathsf w(G)_3}G
   +\mathcal D_N\!\left[c-
           \frac{c_3}{\mathsf w(G)_3}\mathsf w(G)\right].
                                                                    \tag{13}
$$
All four remaining entries are kept.
This is the comparison to
$(\nabla_\mu F^{\mu\nu})\cdot\gamma_\nu X$
with the geometric connection
$\nabla_\mu=\partial_\mu-iA_\mu$,
$[\nabla_\mu,\nabla_\nu]=-iF_{\mu\nu}$,
adjoint action on $X$, and the invariant
metric of Curvature (1). For separated
tests use Measured (5) at fixed $t,d$,
then increase $t$, with the actual
shrinking loops of side one or two in
lattice units and area divisor four
for the latter. For collisions use (6)
on the distinguished undifferentiated
field $V$, replacing the two derivatives
of profiles there by the identity and
the second line by the difference of
(13) and its physical singleton on
$F_q\Phi$. The separated estimate of
Measured (4) on the full output allows
this same subtraction. Events (6) and
the other steps of §3 apply at dimension
$9/2$. Thus both forces with their stated
mixing give that same completed physical
polynomial times the elementary factor.
There is no assertion that a single
unmixed derivative equals (13) or that
the measured-cell proof covers every
family of Fixed limit §1.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
