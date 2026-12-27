# The original variation and the six original insertions on measured cells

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

* [Incidence (1)–(6)](overlap_absolute_incidence_dec27.md)
  **e70debad426b8097ac39889fa02a54cab85f3ee5**.
* [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Application (1)–(13)](overlap_equation_application_dec27.md)
  **dec450381688d2fd4f7a8bd12cf6a28cea29098d**.
* [Gauge (1)–(7)](overlap_equation_gauge_dec27.md)
  **232e958729f7372077482b5c6c944956b7b68348**.
* [Cells (1)–(4)](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Hits (1)–(7)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Parts (1)–(5)](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Coefficients (2)](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Weights (1)–(3)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Rows (1)–(4)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Matrix (1)–(4)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Physical Ward (1)–(3)](overlap_original_current_ward_dec27.md)
  **5ebe06f7204ec638758fd011d6a364b08e2ecc68**.
* [Bare (7)–(19)](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Ordered (1)–(10)](overlap_gap_ward_ordered_dec27.md)
  **b2bf9f90cbcfe5e63dd023f240339b1b9c12dd95**.
* [Distance §§1–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Deletions (1)–(4)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Hybrid (1)–(5)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Batches §§1–2](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Events §§1–5](overlap_original_current_events_dec27.md)
  **066f39f36f9cdcb43d754ad9b3caa4b87225b948**.
* [Prescription §§1–4](overlap_original_current_prescription_dec27.md)
  **ead8c229f462735691838a261f357c34e3747886**.
* [Fixed limit §1](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume §§1–4](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.


## 1. Original coefficients

Use the massless trajectory, increasing
schedule and selections of Modulus.
Take the measured list and physical
polynomial list $I$ of Application §1.
Thus we allow all color coefficients
and bounded Borel tests on its measured
graph, ordinary rows with or without
shared noise and corrected equation
rows at any fixed finite set of positive
nested widths. All coincidences within
the measured and physical lists and
between them are allowed. Use the
original conditional draws and no
additional auxiliary observation.
Take the distinguished row at the
microscopic start $N$ and the other
polynomial positions at the retained
start $t$ as in Application. Use both
charges in the row. We give the plus
output calculation and its reflection.

Let $a_N$ be the spacing at depth $N$,
$\beta_N$ the top inverse coupling
before the collar shift,
$M=a_0/a_N$, $y=x_N$ the reference
inverse coupling, and $Z_N=k_1/(a_N\Lambda_N)$
the current multiplier of Modulus.
Take the six original breaking terms
$b_i$ of Rows in the order product,
Bianchi, force, collar, kinetic, overlap.
Write $\mathcal E_1,\mathcal E_2$
for the full gluino and gauge equations.
On the lifted spin test $f$ use exactly
the insertions
$$
     Z_N b_i(f), \qquad
     Z_N(\mathcal E_1-\mathcal E_2)(f).
                                                                    \tag{1}
$$
In particular **no** elementary deletion,
triple or change of relative link
coefficient is subtracted in (1).
We keep the centering of physical
entries, specified below, and the
specified combined correction on the
equation measurements.

For the comparison currents use the
positive physical central derivative
$\partial^c f$ of Parts (1). Let
$J_N$ be the actual Matrix (1) current,
$J_N^\flat$ its gamma trace projection
with
$(J_N^\flat)_\mu=\gamma_\mu\gamma^\nu
(J_N)_\nu/4$, and $J_N^\sharp=J_N-J_N^\flat$.
With $\hat u$ the bare pair in Matrix
and $\kappa^i_N$ the divergence
coefficients of Parts put
$$
     r_N=\frac{k_1}{\hat u_1-\hat u_2/2},
      \qquad \ell_N^i=\frac{k_1\kappa^i_{N,2}}{\hat u_2}.
$$
The respective comparison currents
on $\partial^c f$ are
$$
 \begin{aligned}
      &-r_N(\kappa^i_{N,1}-\kappa^i_{N,2}/2)\,J_N^\sharp
                          -\ell_N^i J_N^\flat ,\\
      &-J_N .
 \end{aligned}                                                      \tag{2}
$$
The first is $Z_N\operatorname{div}_N
(\kappa^i_N;f)$ upon smearing, by
Parts (1) and Matrix (1).

Let $\nu$ be the coefficient measure
of Application on the original
measured graph, with the indicated
distinguished entry and $I$ understood.
At a fixed sufficiently large selected
period $d$ and fixed sufficiently large
$t$, first require the closed physical
supports of $I$ to be at positive
distance from that of $f$ as in
Gauge §1. For each pairing of (1)
and (2) we have
$$
 \begin{split}
 &\left\|\nu\big(\text{row (1)}\big)
      -\nu\big(\text{current (2) on }\partial^c f\big)
                                    \right\|_{\rm TV}\\
 &\qquad\le C_{t,d,I}\left(
    e^{-c y^{1/5}\log y}+ M^{-1/20}
       +\frac{\mathbf1_{\{\text{overlap or variation}\}}}
                       {\sqrt{\beta_N}}\right) .
 \end{split}                                                       \tag{3}
$$
Use total variation in the stated
coefficient, with any fixed bounded
set of smooth tests and the positive
margin. No separation from elementary
measurements is needed. The last
term occurs only on the sixth part
and the variation.

## 2. Cancellation of the gluino contact

Here is the calculation prior to
taking norms. For this paragraph
write $P_i$ for the first current
in (2) evaluated on $\partial^c f$
and $J_N$ also for its evaluation
there when used as a row. Use $e_N^i$
for the gauge coefficient of Parts,
$q_N$ for the relative coefficient
of Modulus, and $\mathcal Q$ for
the **exact** cubic on the original
links of Incidence (1) with $\sigma=1$.
Include its test $f$. Subtract the
comparison insertions of Application
(2), §4 from Application (1), (9).
The differences of insertions, in
order, are
$$
 \begin{aligned}
 &Z_N b_i-P_i-\mathbf1_{\{i=6\}}\mathcal Q
                -\frac{e_N^i}{q_N}(Z_N\mathcal E_1+J_N),\\
 &q_N^{-1}(Z_N\mathcal E_1+J_N)
                   -(Z_N\mathcal E_2+\mathcal Q).
 \end{aligned}                                                      \tag{4}
$$
Their measures have the bound of
Application (4). This includes the
second line by Application §4. By
Gauge (1) with the mask one, the last
parenthesis in (4) alone has the
first rate in (3). In particular
$$
      \|\nu(Z_N\mathcal E_1+J_N)\|_{\rm TV}
       \le C_{t,d,I}\big(e^{-c y^{1/5}\log y}
                                    +M^{-1/20}\big).               \tag{5}
$$
No estimate on the separate unprojected
one-gluino contact was needed.
The coefficients $q_N$ and $e_N^i/q_N$
are bounded by Coefficients (2).
Restore the last term of the first
line of (4) using (5). Restore the
triple on the sixth term by Incidence
(4). For the variation subtract
$\nu(Z_N\mathcal E_2)$ in (5) using
Incidence (6). This proves (3).
These are equalities and estimates of
ordered coefficients, so a change of
placement uses the common permutation
sign on both sides.

One also has a separate estimate on
the gluino equation at this separation,
$$
       \|\nu(Z_N\mathcal E_1)\|_{\rm TV}
            \le C_{t,d,I}e^{-c y^{1/5}\log y}.                    \tag{6}
$$
Indeed apply Cells (2) to the linear
row before extracting $I$. Its
comparison consists of the bounded
elementary factor and the insertion
on the full output with no elementary
measurements. On that factor **first**
extract $I$. By Gauge §2, far case,
the unused kernels integrate to one
and every prescribed retained slot
has its microscopic end outside a
positive margin around $f$. The
operators at $t$ are bounded for
fixed $t,d,I$. Now by Deletions (1)
and Distance the identity kernel
does not reach these slots and the
remaining kernel costs
$C_{t,d,I}a_N^{-C'}e^{-c'\delta_0/a_N}$
for a margin $\delta_0>0$. This
proves (6). Thus (5) also controls
the bare conserved divergence on the
same measured list. Incidence (6) and
(6) here concern separated physical
polynomials only. In particular the
second line of (1) is small there even
before a current comparison.

## 3. Coincident physical positions

Let $\Phi$ be a joint smooth test of
the distinguished position and $I$.
Use the multiplier $F_q$ of Application
§3 on the original pairs with $I$,
at fixed batch level $q$, with
$F_q=1$ when $I$ is empty. This $q$
is a level, independent of the
coefficient $q_N$. Let $\mathsf T_N$
be the current operation in that
section, with its same initial product
change, ordered pair events, numerical
terms and retained placements. On the
restricted list use exactly its
prescription on omission of the
distinguished position. Use (1), (2)
in place of the corresponding entries
in Application (6). Explicitly for
row $R$ and current $P$ take
$$
 \begin{aligned}
    &\omega_{d,N}\big(\mathsf T_N(P,I)(\partial^c\Phi)\big)\\
    &\quad+\nu(R,I\,;\,F_q\Phi)
                  -\nu(P,I\,;\,\partial^c(F_q\Phi)).
 \end{aligned}                                                      \tag{7}
$$
The first line retains the same
measured variables and division by
the unmarked vacuum. This prescription
is linear on the paired entries.
All elementary incidences are those of
the actual row or current, in particular
throughout the second line.

To check locality, subtract the raw
$\nu(R,I\,;\,\Phi)$ from (7). The
difference consists of the first line
less $\nu(P,I\,;\,\partial^c\Phi)$
and the two terms
$$
       -\nu(R,I\,;\,(1-F_q)\Phi)
              +\nu(P,I\,;\,\partial^c((1-F_q)\Phi)).
$$
The first difference is incident by
Application (7) and Events. The last
two are supported within $C_Ia_q+a_N$
of a distinguished pair on the initial
tests, including the exact difference
of the multiplier in Application (8).
A kernel displacement and retained
slots use the same tails and buffers
as Application §3. There is no added
term on a measured position alone.
The prescribed contact at a measured
position in the original row is retained
even when the support is a whole cell.

The second line of (7) has the bound
of (3) with constants depending also
on $q$. Indeed the cutoff has positive
distance before the restricted
operations. A central difference
reduces that distance by at most
$a_N$. Derivatives and identifications
on sublists of $I$ preserve the
distance to the surviving fields.
Use the finite product boxes and the
smooth tensor expansion of Hybrid §4.
The current coefficients in (2) are
bounded by Matrix, Weights and
Coefficients. Thus Application §3 on
the first line, with the estimates
of Hybrid, Batches and Events, gives
the limits of (7). Use $N$ first at
fixed $q,t,d$, then $t$, then $q$,
with the common slow diagonal of
Prescription §4 if needed, and finally
the selected period limit of Volume.
In choosing that diagonal include
$C_{q,t,d,I}/\sqrt{\beta_N}$ in the
finite demands at every stage. This
is possible by (3) and $\beta_N\to
\infty$ at fixed period. At fixed $q,t,d$ use the upper limits
of Application §3 wherever intermediate
retained data have not yet been selected.
No uniform rate in $t,q,d$ is being
assumed.


Let $\mathfrak m_{J_{\rm meas}}$ denote
the elementary measure on this list
in Application (3), $T$ the physical
completed products of Prescription
and $J$ the limit of Matrix.
The bounds (3)–(6) hold on the moving
graph $W$. In (8) take the marginal
on the fixed graph $W_0$ in total
variation at fixed period, then use
the local tests of Volume. Bounded
tests that vary arbitrarily with $N$
need not have limiting values. With
$\ell^i$ of Weights (2), the limits
in the order of (1) are
$$
 \boxed{\begin{aligned}
       &-\ell^i\,\mathfrak m_{J_{\rm meas}}
                \otimes T(J^\flat(\partial f),I),\\
       &-\mathfrak m_{J_{\rm meas}}
                \otimes T(J(\partial f),I).
 \end{aligned}}                                                     \tag{8}
$$
Here the derivative is in the
distinguished argument, also on
a joint test, and the tensor
product has the prescribed order.
Indeed $r_N\to1$, $\kappa^i_N\to0$,
$\ell_N^i\to\ell^i$, and
$$
  \ell^i=\frac{\xi_i}
    {\displaystyle\sum_{\substack{j=1,\ldots,6\\
                          \mathrm{breaking\ parts}}}\xi_j},
 \qquad \ell^{\rm collar}=0,\qquad
   \sum_{\substack{i=1,\ldots,6\\\mathrm{breaking\ parts}}}
                      \ell^i=1
$$
for the numerical coefficients of
Weights (1). On the reflected output
use its reflected constants.

## 4. Finite identity and original velocity

For the sum over (1) minus its
variation, Rows (1) gives exactly
$-Z_NO_1(f)$, where $O_1$ is the
clover divergence. By Parts (3) and
the definition of $r_N$, the sum of
the first currents in (2) has the
two coefficients
$$
 \begin{aligned}
    -r_N(\hat u_1/k_1-1-\hat u_2/(2k_1)) &= r_N-1,\\
    -\sum_{\substack{i=1,\ldots,6\\\mathrm{breaking\ parts}}}
                      \ell_N^i&=-1 .
 \end{aligned}
$$
Subtracting the second current in
(2) therefore gives $r_N J_N^\sharp$.
Bare central summation by parts
makes $-Z_NO_1$ on $F_q\Phi$ exactly
this current on $\partial^c(F_q\Phi)$
by Matrix (1). This identity holds
inside the coefficient measure at
every finite stage, with both seam
signs included, since the row has
one letter and the extraction is
linear. The second line of (7)
cancels. Consequently
$$
 \boxed{\displaystyle
    \sum_{\substack{i=1,\ldots,6\\\mathrm{breaking\ parts}}}
          \text{completed }Z_N b_i
      -\text{completed }Z_N(\mathcal E_1-\mathcal E_2)
       =r_N\,\omega_{d,N}
             \big(\mathsf T_N(J_N^\sharp,I)(\partial^c\Phi)\big).} \tag{9}
$$
The limiting right side is the
$\sharp$ component as required by
$-J^\flat-(-J)=J^\sharp$. The finite
change $(1-r_N)J_N^\sharp+J_N^\flat$
then restores $J_N$.

To identify the variation fix the
restricted coefficient $O$ in the
original variables of Physical Ward
§1. Use $f=\xi_{\rm spin}^TC$ for its
commuting spinor and $g$ for the bare
coupling in Bare (11). On the original
product before mutual centering the two
equations in the second row of (1)
give
$$
     \frac{Z_Ng}{h_Nt_N}\,
                  \omega_{d,N}(Q_{\xi_{\rm spin}}O),             \tag{10}
$$
where $h_N,t_N$ are the slot and
connection units. Indeed the cubic
self conversion in Application (11)
cancels the two one-letter corrections
of the action derivative. The gluino
row is $2\gamma(F)\cdot D\lambda/(h_Nt_N)$
on the indicated component with
original variable $\lambda$ and
clover $F$. Bare (13)–(19) gives
(10), including the response of
the measurements and of the shared
conditional law. On Borel data use
the transpose of Ordered (2) on
the entire coefficient.

For the mutually centered physical
slots in $\nu$, include exactly the
pair conversion of Application §4,
the factor $\exp(-\theta^TC^{-1}z)$
between the distinguished slot
sources $\theta$ and the pulled-back
retained column $z$, before extracting
the corresponding polynomial. This
acts on both sides of the integrated
identity by adding the same finite
incident difference to (10). No
elementary cross form is removed
by this operation. In (7) the other
change is just the incident physical
operation of §3. In particular (7)
has **neither** a $1-q_N^{-1}$ gluino
deletion **nor** a subtraction of
the three matching equation slots.
The variation uses the two original
relative coefficients in (10).
On the separated part of (7) any
physical pair conversion involving
a distant retained slot costs at
most a fixed power of $1/a_N$ times
$e^{-c\delta_0/a_N}$ by the argument
of Distance with the buffer in
Gauge §2. Each elementary row has
at most polynomial cost there. Thus
one may also use the ordinary product
on this part in the limit.

Finally use the common failed root of
Application (12). That bound is on
the original separate terms and so
applies directly to (1) on $F_q\Phi$.
Use zero comparison current there
on the failed part, and the difference
from (7) on the successful part, as
in Application §5. The failed parts
vanish separately. Splitting the
**variation** this way is a split
of the equation insertion. If it is
transferred through a link derivative,
the surface term of Gauge §2 must be
kept. The curvature representation
of Application (13) is unchanged.
The proof does not assert separate
limits for the bare terms of (10)
on intersecting physical positions
with the operation (7) removed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
