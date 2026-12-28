# The equation contact of a standalone curvature in the ordered supercurrent identity

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E16.2, with E13.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **90fea1775eabfbdaac46c0332da21eeb9945d029**.

Use the fitted massless SU(2) adjoint Majorana half-overlap,
periodic links, spin antiperiodic in all four directions,
zero angle, trivial imposed center, prescribed collar and
Majorana orientation. Keep the full component sum with
its saturations, one vacuum denominator and the original
physical calibration. Assume the hypotheses of the cited
adjoint estimates, including their inputs from the
[November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
§§7–16, 116.5 and 118–120, in particular the substitutions of
Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Edge §2, elementary probes](overlap_edge_target_dec23.md)
  **73cfa5305660856a9575bb1f6826729fc9cf01fb**.
* [Fluctuation (1)–(6)](overlap_six_run_fluctuation_dec27.md)
  **f671c1ed56068fb658a51b015a4610d5b145c6d8**.
* [Projection §§1–7](overlap_six_run_paths_dec27.md)
  **a96bb2aa1635399c51af47bf3e7e662500e8ce91**.
* [Paired (1)](overlap_microscopic_marks_paired_dec26.md)
  **ab01574607e252b655977924dda45d43c00c6ace**.
* [Graph (1)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Block (1)–(4)](overlap_microscopic_marks_block_dec26.md)
  **c59bd402aae03b0d063e9504350be1bb5e587fdd**.
* [Contacts (1)–(4)](overlap_joint_schedule_contacts_dec26.md)
  **24bc7c181e95df09246f538a18e4f703027665f6**.
* [Table §§1–4](overlap_joint_schedule_table_dec26.md)
  **e740066ac9bbe1c41b68ec70286c9397fefc5486**.
* [Fixed limit §§1–4](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Mixed starts (1)–(5)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Matrix (1)–(3)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Prescription (1)–(6)](overlap_original_current_prescription_dec27.md)
  **ead8c229f462735691838a261f357c34e3747886**.
* [Original Ward (1)–(3)](overlap_original_current_ward_dec27.md)
  **5ebe06f7204ec638758fd011d6a364b08e2ecc68**.
* [Ordered (1)–(10)](overlap_gap_ward_ordered_dec27.md)
  **b2bf9f90cbcfe5e63dd023f240339b1b9c12dd95**.
* [Measured (1)–(6)](overlap_gap_ward_measured_dec27.md)
  **c764b5046916274e977075e67ae988b315510e36**.
* [Motion §4](overlap_joint_covariance_motion_dec27.md)
  **2abc5d845f10834a53ddbcb38f20336ddba59775**.
* [Evaluation §§1–4](overlap_joint_covariance_evaluation_dec27.md)
  **b05723c06ecd352845b0eed53e1d945ec387f16e**.

## 1. The enlarged coefficient

At fixed period $d$ and retained level $s$ keep the whole
output of Block and the joint observation $(W,A)$ of Graph.
Take all the ordinary and equation rows of the fixed positive
grids of Projection §1, including four runs, six runs and
fixed rays, with the original shared births on noisy trees
only. Include independent commuting curvature labels with
the exact six-run sites, frame, leaves and powers of Edge §2.
At one common width $1/32$ this includes the original three
kinds of probes there, for every finite multiplicity.
Only their definitions are taken from the positive-mass
calculation. Use $D$ of the actual massless integration.
The quantitative claim below concerns these fixed path
classes. It also allows fixed-stencil gauge singlet averages
of Fluctuation (1), as specified in §4.

At first take a list of separated microscopic current rows as
in Paired §1, with clover entries of the form
$$
        u_{\ell,\tau c}(v)
          =a^{1/2}\sum_q d_{\ell,\tau q}(v)\,F_q^c(v)/g .           \tag{1}
$$
Here $a=a_N$ and the index $q$ runs over the six planes.
The entire spin tensor, signs and test are in $d_{\ell,\tau q}$.
Use $\sup|d_{\ell,\tau q}|\le C_\epsilon a^{-\epsilon}$ for
every $\epsilon>0$. For the physical applications (1) is the
actual coefficient of the input clover in the chosen current,
including Matrix (1). For example the factor $aZ_N/(ht_N)$
on a bare $S$ gives $g\sqrt a Z_N/(ht_N)$ in (1) times
its spin and test coefficients. Paired §1 supplies the
envelope, including for the other projection. There is no
change of the current normalization. A different type of
microscopic operator cannot be inserted using (1) just
from its dimension.

Use distinct odd left variables $\xi_b,\psi_\ell,\eta_j$
for equations, currents and ordinary fields, with auxiliary
variables $\zeta$ as in Block. Use distinct even square-zero
variables $z_i$ for the new curvature labels. Write the
equation row **before** the overlap as
$$
    \mathsf F_{b,\sigma c}(v)
        =a^{3/2}\sum_\alpha f_{b,\sigma\alpha}(v)(R_v^b)_{\alpha c}.
$$
The spin signs of the equation are in $f$. Use color alone
in every $R$. In this notation the curvature $Y_i$ and the
incidence from an equation and a current have the same form
$$
 \begin{aligned}
 \mathcal Y(i,h)
     &=a^2\sum_{v,\alpha,c,p}
          h_{\alpha p}(v)(R_v^i)_{\alpha c}F_p^c(v)/g,\\
      Y_i&=\mathcal Y(i,h_i),\\
      L_{b\ell}&=\mathcal Y(b,l_{b\ell}),\qquad
      l_{b\ell,\alpha q}(v)=
            \sum_{\sigma,\tau} f_{b,\sigma\alpha}(v)
               (C^{-1})_{\sigma\tau} d_{\ell,\tau q}(v).
 \end{aligned}                                                      \tag{2}
$$
Each profile vanishes outside the corresponding support.
$L_{b\ell}$ uses the path of $b$, which need not be six-run.
Keep all complex contractions bilinear. Conjugation is a
separate operation on the experiment.

For two six-run rows define the symmetric bilinear form
$$
 \mathsf K_N(i,h;j,k)
  =a^4\sum_{v,\alpha,\beta,p,q}
       h_{\alpha p}(v)\Pi_{ij}(W)_{\alpha\beta}
               K_{pq,N} k_{\beta q}(v),                            \tag{3}
$$
with the connector of Projection (1) and the exact
$K_{pq,N}=\mathbb E_0(F_p\cdot F_q)/(3g^2)$ of Fluctuation §5.
Set it to zero when the first row is six-run and the second
is a different path type. Define
$$
 \begin{aligned}
   G_N&=\tfrac12\sum_{i,j} z_i z_j
                    \mathsf K_N(i,h_i;j,h_j),\\
   \Lambda_N&=\sum_{i,b,\ell} z_i\xi_b\psi_\ell
                    \mathsf K_N(i,h_i;b,l_{b\ell}).
 \end{aligned}                                                      \tag{4}
$$
Use $\Lambda_N$ here for a contact polynomial only, distinct
from the scale in Matrix. Keep the connector in the same
graph, adjoining its original grid edges if necessary and
projecting afterwards. In particular it is not a new independent
Haar matrix. This formula uses a local clover mean with no
conditioning on a spectator.

Write $\nu^{\rm dir}_N$ for the joint coefficient measure
with the original equation square subtraction and all actual
incidences of Block, multiplied inside the integral by
$\exp(\sum_i z_iY_i)$. Let $\nu^{\rm cur}_{s,N}$ be the
coefficient measure on $A$ of just the microscopic currents
and centered output with their full list of marks. Write
$H$ for product probability Haar on the fundamental links
and $Z_N^{\rm tab}$ for the exponential of the discrete
mixed and birth forms of Table, evaluated on $W$.
For each fixed coefficient we prove
$$
 \boxed{\displaystyle
 \left\|e^{-\Lambda_N}\nu^{\rm dir}_N
       - (e^{G_N} Z_N^{\rm tab}\,W_*H)\otimes
                \nu^{\rm cur}_{s,N}\right\|_{\rm TV}
                     \le C a^{1/32}.}                              \tag{5}
$$
The norm uses the complete exterior output before testing
by bounded joint arrays. The factors multiply as marked
polynomials, with the shuffle of their actual odd variables.
Include the two auxiliary species and the indicated deletions
of Block. No incidence (2) of a physical current is deleted.
The constants can depend on every fixed datum in Projection
and Paired. The estimate compares coefficients at the same
cutoff. In particular the mixed term in (4) has a prescribed
sign and is removed only in the *completed* product.

## 2. Signs, incident labels and the actual finite polynomial

Put $\theta=\sum_\ell\psi_\ell u_\ell$ in the sense of
Block (2), $r=\sqrt a\,V^T\eta$ for the actual ordinary
fine rows, $b=B_s^T\zeta$ for the auxiliary column and
$\mathsf N$ for the shared birth matrix. In the raw output
version the ordered polynomial after integrating the
original Grassmann letters at fixed links and draws is
$$
 \begin{aligned}
 &\exp\left(\sum_i z_i Y_i
       +\xi^T\mathsf F C^{-1}r+\tfrac12\eta^T\mathsf N\eta\right)\\
 &\quad{}\cdot\exp\left(
      \sum_{j,\ell}\xi_j\psi_\ell L_{j\ell}
       +\xi^T\mathsf F C^{-1} b
       +\theta^T C^{-1}(r+b)+r^T C^{-1}b
       +\tfrac12 r^T C^{-1}r+\tfrac12 b^T C^{-1}b\right)\\
 &\quad{}\cdot\Phi(\Psi;\theta+r+b).
 \end{aligned}                                                      \tag{6}
$$
Indeed the combined correction is
$\exp(-\xi^T\mathsf F D C^{-1}\mathsf F^T\xi/2)$.
The commuting $Y_i$ contain no Grassmann variable and are
unchanged by the equation shift. The form
$\xi^T\mathsf F C^{-1}\theta$ gives (2) with
$a^{3/2}a^{1/2}=a^2$. The two cross terms of a skew
half form agree after the odd interchange, so there is
no further factor two. Distinct current supports are
disjoint and $\psi_\ell^2=0$. Thus the current self form
vanishes on the split list. The centered auxiliary
versions make exactly the changes in Block §2.
The occupied polynomial $\Phi$ retains its compulsory
top lines. No term from $Y$, an equation shift or a
birth supplies a missing centered argument of those lines.

For example the mixed coefficient with ordered left
variables $z_i,\xi_j,\psi_\ell$ in (6) contains
$+Y_i L_{j\ell}$. With the same field order its sign
is minus, since there are two odd labels. Interchanging
the equation and current reverses the sign. In general
use $(-1)^{p(p-1)/2}$ once on the whole list of $p$
odd labels. Consider a single nonzero spin entry of (1),
the same plane and frame for $Y$ and the equation and
a nonzero charge pairing. Then the entry of (4) is the
site pairing times $K_{pp,N}$, whose limit is strictly
positive by Fluctuation (6). Suitable profiles with
nonzero diagonal product therefore have a nonzero
contact at fixed cutoff for all sufficiently fine meshes.
Its size for a given physical current includes its
entire coefficient in (1). No lower bound on that
coefficient is needed in (5).

The finite completion on the polarized variables of
(6) is multiplication by $\exp(-\Lambda_N)$, with
$\Lambda_N$ the direct minus retained contact in source
order. In particular if $P[T]$ denotes any ordered
coefficient of (6) on a sublist, the completed
coefficient is exactly
$$
 \sum_{\pi}(-1)^{|\pi|}\operatorname{sgn}(\pi,T)
       \left(\prod_{B\in\pi}\Lambda_N[B]\right)
                      P[T\setminus\cup_{B\in\pi}B].                \tag{7}
$$
The sum runs over unordered collections of disjoint triples
$(z_i,\xi_j,\psi_\ell)$ in $T$, including the empty collection.
Use the shuffle from those triples in their displayed order
and the ordered complement to $T$. Each marked triple has
even parity, so all its block orders contribute the same
sign, canceling the factorial. Inversion uses the positive
exponential. This identity is exact before the gauge
integration, with the same connector on each complement.
There is a separate numerical coefficient on each allowed
triple. There is no product of two copies of one consumed
current mark. For a fixed primitive current list one can
set any unused variable to zero throughout (7).

## 3. Proof of the comparison

Expand (6) at the required degree. In a contact with a current
its site coefficient is $O_\epsilon(a^{1/2-\epsilon})$.
For the fixed observing level each entry of the auxiliary
column at a fine site is $O_\epsilon(a^{5/2-\epsilon})$
by Block §3. Thus the list of single-path weights in (6)
is
$$
\begin{array}{c|rrrrrr}
 \text{term}&r\text{ in }\Phi&\theta r&rb&\xi b&\xi\theta&Y\\ \hline
 \alpha&5/2&3&5&4&2&2 .
\end{array}
$$
Here the shorthand in the headings retains all matrices
in (6). The mixed elementary form $\xi^T\mathsf F C^{-1}r$
has two paths at a single passive root with weight $a^4$.
The ordinary self form has $a^5$ at such a root. The
birth matrix has fixed size on $W$ by Block (3), including
the cross-width entries. The signs and noiseless choices
remain in each occurrence. Use Projection (1) on this
expansion, keeping the passive positions and paths fixed
as in its §7. Each application has the full joint gap
on the current labels, including currents still in $\Phi$,
those used in output entries and those that supplied $L$.

A term with any free weight above two now has zero leading
coefficient. A surviving pair is either $Y_iY_j$ or
$Y_i L_{j\ell}$ with a six-run equation. Indeed two
occurrences of $L$ use different separated currents.
For each pair the projection gives the true local factor
$$
   a^4\sum_{v,\alpha,\beta,p,q}
      h_{\alpha p}(v)\Pi_{ij}(W)_{\alpha\beta}
      \frac{F_p(v)\cdot F_q(v)}{3g^2}\,k_{\beta q}(v).              \tag{8}
$$
There is one independent sum for each pair. The two
original site weights are already included. On summing
all pairs replace (8) by (3) using Fluctuation (2) and §5.
For this application leave the remaining gauge reads
including *all* passive paths as bounded multipliers.
The passive weights are absolutely summable at fixed widths,
as are the original site sums of $a^5$ with an extra
factor $a$. The finite number of subpower envelopes is
absorbed by using smaller losses in Fluctuation. The
replacement therefore costs $O_\epsilon(a^{2-\epsilon})$
on these terms even with unhit currents and with fixed
slots at the clover sites. The same proof includes the
case when a $B_s$ entry uses the very same first window.

A factor $\theta^TC^{-1}b$ gives $O_\epsilon(a^{1-\epsilon})$
by the external estimate in Paired (1). A factor
$b^TC^{-1}b/2$ gives the same bound by Block §3.
The remaining ordinary self terms gain $a$ as above.
Use the projection first, so that these gains are never
multiplied by the unrestricted absolute sum of free
curvatures. At this stage the sole nontrivial unprojected
path entries are the mixed elementary ones.

For specificity we verify their replacement by Table
directly in the marked measure. Freeze all but one mixed
site, with the other paths, connectors and $W$ included
among the outside bonds of Projection §3. At a fixed
degree this is still $O((1+y)^C/a)$ bonds. A root costs
$a^4$, so all the following volume exceptions are summed
absolutely with Paired. Elsewhere a single-use interval
costs an arbitrary power in the signed integral, by
Projection §2 on the same expansion. Use the following
cases, each at one *common* site of the two paths.

* Two trees cancel their common descent exactly. Two rays
  of the same anchor cancel exactly. In either case keep
  the specified connector or identity with the spin signs.
* Equal grid prescriptions with four or six runs use
  Projection §6 after cancellation of the common suffix.
  For four runs use order $1,2,3,4$ without the shifts.
  A later unequal corner leaves a long interval with one
  moving transverse coordinate. The disjoint-interval count
  there applies. The surviving first-axis connectors are
  along 1 for four runs and along 2 for six runs.
* For four runs against six use the penultimate first-axis
  interval as in Projection §6. A tree against either
  prescription has an unmatched medium ternary run except
  on the digit and line exceptions (6) of Projection and
  the estimate following it. At most four ordered blocks
  can be hit in the four-run case, so the same six-block
  exception suffices.
* For a ray against a grid, the middle runs of Projection
  §5 have distinct transverse lines outside the indicated
  three-coordinate strips. A tree with $O(1+y)$ runs,
  like a grid with at most six runs, cannot meet all
  $m_0/4$ lines. For rays of unequal anchors apply the
  anchor-line tube test there with zero endpoint offset.
  The outside-bond count (5) there applies to both tests.

All exceptions give at least $1/8$ of a power before
losses. The replacements telescope over the fixed list
of mixed entries, always retaining the same graph.
This use of a passive position with bounded profile is
why there is no need for an inverse-logarithmic error
against the unprojected current norm.

We are left with the original centered coefficient on
each complementary list of currents and output variables.
Use Graph (1) with arbitrary power, as in the separated
application in Block §4, keeping $W$ until after multiplying
by all the graph entries. On the sites used in (1) the
numerical profiles are exactly those of the original
ordered coefficient. Every matching in Projection is
now a partition into pure pairs from $G_N$ and mixed
triples from $\Lambda_N$. A triple consumes its current
and equation already in (6). Restriction to the remaining
labels gives exactly the complementary centered coefficient.
Conversely each such partition in the exponential produces
one matching. The factor $1/2$ in $G_N$ cancels the two
orders of a pure pair, whereas the cross term already
has one designated curvature. All other signs are the
shuffles of §2. We have thus proved
$$
 \nu_N^{\rm dir}
       =(e^{G_N+\Lambda_N}Z_N^{\rm tab}\, W_*H)
                    \otimes\nu^{\rm cur}_{s,N}
                    +O_{\rm TV}(a^{1/16}) .                         \tag{9}
$$
Here and in (5) the products with factors involving current
marks mean convolution of the polarized coefficients. In
particular the displayed tensor sign separates *measure
arguments*. It does not prescribe an independent evaluation
of the same current twice.

The entries of (3) with $l_{b\ell}$ have at most subpower
size. Hence at fixed degree the polynomial
$\exp(-\Lambda_N)$ costs $O_\epsilon(a^{-\epsilon})$ for
every $\epsilon>0$. It cancels the mixed exponential of
(9) exactly, proving (5). This last multiplication takes
place before replacing the exact local mean by its limit.
It is also necessary on a term with an uncontracted
current on the complement.

## 4. The retained coefficient and the physical positions

In the absence of microscopic currents (5) is the comparison
with the entire retained output, with $\Lambda_N=0$.
A retained physical insertion at fixed $t$ is obtained
after stopping at $t$ and before composing down to the
observation level $s$. Use this first on a list having no
microscopic currents. The fixed-level operation has bounded
cost at fixed $d,t$, including all its mixed raw and
centered allocations, by Mixed starts §4. Its leading
factor is $e^{G_N} Z_N^{\rm tab}$. In particular the
retained reference does contain the curvature covariance.
It has no term using a microscopic current consumed by
an equation. The same argument applies to any fixed
number of further gauge singlet averages of Fluctuation
(1). Include their site reads as passive roots without
paths at projection. Telescope their centered differences
beside the remaining gauge factors in (8) by Fluctuation
(2) and §5. Their discrete comparison factors are their
actual vacuum means. For a limiting assertion on additional
averages take those with convergent means on the chosen
sequence. Fixed multipliers given by the observed graph
need no such replacement.

For general physical positions use the very same point
splitting of Prescription §§1–2. Apply the chosen physical
product changes with their scalar terms to the independent
physical list first. Expand the events including every
profile derivative and every occurrence of a close bump.
Keep the surviving microscopic currents at level $N$,
with the two projections and full currents in Matrix (1).
Use the interior replacements of Prescription for the
other surviving fields through weight four and the stated
retained start for the higher fields. Each resulting
linear summand has a separated list of primitive microscopic
currents and possibly retained spectators.

In this summand assign an individual temporary odd mark
to *each* primitive current. Use (7) with precisely these
marks before extracting that ordered current coefficient.
Then restore the input labels with the original signs,
field blocks, numerical terms and test operations of
Prescription. This order matters for a stress or a lower
field represented by several currents. In particular
two different primitive marks in the same physical field
block can both be hit. The partially surviving output is
the actual subproduct of that block with its remaining
profile variables. It is not replaced by a scalar on
the original physical position. A numerical physical
term uses all its original variables, leaves no primitive
current and still multiplies the full measured coefficient.

At fixed splitting resolutions, perform the estimate (5)
at $s$ if there are no retained spectators, and at $t>s$
otherwise. In the latter case extract the retained slots
as in Mixed starts §4 on both sides. The finite sum of
fixed-level operator costs multiplies only the error in
(5). The leading factor at that stage depends only on
elementary labels and $W$. Apply Mixed starts (1) to the
remaining mixed density and its centered all-original
comparison, with the same separation of physical groups
as in Prescription (4). For the resulting coefficient
$\nu^{\rm comp}$, let $\nu^{\rm split}_{s,N}$ denote
the corresponding sum of expanded physical tests with
all their singletons at $N$ and centered output. Omitting
the optional further averages, we obtain
$$
 \left\|\nu^{\rm comp}
       -(e^{G_N}Z_N^{\rm tab}\,W_*H)
                   \otimes \nu^{\rm split}_{s,N}\right\|_{\rm TV}
 \ \le\
 \begin{cases}
 C a^{1/32},&\text{without retained positions},\\
 C_t a^{1/32}+C M_{s,t-1}^{-1/20},&\text{otherwise}.
 \end{cases}                                                       \tag{10}
$$
The constant of the second term is independent of $t$.
Indeed all coefficients of the measured factor remaining
after the cancellation in (5) are bounded independently
of $t,N$, by (3), Fluctuation (6) and the fixed-width
Table formulas. If other selected gauge singlet averages
are included here, require bounded means, multiplying
the comparison by those means. Constants in (10) may
depend on the fixed inner resolutions and physical
period. Nothing in this estimate interchanges a shrinking
gap with cutoff removal.

On smooth compact joint tests use a finite subdivision
into product boxes preserving the fixed gaps between
current supports. At a fixed stage expand in product
Fourier modes as in Fluctuation §5 and Mixed starts §4.
A finite number of physical differentiations increases
the required order by that number. A diagonal evaluation
in (2)–(4) restricts the test in the indicated arguments.
No derivative or frequency is transferred to a bounded
graph read. This proves (10) in the corresponding finite
higher seminorm, before taking any jointly Borel test.
It also allows every operation to be made directly on
the joint profile, independently of the Fourier expansion.

Project to the fixed graph $W_0$, keeping the required
connector grids until the last projection. For the new
measured term take (3) on two curvature rows and replace
$a^4\sum_v$ by the integral on the cell intersection,
$K_{pq,N}$ by $\kappa\delta_{pq}$ of Fluctuation (6).
This $\kappa$ denotes the clover variance only. The
Riemann sum error on bounded Lipschitz profiles is
$O(a)$ by the boundary strip bound of Fixed limit §3.
The other error is $O_d(y^{-1/60})$. There are finitely
many factors at each order. Use the original common
Haar products of Fixed limit §3 for all of them, including
inverse and repeated reads. Thus the limiting elementary
measure is the original fixed-path measure with the
exponential of this quadratic curvature form inside
the graph integral. It can depend on $W_0$ through
a common connector. No Gaussian law on original gauge
links was assumed.

Use Prescription (5)–(6) and §4 there on the whole
expanded physical output. At each fixed stage first
choose the inner levels as there, then $t$ for the
second error in (10), then the cutoff onset for the
first error and the fixed-stage comparison. The finite
budgets now include the numbers of curvature rows,
their widths, plane bases and smooth profile bounds.
For the rays use a positive lower bound on distances
between *different* anchors, together with the fixed
lift margins. Exhaust inverse bounds on these parameters.
Equal anchors form their own case. Compactness of the
next higher profile balls in the fixed seminorm and
the estimates before testing give the same finite-net
choice as in Prescription §4. Incidence stabilization
of a fixed named graph may still use its own onset.
The resulting limit for each ordered coefficient is
$$
      \operatorname{sgn}(I,J)\,
           \mathfrak m_J^{\,Y}(dW_0)\otimes\nu_s(I;dA),            \tag{11}
$$
where $\nu_s$ is the completed physical output of
Prescription and $\mathfrak m^{\,Y}$ is the measured
coefficient just described. For local tests use the
same selected period limit as there. The new contact
integrals are bounded on a fixed compact box independently
of large $d$, and their fixed connectors already occur
in the common measured graph. The constant and plane
metric in their limit are independent of $d$. This
proves the passage for those tests after cutoff removal.

## 5. Ordered Ward identities

Assume also the selection, almost-every-coupling and
zero-energy hypotheses of Ordered and Measured, for the
following application to physical identities. Use the
four original real test spinors, their positive centered
profile derivatives and their actual channel constants.
For a list $R$ of distinguished marked positions write
$J_i$ for the **even marked** $L_i$ of Ordered (1),
to distinguish it from (2). Use $\mathcal D_i$ for
$D_i$ of Ordered (1), with its original coefficient
$Z_N g/(ht_N)$ and both components of the current
in that formula. Pull back every completed insertion
to the original link and Grassmann variables as in
Original Ward §1. Denote the entire resulting coefficient
with positions $R$ by $\mathsf T_N^Y(R)$ and put
$$
 C_N^Y(R)=\sum_{A\subseteq R}(-1)^{|A|}
           J_A\,\mathsf T_N^Y(R\setminus A),\qquad
             J_A=\prod_{i\in A}J_i .                               \tag{12}
$$
For product profiles this formula uses the actual
coefficient on each restricted list. Use multilinearity
for joint tests. A primitive event touching several labels
is always expanded in its actual order. The new term (7)
uses a measurement only when the three labels of that
incident term are present. In particular a free
distinguished singleton with no selected event, contact
or lower block factors out exactly as $J_i$. The terms
with and without this singleton cancel in (12). This is
the argument of Ordered §3 with one additional choice
of a triple. A triple is supported at the same fine
position of its three primitive profiles, with the
prescribed original path connector. For composite
positions the intermediate displacements are those
of the physical splitting. Their enlargements shrink
with the splitting levels. The measured cell itself
is retained, as for other incidences in Ordered.

Let $\rho$ be the original smooth supported density.
For a smooth even multiplier $u$ and a coefficient
density $F$ set $\mathcal I_A(u,F)=\int uJ_AF$.
Finite inversion of (12) gives
$$
 \int\rho\,\mathsf T_N^Y(R)
      =\sum_{A\subseteq R}\mathcal I_A(1,\rho C_N^Y(R\setminus A)).
                                                                        \tag{13}
$$
For $j\in A$, $A'=A\setminus\{j\}$, replace each term
recursively by
$$
 \begin{aligned}
 \mathcal I_A(u,F)
    ={}&\mathcal I_{A'}(u,J_jF-\mathcal D_j F)
          -\mathcal I_{A'}(\mathcal D_j u,F)\\
       &-\sum_{i\in A'}\mathcal I_{A'\setminus\{i\}}
                                 (u\,\mathcal D_jJ_i,F).
 \end{aligned}                                                       \tag{14}
$$
This is exact by the zero-divergence transpose of
Ordered (2)–(3), with the same breaking, bare-current
difference and variation on $F$. In particular at
two positions it includes $-(\mathcal D_2J_1)$
in marked order. The derivative acts on the full
original insertion. For instance the new gauge reads
in it include
$$
 \begin{aligned}
 \mathcal D_j(R_v^i F_p)
      &=(\mathcal D_jR_v^i)F_p+R_v^i\mathcal D_jF_p,\\
 \mathcal D_j(e^{-\Lambda_N}P)
      &=e^{-\Lambda_N}
          \left(\mathcal D_jP-(\mathcal D_j\Lambda_N)P\right).
 \end{aligned}                                                       \tag{15}
$$
Here $P$ denotes the pulled-back coefficient before
this multiplication. The measured connector in (3)
has its actual link derivative. The vacuum number
$K_{pq,N}$ is constant on the integration variables.
For a product of links sum over all occurrences,
using $-U^{-1}(\mathcal D_j U)U^{-1}$ on an inverse,
and use the four leaves in the second term of the first
line. This depends on the actual curvature label even
when its one-point comparison vanishes. Formula (6)
was used for coefficient estimation. If using a
shifted expression for a variation, one must also
transport the derivative through the shift. Equations
(12)–(15) are in the original variables and avoid any
assumption that the variation commutes with the
equation shift.

Equivalently on the primitive marked space, if $T$ is
multiplication by $\exp(-\Lambda_N)$, the transported
operator is $T\mathcal D_j T^{-1}=\mathcal D_j+
(\mathcal D_j\Lambda_N)$. Acting on $TP$ gives
$T\mathcal D_jP$, whereas the original derivative of
$TP$ is the second line of (15). These two signs refer
to different operations. On composing several source
changes invert in reverse order before conjugation.
The transposes in (14) include the action on earlier
velocities and contacts. They preserve the ordered
commutator identity of Ordered (4) at every finite
cutoff. Borel coefficients are handled weakly as in
Ordered §1 by transposition on the entire density.
Only smooth multipliers are differentiated on the
test side. This neither differentiates a separate
indicator of rank loss pointwise nor multiplies two
distributional derivatives.

After division by $\mathcal Z$, (10) controls the
**sum** on the right of (13) after any order of (14),
by equality to the completed product. Use Ordered (10)
for the profile differences, with the corresponding
higher smooth norms before splitting. The choice
leading to (11) applies with all these bounds on the
same lists. On the limiting physical hierarchy the
argument of Measured (3)–(4) now uses $\mathfrak m^{\,Y}$.
The added form is bounded by the product of the compact
profile norms times a volume constant, with no derivative
loss on tensor factors. Hence the summable Fourier estimate
there still applies. An incident polynomial replacement
acts on independent physical profile arguments and commutes
with this measured integration, including the restrictions
of the measured profiles internal to (3). Iterating with
each remaining variation marker retained yields the same
four combined identities, with their original translation
and charge constants. This gives no separate bound on
an individual uncompensated breaking or on a bare action
derivative. Conditioning the transformations on a
particular auxiliary history is unnecessary.

## 6. Compatibility and boundary of the result

For every restriction first use the polarized polynomial
at its fixed stage. Omitting a measured variable deletes
exactly the corresponding terms of (4) and (6), also
on their complementary lists. Omitting a physical variable
restricts the earlier event systems as in Prescription
§4. The same temporary-list rule (7) is then applied to
each term. Each operation is linear in every individual
current row. Therefore the two finite spin projections
of Matrix (1) agree in either presentation, including
their mixed incidences. Restriction never assigns a
new value of $K_{pq,N}$, chooses an independent
connector or changes a coefficient on a retained block.
The empty coefficient, pure physical normalization and
the old measured coefficients are unchanged. The
comparison (11) uses the same initial physical product
choices as Prescription, including the stress.

The polarized shuffle gives graded permutations on all
inputs. Reversing the two even curvature entries in (3)
transposes the real connector and the symmetric plane
metric. Under conjugation use the transported spin
transitions and incidence prescriptions of Motion §4
and the image clover leaves, with the plane orientation
signs. The same-site mean transforms as their actual
dot product, by the microscopic change of variables.
The contraction with $C^{-1}$ in (2) is the equation
contraction of the original experiment. Thus the
antilinear operation on a whole term transports (7)
with its ordered complement and a single reversal
sign. In the limit the plane form is a multiple of
the Euclidean plane metric, so it intertwines the
corresponding changes of orthonormal frame. These are
statements for the transported experimental system.
They do not require an identification of two overlapping
but independently moved systems.

Throughout, every compulsory occupied line remains in
(6). Inserting an index indicator in the finite
transposition of (14) is valid by local constancy on
the support, as in Ordered §2. Estimates (5), (9) and
(10) concern the original summed coefficients, with
all saturations included. They assert no independent
continuum limit of each index sector.

This gives the simultaneous contact and convergence
on the stated fixed-width domain. It uses only the
explicit hypotheses above. A complementary, broader
[draft calculation in PR 1070](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/97f72223ce8c979202b0325e9ffdf2d07513a78b/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/E16-2-enlarged-original-Family-curvature-contact-combined-Ward-scope-review-dec27.md)
also discusses corrections for local columns and
square-summable shrinking rows. Its broader comparison
is not used here. In particular an untransported equation
consuming a current can have a local $a^{-2}$ times
a volume average, and a concentrated tree root need
not have a bounded site profile in (2). Neither step
is supplied by (10). No full E16.2 decision, construction
score change or mass-gap claim follows from this note.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
