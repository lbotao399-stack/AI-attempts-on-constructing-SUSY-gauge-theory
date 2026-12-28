# All sixteen spin variations occur in the measured weight-four equations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **0ac81f7de9ce39464842472c35c58373ab7bfd59**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Calibration (1)–(7)](overlap_variation_calibration_dec27.md)
  **360329061f0690f8a7c174d59eeab8ac0d6a1a01**.
* [Window (1)–(6)](overlap_gluino_window_dec27.md)
  **143292b31c0dcf22f2c15ca0c69f3e392a8d90aa**.
* [Moments (3), (7)–(9), §4](overlap_gluino_moments_dec27.md)
  **ca5ca3d599f92fbbe5b6d59509c4f6e8c83b3940**.
* [Short (1)–(31), Theorems 1–3](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Equations (1)–(2), (5), (12)–(15), Theorem 1](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Symmetry (6), Theorem 3 and Proposition 1](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Columns (1)–(10)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Fields (1)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Products (3)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Fixed marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Hybrid (2)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Phase (1)–(2)](overlap_current_phase_dec25.md)
  **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
* [Rectangular (6)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Spin history §§2–3](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Reflection (12)–(14), §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Charges (1)–(3)](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.
* [Incidence (1)–(4)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Test §4](overlap_variation_test_dec27.md)
  **bbac3c67c66feaaab80ab5bd755b87d49e6ec1c9**.
* [Deletion (1)–(2)](overlap_variation_deletion_dec27.md)
  **9d55ce21d0122ce06d91e4024b8cc3c24b1a2f38**.
* [Spin (3), (9)](overlap_variation_spin_dec27.md)
  **be65098bb0d708f185babdffaf05aed11c0ffb77**.
* [Period (1)](overlap_variation_spin_volume_dec27.md)
  **d74a183219329118aa63866e0ec8a220aae32de9**.

Use the zero vacuum energy selection of Symmetry, Proposition 1.
At total weight four let $\mathcal N_4$ be the even null space
on the fixed reference coordinates of Equations, Theorem 1.
It has dimension $40$. The physical maps of Calibration (1)
in the two limits are denoted by $G_d,G$,
$$
  G_{d,N}(V)=2a_r^4 h_N^{-2}\mathsf C^{-1}\alpha_{d,N}(V),
  \qquad G_d=\lim_N G_{d,N},\qquad G=\lim_d G_d .
$$
Here the matrix $\mathsf C$ is the skew pairing and $\alpha$
has the equation index first. The coefficient already includes
the projection to the finite null space as in Calibration.
Keep the choices there fixed.

**Theorem.** $G$ maps onto $\operatorname{End}(\mathbb C^4)$.
The kernel has dimension $24$ and is the limit of the transported
summations by parts. Both statements hold at sufficiently large
fixed selected periods with $G_d$ and the single cutoff limit.
The induced sixteen operations on measured singletons are
independent. On the full list of fields of weights $3,7/2$ they
act by the spin replacements of Calibration (7), including all
coincident tests. In particular the physical normalization
$h_N^{-2}$ in the matrix is retained.

The test here has **one physical insertion** and two centered
auxiliary bilinears. Taking the physical vector in a free
equation direction would give a gap in the argument. We correct
it into an actual null vector before using Calibration.

## 1. The tests and the two matrices

Use an interior level $q$ and exactly $s,t,M,P_q,\varepsilon_q,K$
of Window (1)–(2). Work in the cell there. Let $p,b$ be two
smooth unit-mass profiles in disjoint small balls in the rescaled
coordinates. Use an $f$ equal to one in a neighborhood of the first
closed ball and supported at positive distance from the second.
These three profiles are fixed before increasing $q$. The matrix
indices $I,J$ run over pairs $i<j$ of the four spins. With the
common spin-independent mask of Test §4, use the raw centered
measurements
$$
   A_{ij}=M^{-1}\sum_y p^{(q)}(a_s y)[X_i\cdot X_j](y),
   \qquad
   B_{ij}=M^{-1}\sum_z b^{(q)}(a_s z)[X_i\cdot X_j](z).
                                                               \tag{1}
$$
The brackets include the mask. Use the common order and field
conversion of Test. Measurement here includes the site sum,
with no scalar subtraction inside the bracket. Write
$\omega=\omega_\infty$ including its local measurements.
Put
$$
 \begin{aligned}
 D_q(J,I)&=\omega((A_I-\omega(A_I))(B_J-\omega(B_J))),\\
 H_q(V)(J,I)&=\omega\big((O(I_qV;f^{(q)})-\omega(O(I_qV;f^{(q)})))
                  (A_I-\omega(A_I))(B_J-\omega(B_J))\big).
 \end{aligned}                                                   \tag{2}
$$
Use $I_q=a_r^{-4}\mathcal L_{q,r}^{-1}E_q$ of Symmetry (6)
and Window §1, with the full even coordinates through total
weight four. These are $85$ ordinary weight-four coordinates
and $6$ bilinears on each of five profile entries. The factors
$a_q^{|\gamma|}$ of Short are included on profile derivatives.
For an input in field order use the conversion of Equations §2
on all types, so the quadratic spin stencil representing a free
field-order monomial carries the factor $\mathrm i^2$ in the
ordered operator coordinates. Equivalently the pair in field
order is the negative of the pair in source order, and the
ordinary Wick rule applies in that order. The measured
bilinears on the right of (2) have the same conversion.

Let $n(g)$ be the matrix on pairs of Calibration (2), output
row and input column. For $I_q V\in\mathcal N_4$, we have the
**exact limiting identity** at each sufficiently large fixed $q$
$$
                     H_q(V)=D_q n(G(I_q V)).                      \tag{3}
$$
Indeed Incidence (3) on the empty list is the covariance with
the physical singleton, by (4) there, including its constant
subtraction. The test on its right is the product of the
two centered measurements in (2), using the limiting numbers
as constants. The same covariance is the limit of the one
primary operation. By Calibration (7), Deletion (1) and Spin
it acts by ordinary spin multiplication. The estimate for the
finer neighborhood in Calibration §2 costs at most
$C(1+J_s+s-q)a_s$ in physical units, increasing $C$ by a fixed
factor if necessary. The ratio of this cost to $a_q$ tends
to zero by Window (2) and Short (1)–(2). Thus the acting
profile is one on every contributing path of $A$ and zero on
those of $B$. A number is unchanged as a test and has zero
variation. Therefore $A_I$ has variation
$\sum_L A_L n(G(I_q V))_{LI}$, and centering $B$ gives (3).
This step uses just the linear action on the exterior word.
There is no variation of a gauge mask.

## 2. Short-distance comparison with three even labels

Let $D_0$ be the free matrix between the Wick bilinears on
$p,b$. For a matrix $a$ with the equation index first, define
the **field-order** free coordinate
$$
       V(a)=\sum_{\alpha,\beta} a_{\alpha\beta}
                X_\beta\cdot(\gamma_\mu\partial_\mu X)_\alpha .
                                                               \tag{4}
$$
We will show, in fixed finite-dimensional norms,
$$
 \begin{aligned}
      \|H_q(V)\|&\le P_q^C M^C |V|,\\
      D_q&\longrightarrow D_0,\\
      H_q(V(a))&\longrightarrow
                    D_0 n(2\mathsf C^{-1} a).
 \end{aligned}                                                   \tag{5}
$$
The last two errors are bounded on the unit balls by a constant
times
$$
 P_q^C\frac{1+\log M}{M}+
 P_q^C M^C\big(M_{0,q}^{-14/5}+L^{-K/20}+\varepsilon_q^2\big).
                                                               \tag{6}
$$

Here are the changes to Window. They matter for two reasons.
The two exterior letters in each new label are raw at the first
joint step, and all three one-label scalars could enter a
disconnected partition.

**Connected reduction.** At $s$ the two added inputs have
total norm at most $P_q^CM^3$. Indeed each has $O(M^4)$
sites, its two raw factors cost $h_s^2$ in the units of Fixed
marks, and its prefactor is $M^{-1}$. The total bound
$P_q^CM^C$ for the arriving physical input holds on the full
space by Short, Lemmas 1 and 4, using the derivative profile
entries in rescaled units. Until $s$ there is only that
singleton. A scalar already extracted from it can be dropped
from the connected value in (2) exactly. Place **both** new
stencils on the left in their order with the same common
ket. The single-step estimates for any join follow from
Hybrid (2), which uses the two end sums of Birth for all
four new slots and permits a common site. The linear bound
$C_{J_{l+1}}L_{l+1}^{-3}$ and the join bound
$p_l^{m-1}$ for $m$ disjoint inputs are unchanged. Thus
Window (6) holds on every nonempty subset with the same
exponent $29/10$, also on differencing one input.

Use the cell estimate Window §3 with at most three labels
per cell. The old one now costs at most the old bound for
$\bar w=9/2$, and at $s$ the new total norm just proved
fits the radius $P_q^{-C_1}M^{-C_1}$. The same spare cover
unit and cross-cell weight apply. Both even new labels have
their own source variables, masks and reflected words. The
estimate for a join meeting $m$ cells uses only $3m$ labels
and their cover as there. In particular the argument for a
new start is used at just one level. All errors in the
extracted one-cell expectation with the in-cell connected
scalars subtracted are at most $P_q^C M^C M_{0,q}^{-14/5}$
for each nonempty subset. Inverting these subtractions
multiplies the error by at most another $P_q^CM^C$ by
Window (6). For three even labels $U,A,B$ the coefficient
in the logarithm of this expectation is
$$
 \omega(UAB)-\omega(UA)\omega(B)-\omega(UB)\omega(A)
       -\omega(AB)\omega(U)+2\omega(U)\omega(A)\omega(B).
$$
It equals (2) with $U=O(I_qV;f^{(q)})$. The scalar shifts
of individual labels cancel regardless of their values.
Likewise the two-label coefficient is $D_q$. This gives
the first estimate of (5) and reduces both calculations to
the total connected scalars, with the indicated error.
Only the estimate on the full space is used for a general
$V$ below.

**Which pairs occur.** For (4) replace the old singleton at
$s$ by the regular start of Short (7) at $t$ propagated to
$s$. Short (26)–(27) in the difference estimate above costs
at most $P_q^CM^C L^{-K/20}$ as in Window §5. Its two
slots are regular. Use the flat polynomial in the open columns
from $t$ to $s$ for the quadratic part. A contraction inside
this one quadratic expression leaves only a number and
drops out of (2). The flat scalar for the remaining three
quadratics is a sum over connected pairings. Every vertex
has degree two, so there is one line per side of the
triangle. Both lines from the old label are mixed and
the line between $A$ and $B$ is raw. The two-label
calculation has two raw lines.

For these multiple pairs the mixed rule of Window §4 applies
simultaneously. At the first rectangular step take the
ordered list of the four raw arguments followed by the two
projected ones. The determinant expansion of Rectangular
(6)–(7) pairs argument sublists by minors and sends the
complement in the inherited order. On an argument from
the old list use the occupied or complementary projection
appropriate to its type. On every new-to-old edge the two
identities in Window §4 then remove that projection in
the contraction. In particular with occupied projection
$P$ and graph $G'$ on the full flat band, the matrices
are $PG'=G'$ and $(1-G')(1-P)=1-G'$ in the respective
orders. New-to-new pairs use the raw rule of Phase (1)
and the corresponding first-step rule in (2). Open factors
are the same by the two ranges in Phase §1. The signs are
those of the full matching, without grouping the edges
by type. Summing the later regular steps by Phase (2)
therefore gives the stated mixed and raw propagators.
On reversing a mixed operator pair one must retain the
ordered complement until the indices have been converted.
The difference from the principal spin pole consists of
the analytic kernels of Phase, including any equal-site
term. The free sign for every oriented edge written in
field order is that of Charges (1).

For the error in this reduction iterate Short (16)–(22)
as in Window §5. At $s$ covariantize the two added raw
quadratics with the actual masks. On good configurations
the local inputs already use the raw letters and the
same-site color metric. There is no curl approximation
at this step. Errors of the mask, packing and
covariantization use the assigned send bounds of Birth
and Hybrid. In the first flat replacement replace the
paired kernels and open ends in the finite minor
expansion just described one factor at a time. The
single-error term uses the curvature error of the
corresponding raw or mixed kernel as in Window §5
and the other factors use their absolute bounds.
There are at most three contractions. This gives the
same $P_q^{CK}L^{CK}t_q\le\varepsilon_q^3$ bound after
the summations. The scalar subtraction uses all the
partitions displayed above. The part below $q-K$ and
the flat remainder there have the bounds of Window §5
by the subset estimate. This proves the reduction with
the second error of (6). In particular no free inverse on
the actual gauge ensemble or division by its top
fermion coefficient has entered the argument.

## 3. A first moment with two spin slots

The two raw lines in $D_q$ lie off the diagonal. Their
rescaled kernels have the off-diagonal estimates of Moments
§2. The powers in the two grid integrals cancel,
$M^8M^{-6}M^{-2}=1$. Thus the limit is $D_0$ with the
first error in (6).

For (4) write $\xi,\eta$ for the two ordered spin offsets
at the physical root in units of $a_s$, and $\delta$ for the
descendant displacement of the test in the same units.
Suppress fixed color and spin indices. The flat coefficient
is a functional $H_{\xi,\eta}$ on descendant tests. We
use its antisymmetric representative in the two spin
slots, including their offsets and indices. Pair against
**both** orders of two independent constant or affine
spin arguments with exterior coefficients. This identifies
the antisymmetric tensor, including the factor $1/2$
if the ordered tensor is antisymmetrized by averaging.

The bound of Moments (3) holds for $H_{\xi,\eta}$.
Indeed the one-label estimate there on the unread
remainder now uses $w=4$. The two derivatives needed
to extract coefficients are spin-slot extractions in
Short (17), with both projections of Spin history
included. There is no strip sum. Up to the fixed
multiple of $b_s$ the cost of summing offsets and
moments is again a polynomial in $1+b_s$, with the
test supremum inside the coefficient norm. Beyond this
range use the same $P_q^{CK}L^{CK}$ bound with the
exponential slot tails, costing at most
$\varepsilon_q^3$ after truncation. A possible constant
normal-ordering subtraction disappears in both extractions.

The two constant slots give zero at weight four for
each descendant of (4), also with the first profile
moment. One affine and one constant slot read precisely
the indicated derivative on the specified argument,
with the second order obtained by antisymmetry. Indeed
the differentiated weight-three product has weight four.
The principal scaling factor is
$M_{s,t}^{4-4}M_{s,t}^4 M_{s,t}^{-4}=1$
and both slot factors $h_s$ cancel against the reading
units. The derivative of either argument projection on
an affine input can only add a constant on that slot,
which is killed by the zero two-constant reading.
This is the polynomial test of Short (24) and Fields,
Lemma 2, with the two spin slots. These statements
hold before truncation, with the allowed tail error
after it. No equation from (4) was set to zero in
taking these readings.

In one connected pairing denote the physical slot joined
to $A$ by its offset $\xi$, the one joined to $B$ by
$\eta$, relabeling their spin and order signs at the
same time. Use variables $x,y,z$ in the profile units
for the three roots. The three lines are the mixed
$U_M(x-y+\xi/M)$ and $W_M(x-z+\eta/M)$, and the raw
$T_M(y-z)$, each in units $M^3$ and with the indicated
orientation after multiplying by the order signs. With
grid measure $M^{-4}$ at each variable the outside power is
$$
              M^{12} M^{-9} M^{-1} M^{-1}=M.
$$
In particular replacing a differentiated singular spin line
by its off-diagonal limit would be unjustified.

Shift the summation variable $x$ by $\xi/M$ so $U_M(x-y)$
is unchanged in every term of the expansion. Keep the exact
far kernel in the zeroth term. The product of the displaced
profile and the other mixed line becomes
$$
 f(x)W_M(x-z)+M^{-1}\big[
    ((\delta-\xi)\cdot\partial f)(x) W(x-z)
       + f(x)(\eta-\xi)\cdot\partial W(x-z)\big]
       +\operatorname{Err}.                                      \tag{7}
$$
Here $W$ is the corresponding free spin kernel. The other
factors are $p(y)b(z)T_M(y-z)$. Their arguments at
nonzero terms, and that of the shifted $W_M$, stay away
from the far diagonal for large $q$. For truncated offsets
use the first and second difference estimates of Moments §2
on a slightly larger compact set. Telescoping one unit
at a time and Taylor expanding the descendant profile as in
Moments (8) give an error at most
$P_q^C (1+|\xi|+|\eta|)^2/M^2$ in the descendant test norm.
Higher fixed derivatives on $\delta$ already contribute
at least two inverse powers from the second derivative on.
The first bound in Moments (7) pays for $U_M$ in this
error. The leading term cancels by the zero reading above,
including the other assignment of the two ordered arguments.
The first-order terms can now use the smooth-test error
for the spin line in Moments §2, and the far and grid errors
there. With the moment bound this costs at most the first
term of (6).

The $\delta$ moment vanishes. In the continuum pairing,
the two terms with $-\xi$ in (7) give the distributional
derivative of the near spin line by integration by parts
in $x$. The $\eta$ term differentiates the far spin line
directly. Thus the answer consists precisely of the connected
Wick pairings of (4) with the two bilinears. In particular
no point value of a distribution of degree four needs to be
chosen. Only one spin line can be singular, and it is
locally integrable before differentiation.

In field order the left Dirac derivative of the spin
kernel is $-2\mathsf C^{-1}\delta_0$ by Charges (1)
and Moments §4. The term at the far support is zero.
In the order $X_\beta,(\slashed\partial X)_\alpha,
X_i,X_j,\ldots$ the two contractions of the second
entry with the next pair have signs $+,-$. They give
$$
 \sum_{\alpha,\beta} a_{\alpha\beta}
 \left(-2(\mathsf C^{-1})_{\alpha i} X_\beta\cdot X_j
        +2(\mathsf C^{-1})_{\alpha j} X_\beta\cdot X_i\right).
$$
The two color components are identified, with no extra
trace at this join. Since $\mathsf C^{-1}$ is skew this
is the replacement of $X_i\cdot X_j$ by (2) of Calibration
with $g=2\mathsf C^{-1}a$. The physical profile on this
support is one. Contracting with $B_J$ proves the last
line of (5).

## 4. From the free tests to the physical matrix

The free bilinear matrix at nonzero separation is invertible
by Short, Theorem 3. Equivalently it is, up to sign and the
color factor, the second exterior power of an invertible
spin kernel. Choose the two balls small enough that the
free smeared matrix $D_0$ is invertible. It follows from
(5) that $D_q^{-1}$ is uniformly bounded for large $q$.

Let $\mathcal N_4^0$ be the free null space. Choose a
complement $W$ in the full source space. By definition of
$\mathcal N_4^0$ there are $75$ separated free tests whose
values on a basis of $W$ form an invertible matrix.
Indeed the kernels of all these functionals intersect
in $\mathcal N_4^0$ and one can choose a basis in the dual
of the quotient. Use the corresponding **connected to
the distinguished singleton** values
$\omega(O\,Y)-\omega(O)\omega(Y)$ with $I_q$ on each
field and the rescaled test profiles. Denote the two
linear maps to these values by $L_0,L_q$. By Short (9)
on this fixed finite list, including its one-point tests
and each required derivative of a profile,
$$
             \|L_q-L_0\|\le C\varepsilon_q .
$$
The spectator products in this step are all physical and
separated. Increase the fixed comparison order if they
use fields of higher weight, as in Short, Theorem 3.
Consequently $L_q|_W$ is invertible with bounded inverse.
Its full map kills $I_q^{-1}\mathcal N_4$. Since the
latter has dimension $40$ by Equations (15), it is
exactly the kernel. For $V\in\mathcal N_4^0$ put
$$
     V^{[q]}=V-(L_q|_W)^{-1} L_q V .
$$
Then $I_q V^{[q]}\in\mathcal N_4$ and
$|V^{[q]}-V|\le C\varepsilon_q |V|$. In particular this
holds on the sixteen coordinates (4). The error they
produce in (2) tends to zero by the first bound in (5)
and Window (2).

Combining (3) and (5), and applying the fixed left inverse
in Calibration (3), gives in operator norm
$$
 \boxed{\displaystyle
          \lim_{q}G\big(I_q V(a)^{[q]}\big)
                         =2\mathsf C^{-1}a .}                    \tag{8}
$$
Here, for every individual $q$, both regulator limits have
already been taken. In particular for a **single fixed**
large $q$ the sixteen physical vectors so obtained have
linearly independent images. They span a subspace $W_*$
on which $G$ is an isomorphism. This proves surjectivity.
Equation (3) also detects the full rank in singleton
measurements by the same $36$ tests at this fixed level.

By Calibration the linear maps $G_{d,N}$ converge in the
two successive limits. On $W_*$ their inverses therefore
exist and converge beyond the successive thresholds.
Subtracting $(G_{d,N}|_{W_*})^{-1}G_{d,N}$ from the
identity gives converging projections onto the kernels.
At finite cutoff the kernel in these coordinates is
exactly the preimage of the $24$ effective summations by
parts of Equations (5), (12)–(13). Indeed the remaining
sixteen coefficients are multiplied by an invertible
matrix and a nonzero scalar. The maps $V\mapsto V_N$
converge to the inclusion in the two limits by the
fixed complement construction. This proves the kernel
assertion in physical coordinates as well. A limiting
summation by parts here means the limit of a subspace,
without assigning limits to individual unnormalized
representatives.

The action on the low fields follows from Calibration (7)
by choosing a preimage in $W_*$. A change of that preimage
by a kernel vector has zero such action. These statements
about the even sector neither determine the ratio of the
odd gluino equation to the current nor identify a
transformation on arbitrary coincident products of larger
weight. No grade is assigned.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
