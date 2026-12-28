# Testing the mass contact against retained physical insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2, E10.2, E12.2, E15.2, E16.2 and D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **44a194c3dfda82840e7c292453ee74150a4e52f6**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Here $N$ and $s$ always refer to the increasing schedule. The common microscopic spacing, law, spin lifts and current coefficients are the ones in MassTransfer §6. Use the unaltered physical products with their prescribed scalar subtractions.

* [MassTransfer](overlap_ward_mass_transfer_dec28.md)
  **a66c76080ce8b58b5a012e88bbb7b2cc50997ea6**.
* [MassResponse](overlap_ward_mass_response_dec28.md)
  **f35093409b513bee775cb40b777b473c3885dc02**.
* [MassIntegral](overlap_ward_mass_symbol_dec28.md)
  **9db9c35f2e7b8fbd1d67d51eaeb2e98cf2aa3c81**.
* [Matching](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Bilinear](overlap_bilinear_measured_contact_dec27.md)
  **de558f8f22bb2a9fc66af3b17f275a7d124ea5a7**.
* [Step](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [FullLimits](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [FieldEq](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Birth](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Marks](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Breaking](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Translations](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Common](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Modulus](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Quantum](overlap_local_ward_coefficients_dec28.md)
  **5f5045f046215936ef2077bd1f3862057f91c112**.

## 1. One mark with two test arguments

Use $M_{s,l}=a_s/a_l$ for $s\le l$,
$\rho_s=b_s^2a_s$ and the complete position
tests of Columns (1). Consider a translated
even mark $\mathcal R$ with assigned site $o$,
one factor $f(a_No)$ and a second factor
$b(a_Nv)$ at a specified argument $v$ on
the stencil. Allow a finite sum of such
marks and the true chains of Breaking,
Lemma 1, rooted at the differentiated bond
or at a specified end. Keep all the sites of
each term on its assigned support, including
the two original arguments. The letter $b$
in a test is distinct from the cover parameter
$b_s$.

Take the overall coefficient $a_N$ **outside**
the mark. Require the raw insertion bounds of
Columns §2 with an allowed loss
$C_\epsilon M_{0,N}^\epsilon$ for every fixed
$\epsilon>0$. In particular these hold for
the unscaled shifted pair $gJ_N(o;b)$ of
MassResponse §1 times $f(a_No)$. Its two
remaining raw letters have weight $h_N^2$,
its clover and tangent use the protected link
bounds of Breaking, Lemma 1, and its failed
part uses only the value norm, with the actual
assigned tests. The factor for the profiles
is bounded in the complete test norm on the
box hull. At a fixed index $j=J_N$ the cost
of the differentiated grouped chain of
length $n$, including the displacement and
cover weights, is bounded by
$$
       C'_j(1+n)^{C'_j}e^{C'_j n/b_N} e^{-c n}.
$$
Use the derivatives through $J_N+1$ as in
Breaking and the price of the stencil in
Marks §2. The rate before powers may be
decreased once for the distinguished factor.
The resulting allowed powers of the weights,
the one extra position and the fixed number
of spin and link factors fit Step (3)–(4).
Equivalently the raw bounds follow by inserting
the clover at the end of the very same chain
of Breaking, retaining its read ball of fixed
radius and one more argument. This only adds
a bounded enlargement and the derivative
product rule of Marks. The weights removed
from the original row cost at most a fixed
power of $x_N,h_N,t_N^{-1}$, all bounded
by $C_\epsilon M_{0,N}^\epsilon$. A single
failure does not have to pay for independent
copies of this mark. A fixed number of other
physical insertions uses the same finite
multiplicity estimate of Products §3.
These bounds also hold with the factor
$g$ or $1/g$ on the mark.

We use two cases.

1. A charge-two pair modulo four. Its
   reading space at weight three consists
   of the two mass coordinates. It has no
   scalar at any step.
2. A neutral mark for which the **complete**
   constant-profile tensor has no equivariant
   map to the weight-three neutral space.
   The latter consists of the four axial
   coordinates of Bilinear (1). Here take
   covariant placements under the proper
   signed permutations, as in Columns §1.

Write $\mathcal D_s$ for the diagonal lift
at top weight three, with starting level $N$.
It uses $fb$ and no derivative of either
test. Let $\mathcal P$ be its constant-profile
reading. For a common lift this is the full
$P_3$ on the short regular terms. By Columns (4)–(6),
$\mathcal P\mathcal D_s=1$ at this weight.
Indeed the only eligible order is $(3,0)$, so
no strict triangular entries in Products (4)
occur. At $N$ the on-site pair with coefficient
$\mathsf w$ in reading coordinates has unweighted
coefficient $h_N^{-2}\mathsf w$ by Columns (2),
in the orientation of the raw lift.
The two spin transitions on the common
diagonal multiply to the transition of an
even field. Use the prescribed orientations
of the mass coordinates when passing from
$\mathcal D_N$ to a physical field.

## 2. The completed linear reading

Take reference level zero for the pair.
Use the maps $\mathcal T_s$ with the child
sum of Products §2, and $\mathcal L_{s,i}$
of Columns (7), in the indicated order.
Put $c=\mathcal P\mathcal R$,
$Q_N=\mathcal R-\mathcal D_N[c]$, using
the raw reading at $N$. Propagate the
increments and record their scalars separately.
Use the recursion of FieldEq (7)–(9):
$$
 \begin{aligned}
 z_s&=\mathcal P\mathcal T_s Q_{s+1},&
 Q_s&=\mathcal T_s Q_{s+1}-\mathcal D_s[z_s],\\
 \mathsf w&=c+\sum_{\substack{0\le i<N\\\mathrm{levels}}}
                           \mathcal L_{N,i}z_i,&
 r_s&=\sum_{\substack{0\le i<s\\\mathrm{levels}}}
                           \mathcal L_{s,i}z_i .
 \end{aligned}                                                     \tag{1}
$$
One can start the first line at $N-1$ by
taking the full $\mathcal T_{N-1}\mathcal R$,
reading it and subtracting its complete lift.
This is equivalent by Columns (4) and avoids
using a zero-reading gain on a raw chain.
The $z_s$ are independent of the translated
root by Products §2. In case 2, $c$ and all
$z_s$ vanish by covariance. Here the tests
are frozen before the readings, so even
two displaced arguments add no representation
of profile derivatives at weight three.

The nonscalar image at level $s$ of
$\mathcal R-\mathcal D_N[\mathsf w]$ is
exactly $Q_s-\mathcal D_s[r_s]$. To verify
it, the corresponding statement at $N$
is (1), and the ordered identity
$\mathcal T_s\mathcal D_{s+1}
=\mathcal D_s\mathcal L_{s+1,s}^{-1}$
takes $r_{s+1}$ to $r_s+z_s$.
In particular the sign of the second
sum in the residual is negative.

For the estimates, an unprojected first
step costs at most $C_{J_N} L_N$ by
Columns (2) after the child sum. This
single factor fits the allowed loss of §1.
At subsequent steps (3) of Columns with
$\bar w=3$ gives $C_{J_{s+1}}L_{s+1}^4
L_{s+1}^{-4}$ before the bounded projection.
This application uses the **two-position**
Taylor remainder there, valid for the
chain argument as a point on the support.
The product of the resulting pre-ratio
constants on any interval is at most
$C_\epsilon M_{0,N}^\epsilon$ by Breaking
(1) since $J_s$ tends to infinity. For
each $\epsilon$ the finitely many lower
levels have a finite product. Finally
$\|\mathcal L_{s,i}\|\le
C_\epsilon M_{i,s}^{-1+\epsilon}$ by
Columns (8), and the sum of these bounds
over $i<s$ is bounded for $\epsilon<1$.
Splitting the available loss between
these estimates proves, for every fixed
$\epsilon>0$,
$$
  |\mathsf w|+
   \sup_{0\le s\le N}
   \left(\|Q_s\|+\|\mathcal D_s[r_s]\|\right)
             \le C_\epsilon M_{0,N}^\epsilon .                     \tag{2}
$$
The estimates are per assigned root before
evaluation on smooth profiles. Thus the
coefficient $a_N$ leaves a gain
$C_\epsilon M_{0,N}^{-1+\epsilon}$ on the
whole nonscalar residual at every level.

## 3. Coupling to other physical fields

Let $W$ be any fixed physical word of
Products with smooth tests and with a
positive physical margin from the root
support of $f$. Other positions of $W$
may coincide among themselves. Use the
start $N$ or a retained start $t$ of
Products §1 for $W$, with $t$ sufficiently
large for that margin. Use the birth at
$N$ for the shifted mark. We claim
$$
 \begin{aligned}
 &\omega_{d,N}\big(a_N(\mathcal R-
                    \mathcal D_N[\mathsf w]) W\big)\\
 &\quad-\omega_{d,N}\big(a_N(\mathcal R-
                    \mathcal D_N[\mathsf w])\big)\,
                         \omega_{d,N}(W)
          =O_{d,f,b,W}(M_{0,N}^{-1/2}).                            \tag{3}
 \end{aligned}
$$
Here summation over the assigned sites
is understood on each integrated mark.
In the charge-two case the second term
is exactly zero.

Indeed all terms in the **extracted**
scalar of the singleton factor out of
the whole functional and cancel in (3),
regardless of their size. Remove them on
both sides before bounding. For the
increments keep (2) with the coefficient
$a_N$. With $W$ born at $t$, down to
that level this is the ordinary one-mark
integration. At $t$ put its new raw slots
before the old ones in the matching of
Birth §2. Retain the old exponent and
the old packing with the marked increment.
Slots of $W$ can contract to both. The
new bounded list is treated by Marks §3
and Products (7), so this step is also a
mixed step with the indicated two inputs.
In particular it does not require moving
a lattice inverse through an operator.
For $W$ born at $N$ the same estimates
apply with the original raw lists.

To spell out the gain, use one group for
$W$ and one for the residual. At the first
mixed output of a specified subset of $W$
the nonzero evaluated entry has cover at
least $c M_{0,s}^{19/20}$ for large $s$
by Products §5. Its arguments include
the actual root profile of the residual.
Thus even a shift through the whole gap
by a long chain gives this gain. The
one-step multilinear bound (7) of Products
has exactly one residual-bearing input
and the remaining factors cost at most
$C M_{0,s}^C$ by (6) there. The linear
term before passing from cover exponent
four to two costs at most $C_j L_{s+1}$
on an earlier mixed increment. The same
induction as Products (10) therefore gives
$$
  C_\epsilon M_{0,N}^{-1+\epsilon}
                 \exp(-c' M_{0,s}^{19/20})
$$
on the mixed increments and extracted
mixed scalars, with a changed constant on
the finitely many lower levels. Indeed
half of the cover gain absorbs the
polynomial and the linear factor, and
each term has just one occurrence of
the residual. Scalar subtractions on the
$W$ group alone are those of Products
and Translations, already included in
its bounds. The mixed scalars sum after
the count $C_d M_{0,s}^4$ of roots.
At level zero use the finite-partition
bound of FullLimits §2 with (2). The
residual singleton contributes the same
small bound there, after removal of the
factored scalar. Subtract its expectation
times the bounded expectation of $W$.
Taking $\epsilon<1/2$ proves (3), uniformly
in the allowed start of $W$. The proof
also applies with the **first** mass
field kept at $N$ when the start of $W$
changes. In that case use the unchanged
bounds of Products (6) on the first field
and its difference zero. The mixed
recursion of Products (10) below $t$
then gives its stated difference factor
$M_{s,t-1}^{-1/20}$. At $t-1$ the two
mixed entries are bounded separately.
The mixed scalars at and above $t$ in
the all-microscopic product have the
summable tail of (10). Consequently
the difference of these two physical
products at fixed $d$ is bounded by
$C_{d,f,b,W}M_{0,t-1}^{-1/20}$ on bounded
sets of mass reference vectors.


## 4. Identifying the vector on the increasing schedule

Take $gJ_N(o;b)$ for the first case.
Write $v_{d,N}$ for the physical reference
vector of $a_N\mathcal D_N[\mathsf w]$.
It exists uniquely on the mass block by
Matching (1)–(2) and Bilinear (9). Indeed
this lift is exactly a linear combination
of the two unweighted on-site mass stencils
with profile $fb$ and the specified slot
weights. There is no identity coefficient
by charge. The vector is independent of the
test profiles, since only constants are read.

Use the two reflected mass tests of
Matching §3 at their **microscopic**
birth. Take $fb$ equal to its fixed
positive-side test with $b=1$ near the
support of $f$. Subtract (3) from
MassTransfer (1), using Common (1) on
the microscopic arguments. With $G^2_{d,N}$
the reflected matrix on this block,
$$
 \left|G^2_{d,N}
     \left(v_{d,N}-4 I_{\rm mass}
                 (\beta_N\mathsf Z_{d,N})^{-1}e_-\right)\right|
         \le C_d(x_{N_1}^{-1/4}+M_{0,N}^{-1/2}).                    \tag{4}
$$
The reference parameter $x_{N_1}$ in
(4) uses the first integration. By the
Hermitian-part inequality of Matching §3,
$|G^2_{d,N}u|\ge c|u|$ at the selected
periods beyond their onsets. In particular
$v_{d,N}$ stays bounded and the difference
inside parentheses goes to zero. This
argument never multiplies a small retained
comparison error by an uncontrolled
effective vector.

Now (3) and its change-of-start estimate
apply on every such $W$. In the original
extraction for $Z_N\mathcal E_2$ restore
$d_N/2$ of MassTransfer §6. Write $a>0$
for the translation coefficient of Modulus
and $\kappa$ for its matching constant.
After the modulus conversion the limit
of the one-shift contribution is
$$
 \boxed{\displaystyle
    I_{\rm mass}\,
       \omega_\infty\big(\mathsf O(\mathsf Y^{-1}e_-;fb)\,W\big).} \tag{5}
$$
Here $\mathsf O$ is the limiting physical
field of Bilinear (1), with the original
order of products in the other group.
Use $N$ first at fixed period with the
retained onsets of FullLimits (1), then
the selected periods. The errors in
(3)–(4) are needed at fixed period only.
The unconverted coefficient uses (10)
of MassTransfer. For the second case
(3) instead leaves exactly the actual
singleton expectation times the expectation
of $W$, up to the indicated error.

These statements concern the specified
microscopic shift. Incidences of an elementary
source on other positions must still be
taken with their actual supports. There is
no statement about an additional arbitrary
test of the integration history.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
