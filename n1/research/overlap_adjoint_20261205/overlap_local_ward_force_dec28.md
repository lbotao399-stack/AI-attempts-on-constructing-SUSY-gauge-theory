# The action derivative and two shrinking clovers in the original Ward units

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **3854b445723dc42df7d2602ccdbc5ff6c3feaca7**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the trajectory, physical tests, order of limits and hypotheses of WardLimits §1, including the two counting norms. Apply the reflected rule to the opposite output. No additional history test is imposed.

* [WardLimits](overlap_local_ward_limits_dec28.md)
  **09e40adbad22748f243e378db158a8379f133ea9**.
* [Near](overlap_local_ward_incidence_dec28.md)
  **39dcf4cad175eddb0bda9a7dcb317680d38b5183**.
* [Separated](overlap_local_ward_separated_dec28.md)
  **f95ac7e577aa2c0c487724bbaecdda9f9cf1dc55**.
* [Limits](overlap_measured_limits_dec28.md)
  **d032ce9b9835b93611b90a7210eb0ed6f75eec35**.
* [MeasuredForce](overlap_equation_measured_force_dec27.md)
  **a029db5a1e91d5e5e0e2a22cd24940dbf71c6840**.
* [Curvature](overlap_equation_curvature_dec27.md)
  **0e836e7dd081b9be914b7d5d1250124e2c7264eb**.
* [FieldEq](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Basis](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Columns](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Field](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Channel](overlap_channel_transport_dec27.md)
  **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**.
* [Rough](overlap_channel_rough_dec27.md)
  **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
* [Support](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Parts](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Coefficients](overlap_equation_coefficients_dec27.md)
  **0a46259bb8712ea3a6703948eb1bdb45b4abc0fb**.
* [Break](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Force](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Release](overlap_reconstruction_release_dec27.md)
  **11b7924b4e19107648f7b350fa9fd15cd46f6103**.
* [Hybrid](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Rows](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Weights](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.
* [Matrix](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Batches](overlap_dimension_four_batches_dec27.md)
  **ba74552ecbb592d43686ca57ebbec53f13af80ee**.
* [Schedule](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.


## 1. The three normalizations in the comparison

Use the fine spacing $a=a_N$, fixed period
$d$, retained level $t$, ratio $M=a_0/a$,
running parameter $y=x_N$ and current
factor $Z_N=k_1/(a_N\Lambda_N)$ of
WardLimits. The curvature polynomial in
Curvature (2) is
$$
        (\nabla_\mu F^{\mu\nu})\cdot\gamma_\nu X ,
      \qquad [\nabla_\mu,\nabla_\nu]=-iF_{\mu\nu},\qquad
                  \nabla_\mu=\partial_\mu-iA_\mu
$$
in the Euclidean and adjoint metrics of
Curvature (1). The matrix connection acts
by commutator on adjoints. Use its physical
vector $V$ in the five-coordinate space of
Basis, including the two profile derivatives.
Curvature (1) gives the negative variation
of the geometric action with the coupling
squared restored. WardLimits (8), (11)
realize the **fixed** physical insertion
using either action derivative. No power
of $Z_N$ may be added to that limiting
assertion.

Here we compare instead the actual
$Z_N G$, where $G$ is the Wilson derivative
$G_W$, the total derivative $G_W+G_w$
or the clover $O_3$ of Curvature §2.
The collar derivative $G_w$ is always
understood with its weight. In the units
of Curvature (9) the five-vector in the
physical basis for this insertion is
$$
              V_N(G)=a_r^{-4}\mathcal L_{N,r}^{-1}
                                      Z_N\mathsf w(G),             \tag{1}
$$
where $r=r_{9/2}$ is its reference level,
$\mathcal L_{N,r}$ the original ordered
lift and $\mathsf w$ the bare-end
effective vector of FieldEq (9) with
those same columns $\mathcal D_N$.
It need not be bounded. We will keep
the representative with this vector
at $N$ on **both** sides. Finally, the
comparison currents for the signed
contact prescription are bounded
in the physical normalization. These
three statements use the same law.

Write $P_i$ for the $i$-th actual current
in Limits (1), evaluated on the positive
central profile derivative. The original
row identities, in this order, are
$$
 \begin{aligned}
          G_W+G_w &= b_6+\mathcal E_2 ,\\
          G_W     &= b_6+\mathcal E_2+b_4 ,\\
          O_3     &= b_6+\mathcal E_2+b_4+b_3 .
 \end{aligned}                                                     \tag{2}
$$
Indeed $b_4=-G_w$ and
$b_3=O_3-G_W$, by Rows §1 and
Curvature (3). In the first line
the one-slot and cubic corrections
to $b_6$ cancel the corresponding
ones in the gauge equation
$\mathcal E_2$, also at a direct
elementary hit. This uses Near (6)
on both terms, not separate numerical
estimates of their contractions.

By linearity of WardLimits (3), take
as the three current comparisons $P$
respectively
$$
                P_6,\qquad
                P_6+P_4,\qquad
                P_6+P_4+P_3 .                                     \tag{3}
$$
In (3) and below, a profile derivative
is taken only once. Thus $P$ in the
current slot of WardLimits (3) denotes
its vector before testing. Denote by
$\nu_q$ the operation of WardLimits (2)
on the original integral, $q$ the common
event level. Use the retained prescription
on every other physical position $I$.

## 2. Replacement using an actual clover at the fine end

Let $H$ be either the one-step or
the two-step clover of Curvature §3,
now at $N$, with the same unit central
covariant difference in both cases.
In the latter divide by four before
the difference. Keep the birth and
placement rules of that section. Its
initial vector is $e_3=(0,0;0,0,1)$
by the affine-curl test there. For
each $G$ listed above form the row
$$
 \boxed{\displaystyle
 Z_N\left\{\frac{\mathsf w(G)_3}{\mathsf w(H)_3}H
       +\mathcal D_N\left[\mathsf w(G)-
              \frac{\mathsf w(G)_3}{\mathsf w(H)_3}
                                      \mathsf w(H)\right]\right\}.} \tag{4}
$$
The third coordinate of the second
term vanishes. We use the original
$\mathcal D_N$, not the column obtained
by changing the basis to $H$. When
acting on a test with event multipliers,
a profile direction in $\mathcal D_N$
uses the original $a_N\partial f$ on
that whole test, with the original
difference or derivative of its
definition. This is independent of
the explicit central derivative
in the comparison current.

We claim that $Z_N G$ and (4), each
completed with the **same** (3), differ
in total variation by at most
$$
       C_{q,t,d,I}
               \left(\exp(-c y^{1/40})+M^{-1/20}\right).             \tag{5}
$$
This holds also for the representative
$Z_N\mathcal D_N[\mathsf w(G)]$ in place
of (4). The latter is exactly the
microscopic one-field column of (1)
since $a_r^4\mathcal L_{N,r} V_N(G)=
Z_N\mathsf w(G)$. An odd singleton
has no scalar subtraction. Here the
completed product with other fields
is specifically the signed Ward
prescription, not an additional
independent choice on the three rows.

First, (8)–(11) of FieldEq apply in
this spinor multiplicity to $H$.
Curvature §3 checks the radial readings
and the raw finite stencil bounds.
For clarity, the unit determinant
transports are finite products of
fixed length, every link derivative
uses one of those factors, and the
unit mesh displacement of the difference
is unchanged. The enlargement of the
fixed raw supports and their bounds
is finite before choosing the schedule
ratios. There is no lower reading or
second weight in this channel by Basis
and MeasuredForce §1. Consequently
$$
       |\mathsf w(H)-e_3|\le L(J_N)^{-9/10},\qquad
                          |\mathsf w(H)_3|\ge 1/2
$$
eventually, with step ratio $L(J_N)$.
Use Curvature (5), §5 for the bounded
vectors of the other rows. Moreover
$\mathsf w(\mathcal D_N[v])=v$ since
$Q_N=0$ for this input in FieldEq (8).
Thus the effective vector of (4) is
exactly $Z_N\mathsf w(G)$. The
difference between $Z_N G$ and (4)
is the difference of
$$
 \begin{aligned}
 &Z_N(G-\mathcal D_N[\mathsf w(G)]),\\
 &Z_N\frac{\mathsf w(G)_3}{\mathsf w(H)_3}
                          (H-\mathcal D_N[\mathsf w(H)]) .
 \end{aligned}                                                     \tag{6}
$$
The prefactor after removing $Z_N$
is bounded. The same first line alone
gives the difference with the direct
column.

On the empty measured list retain
the whole coefficient at $t\ge r$
**before** applying the other physical
operators. For either parenthesis in
(6), FieldEq (11) gives the array per
ancestor at $t$ bounded by
$C_\epsilon M^\epsilon M_{t,N}^{-3/2}$
where $M_{t,N}=a_t/a_N$. The bound
for $G$ at a collar zero is the weighted
first-step one of Curvature §§2,4.
An extracted number of the single
odd label is zero throughout. Using
$Z_N\le C_\epsilon M^{1/2+\epsilon}$
by Break (12), the array now costs
$$
 C_{\epsilon} M^{1/2+2\epsilon}M_{t,N}^{-3/2}
               =C_{\epsilon} (a_0/a_t)^{3/2}M^{-1+2\epsilon}.
                                                                    \tag{7}
$$
At fixed $t,d$ sum its finitely many
anchors and use the marked restoration
of Products and the fixed output
bound of Hybrid §2. In particular no
$N$-dependent cost of a higher mixed
block is required. The physical
operators of $I$ are bounded at $t$
by Products (12). On the test $F_q\Phi$
of WardLimits the physical supports
are separated, so the two starts give
precisely this action, by Hybrid §§1–2.
With $0<\epsilon\le1/10$ the resulting
bound is $C_{q,t,d,I}M^{-4/5}$.


Now use Separated (1) on these same
linear rows. Here is a verification
for $H$ and the added columns. Each
has the orientation and the one-slot
chirality of the linear force. The
two-step paths add a bounded number
of links, of bounded distance from
the root. Thus the site cost and
two-copy estimates through the first
step are exactly those checked for
the finite one-slot columns in
MeasuredForce §2 using Force §§2–3.
The scalar $Z_N$ occurs only once in
a row and the other coefficients in
(6) are bounded. For the signed
ancestor estimate use the argument
of Limits §3 on the five field and
profile columns. In detail the
corresponding raw Break column has
the same readings. Subtract it at the
first level. The regenerated readings
of the difference down to an ancestor
at level $l$ are the $z_l$ in
MeasuredForce (2) with the bounded
initial stencil cost for $H$.
Their lifts have total norm at most
that initial vector bound times a
fixed constant, by the product
$4C_{J_k}/L_k$ in that calculation.
Use Channel (1) on the interval to
the ancestor and the unused part of
the zero-reading estimate Break (5).
These are Release (2), including
the sum over all descendants before
bounding. The same argument applies
to a fixed finite linear combination.
The zero-reading difference can be
bounded using the separate stencil
costs even if its reading is zero.
This verifies the inputs of Separated.
Matching of the **effective** vectors
in (6) and (7) always uses FieldEq,
so equality of the two families of
columns has not been presumed.

For $A=\varnothing$ in WardLimits (2)
the measured comparison of each
line of (6) is the bounded coefficient
$\mathfrak m_N$ times its empty
marginal with error at most
$C_{q,t,d,I}\exp(-c y^{1/40})$.
The nonempty sets have the separate
$C_{q,t,d,I}a^{1/20}$ bound. Use the
product boxes, profile orders, tensor
expansion in the extra sites and
alternating extractions of WardLimits
§3, also for the two profile coordinates
in (4). At fixed $q$ derivatives of
a close multiplier are bounded and
preserve the margin after enlarging
by the finite stencil range. In the
difference of the completions both
terms with the current cancel at
finite cutoff. This proves (5), on
the stated counting balls and before
passage to the limiting graph.

One may also split by the common
failed root. For (4) use the last
part of Limits §3 with $H$ in place
of a finite one-slot column. Its
additional fixed paths fit inside
the root window once $N$ is large.
With $S_N=\exp((\log\log y)^2)$
the initial failed contribution
per ancestor with $Z_N$ removed has
the bound $C e^{-3S_N^{7/4}}$
there: the finite paths have only
polynomial value cost and on the
empty regular chart this masked
row is zero. The common-mask and
one-flag proof of Rough §2 applies
to the first failed face with all
preceding decisions retained. The
remaining interval and the measured
replacement are those of Limits §3
and Separated §4, now with bounded
coefficients after removing $Z_N$.
Together with (2) and WardLimits (6)
this gives for either representative
on the failed part the bound
$C_{q,t,d,I}\exp(-S_N^{3/2}/2)$
with zero comparison there. Subtract
for the successful one.

## 3. What survives in the Ward identity

All the errors (5)–(7) vanish at fixed
$q,t,d$. Include them for the finite
set of representatives and their
sublists in WardLimits §5, with the
same unit balls, local period tests
and order of limits. No convergence
of (1) or estimate involving
$|V_N(G)|\,M_{s,t-1}^{-1/20}$ at the
slow level is needed. In particular
one has not inserted a moving vector
in a fixed-vector statement about
the measured limit.

Let $T$ be the completed physical
product, $\mathfrak m_{J_{\rm meas}}$
the limiting measured coefficient,
$J^\flat$ the trace projection of
the current, and $\ell^i$ the trace
weights of WardLimits (11). For
$Z_N G$, (4) and its direct column,
always in the order of (2), (11)
there gives the respective limits
$$
     -\begin{pmatrix}
            \ell^6\\
            \ell^6+\ell^4\\
            \ell^6+\ell^4+\ell^3
       \end{pmatrix}
         \mathfrak m_{J_{\rm meas}}\otimes
                         T(J^\flat(\partial f),I).                  \tag{8}
$$
Here $\ell^4=0$ by Weights (3).
The plus sign on this coefficient
comes from $G_w=-b_4$.
In particular the two differences
of Curvature (3) have weights
$\ell^3$ and $\ell^3+\ell^4$ with
the same overall minus in (8). This
effect of the force error is included
in the total trace even if it is
not separately zero. On the actual
collar row a quantitative bound
before the limit follows from
Support (7), Matrix (1), Coefficients
(2) and WardLimits (5):
$$
 \begin{aligned}
 &\left\|\text{completed }Z_N b_4\right\|_{\rm TV}\\
 &\quad\le C_{q,t,d,I}\big(e^{-c y^{1/40}}+M^{-1/40}\big)
                +C_{d,I}\big(y^{-1/3}+\beta_N^{-1}y^{-1/3}\big).
 \end{aligned}                                                     \tag{9}
$$
Here $\beta_N$ is the bare inverse coupling
before the shift. Indeed the coefficient
of $J_N^\flat$ is bounded by the second
line of Support (7). The one of
$J_N^\sharp$ is bounded by the first
line there times a bounded multiplier.
The two completed current products
are bounded on the selected tail by
WardLimits §§4–5. Formula (9) applies
with the successive choices of those
sections.

For precision about contacts, (4)
represents the same five-vector (1)
through the displayed original
effective map. Its two physical
coefficient functions at nonzero
derivative order are **not** deleted
by (3). At coincidences the difference
between using the Ward operation and
the ordinary completion of a polynomial
with vector (1) must still be included.
With the same singleton and same
start on $I$, this difference is
obtained by subtracting the incident
terms of that polynomial from (4)
of WardLimits and its first-line
physical changes. Each term uses its
own incident derivatives and numerical
coefficients. The elementary inverse
is Near (5). The zero-reading change
between the singletons is (6) with the
same placement in WardLimits (3).
These comparisons do not assert the
limit (8) for an independently chosen
completion of a varying polynomial
field. The fixed physical field is
still WardLimits (8), (11), with
its original physical contacts.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
