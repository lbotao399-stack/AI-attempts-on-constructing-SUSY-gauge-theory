# Matching the differentiated plaquette action to the continuum curvature force

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **3f68a075aa5dadeddbc50ca90ef3c5e46a4ee26c**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Window (1)–(6)](overlap_equation_window_dec27.md)
  **68bcb84064acff90227f226287d6f6ce0a05efb7**.
* [Contact (1)–(12)](overlap_equation_contacts_dec27.md)
  **6cedeb16068724934f00b64d74d5d7a1912d32c1**.
* [Bare Ward §§1–4](ward20_current_and_defect.md)
  **b329e53892664337843c780a5750c964309e57af**.
* [Rows (1)–(4), correction](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Support (6)–(7)](overlap_regulator_support_dec27.md)
  **23f311b25a13055655190bd1f424938a5f5b4290**.
* [Fields (1)–(5)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Columns (1)–(10)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Short (1)–(4)](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Breaking (1)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Supercurrent (4)–(11)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Basis (1)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.
* [Equations (7)–(14)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Output (1)–(5)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Graph (1)–(3)](overlap_variation_graph_dec27.md)
  **ae47b6bfaefde288240025c3576c762f8f9ab318**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (2)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Birth §§1–3](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Joint §§1–4](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Sewing (1)–(2)](overlap_joint_schedule_sewing_dec26.md)
  **599d8226d8e7f5990d673531c3631825515b9c8b**.
* [Volume (1)–(4)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.
* [Comparison (1)–(3)](overlap_joint_covariance_evaluation_dec27.md)
  **b05723c06ecd352845b0eed53e1d945ec387f16e**.


## 1. Geometric derivative and its physical field

Use the geometric connection in Products (1).
In the Hermitian basis $\sigma_i/2$ of
$SU(2)$, with $\sigma_i$ the Pauli matrices,
write $A_\mu=A_\mu^i\sigma_i/2$,
$\nabla_\mu=\partial_\mu-iA_\mu$ and
$[\nabla_\mu,\nabla_\nu]=-iF_{\mu\nu}$.
On adjoint fields use the commutator action.
The anti-Hermitian generators of Bare Ward
are $T_i=-i\sigma_i/2$. Thus the matrix
of the connection in the path expansion
is $-i A_\mu=A_\mu^i T_i$ and the
curvature matrix is $F_{\mu\nu}^i T_i$.
Use the adjoint metric
$-2\operatorname{tr}(T_i T_j)=\delta_{ij}$
for the dot and the Euclidean metric to
raise spacetime indices.

The force normalization follows by
differentiating on smooth germs. For a
compactly supported variation $\delta A$
and the geometric coupling $g$,
$$
 \begin{aligned}
 \delta F_{\mu\nu}
     &=\nabla_\mu\delta A_\nu-\nabla_\nu\delta A_\mu,\\
 \delta\!\left(\frac1{4g^2}\int
             F^{\mu\nu}\cdot F_{\mu\nu}\,d^4x\right)
     &=\frac1{g^2}\int
             F^{\mu\nu}\cdot\nabla_\mu\delta A_\nu\,d^4x\\
     &=-\frac1{g^2}\int
             (\nabla_\mu F^{\mu\nu})\cdot\delta A_\nu\,d^4x .
 \end{aligned}                                                     \tag{1}
$$
The commutator integration by parts uses
invariance of the color metric. The coefficient
in (1) agrees with $S_W/g^2$ in Bare Ward.
For mesh $a$ the degree-two term of the
logarithm of one positive plaquette is
$a^2 F_{\mu\nu}^i T_i$ for the fixed plane
$\mu,\nu$. The linear trace of its logarithm
is zero. Consequently the degree-four term
of $2(2-\operatorname{Tr}U_p)$ is
$a^4 F_{\mu\nu}\cdot F_{\mu\nu}/2$ in that
plane, before summing unordered planes.

Use the plus output, gluino $X$ of minus
chirality and the Clifford matrices of
Bare Ward. Contract the negative derivative
in (1), with its factor $g^2$ restored,
against $\gamma_\nu X$. Thus the continuum
polynomial in question is
$$
                 (\nabla_\mu F^{\mu\nu})\cdot\gamma_\nu X.         \tag{2}
$$
At a radial origin $A_\mu(0)=0$ and the
derivative of the commutator of two
potentials there is zero. The degree-one
part of the curvature is therefore precisely
the closed linear two-form $B$ of Fields
(1) from the quadratic potential
$x^\rho B_{\rho\mu}(x)/3$. Conversely every
such $B$ is obtained by that formula.
Thus (2) has just the one derivative of
this curvature on a constant spinor.
It has dimension $9/2$. No use is made
of the field equations.

Use $r=r_{9/2}$ of Products with mesh $a_r$,
link unit $t_r$ and slot unit $h_r$.
The physical vector $V$ of (2) at $r$ is
the third field reading of Supercurrent
(7) multiplied by $a_r^{-9/2}t_r h_r$,
by Products (1). Use the full formal
space of Short §1, including total
derivatives and the two profile readings.
The physical continuum insertion is
$O(V;f)$ on the spin test $f$ in that
space. Section 3 below also obtains
this distribution from shrinking loops
on the retained levels of the limiting
hierarchy. The comparison is to a
renormalized local polynomial. Neither
(1) nor (2) assumes a differentiable
connection drawn from the physical measure.

## 2. The two force stencils

At the microscopic level $N$, take $G$
in turn to be $G_W$ and $G_W+G_w$ of
Support §4. These are $\gamma_\nu X$
contracted with the Wilson force and with
the **entire** gauge-weight force, respectively,
in the units $1/(h_Nt_N)$. The link derivative
is the sum at the two adjacent links, with
the transported backward coefficient and
the factor $-1/2$ on $S_W$ of Bare Ward
(2)–(4). The latter equations define the
weighted insertion also at a zero of the
collar. The reference clover difference is
$O_3$ of Supercurrent (7). Rows §1 gives
the exact identities
$$
       O_3-G_W=b_{\rm force},\qquad
       O_3-(G_W+G_w)=b_{\rm force}+b_{\rm collar}.                 \tag{3}
$$
They hold on the entire original measure.

Here are the five leading readings at
identity. Denote the vector $(0,0;0,0,1)$
by the third coordinate vector $e_3$,
in the order of Basis §1. To see the sign
of the Wilson force, linearize around the
identity. On a face in the fixed ordered
plane $\mu,\nu$ the incidence of the
$\nu$-link is the forward $\mu$-difference
of its potential. Its transpose at the
link is the face value one step back
minus that at the link. The derivative
of the quadratic action on that plane
is the transpose applied to the curl,
by (1). Negating it gives the forward
face value minus the backward one. For
a linear curl the two face centers differ
by one $\mu$-step. Averaging the two
adjacent $\nu$-links leaves precisely
$\partial_\mu B_{\mu\nu}$ in that plane.
For constant curl it is zero. The same
test on the average of the four oriented
plaquettes in Bare Ward §2 gives the
curl at their common root, and its central
difference is exact on the linear test.
The field has no differentiated slot
on this test and the profile is read at
the root. A correction to the projected
slot on an affine test is constant and
pairs with the zero constant-curl force.

In particular $O_3,G_W$ have reading
$e_3$. For the full force the reading is
$\beta_N e_3/(\beta_N-2\kappa)$, where
$\kappa$ is the collar slope and the
Wilson inverse coupling is $\beta_N-2\kappa$.
Indeed the collar logarithm in Rows (4)
has linear coefficient $-\kappa$ in
$2-\operatorname{Tr}U_p$. Its remaining
part has zero first derivative in this
variable at zero. The exact ratio of its
linear force to the Wilson one is therefore
$2\kappa/(\beta_N-2\kappa)$. This is
the corrected Hessian in Rows. These
identities use only one link derivative
in the reading. Ordered path commutators
cannot enter the linear test. Off the
test the extra terms have not been
discarded.


## 3. A definition by shrinking loops

Use the **existing** readings of Columns
and the reference level of §1. At a
retained start $t<N$, in place of the
elementary clover in $O_3$ take the same
four based oriented loops each of side
two $t$-steps. Divide their clover by
four, the ratio of their areas. Take
the same unit central covariant difference,
with the same transports of $X$, weights
and Birth indicators. Use also the
ordinary side-one version. On the linear
potential test the sum round each loop
is the integral of the curl over its
square by Fields (1), (3). Averaging the
four squares and dividing by the area
returns the value at the root for every
affine curl. Thus the same calculation
as in §2 gives exactly $e_3$ for either
choice. The stencils are finite smooth
functions on a fixed number of links
with one slot. They obey the same raw
bounds as Fields (4) by the product rule,
with fixed additional path lengths.

Here is an explicit retained construction.
At $t$ replace only the right inverse
for $e_3$ in the weight-$9/2$ singleton
by this new stencil. Equivalently, add
to the old right inverse the difference
on $e_3$ times the projection onto this
coordinate. Use the entire output spin
multiplicity and its reflected partner.
This is equivariant by the decomposition
of Basis §1 and the proper signed symmetry
of both stencils. Extend by zero on an
invariant complement. The difference
has all readings through that weight
zero. Build the columns and ordered
inverse of Columns (4)–(7) for this
singleton and apply Products (3) to $V$.
All other singletons and the contact
bases in Products (4) on nonsingletons
can stay as before. Recompute the forcing
and every incident coefficient, including
the scalar, by Products. Use the same
microscopic correction of Translations
on every start as in Sewing §4. The
prescription depends only on the labels
present in a term. There is just one
distinguished force position here.

Let $\mathcal H_{s,t}$ be the output
measure at fixed level $s$ of this
retained product, with any other fixed
polynomial positions $I$, and let
$\mathcal H_{s,N}$ be the original one
for the continuum label at the microscopic
start. Retain the further draws to zero.
For sufficiently large $t>s$ above the
references, at fixed period $d$,
$$
 \boxed{\displaystyle
   \|\mathcal H_{s,t}-\mathcal H_{s,N}\|_{\rm TV}
        \le C_{s,d,I} M_{s,t-1}^{-1/20}|V|,
       \qquad M_{i,l}=a_i/a_l .}                                  \tag{4}
$$
Here and below the remaining vectors and
profiles are in bounded sets in the finite
norms of Limits. The bound works for all
vectors in the five-coordinate channel,
in the units of Short (3)–(4) for profile
coordinates at $r$.

We justify the change of stencil in (4).
The separate bounds at step $t\to t-1$
of Columns (5) use only the raw cost, the
readings and the order of the stencil at
the start. These are unchanged apart
from finite pre-ratio constants. Place
the added paths with their guards before
fixing the short radii and use the same
signed changes of tests as in Marks.
At $l<t-1$ both incoming columns have
the defining readings in Columns (4),
so the difference has zero readings on
the common chart. The downward bound
for the column difference and its scaled
matrix difference is the right side of
Columns (9),
$$
    C_j\big(L^{-1}\|\Delta D_{l+1}^{(w)}\|
        +L^{-9/10}\max_{w'<w}\|\Delta D_l^{(w')}\|\big)
$$
at weight $w$, index $j=J_{l+1}$ and
ratio $L=a_l/a_{l+1}$. This uses the
difference of the defining triangular
equations with exactly the same
unmarked transfer. At $t-1$ use the
two separate bounds. As in Columns
(8)–(10), the first term in units
$M_{l,t-1}^{-1/20}$ gains $L^{-19/20}$,
and the sum in the ordered inverse
telescoping costs at most the series
with terms $3^{-n/20}$ for positive
level differences $n$. These estimates
give Products (6) for the changed
singleton.

For a nonsingleton use the two separate
bounds at $t-1$ and the difference
of Products (4)–(5) below. In (7)
there the difference of a partition
product is the sum with just one
differenced factor, using the first
and second starts on its respective
sides. This factor carries the same
$M_{l+1,t-1}^{-1/20}$. The zero-reading
multiplier of the difference, in the
units of Products §3 with exponent
loss $\epsilon/2$, is at most
$C_j L^{-1+\epsilon/2+1/20}\le1/4$.
A difference of contact bases between
starts has the original Columns (9)
bound. The inverse recursion uses the
same geometric sum as in Products §3.
For the scalars the sum below $t-1$
uses Output (4) with $t-1$ in place
of $N$, and the remaining tail is bounded
by the sum of $CM_{0,l}^{-9/10}$ over
$l\ge t-1$. At $s$ the remaining site
counts are fixed. This proves the
density bound in Limits (1) and hence
(4) by the common probability draws.
Equation (4) concerns the history without
the additional measured graph. A joint
test uses the Fourier estimate of Limits §4.

For a nested limit one can first take
$N\to\infty$ with $t$ fixed. At $t$
the raw paths, masks and letters on
the left of the incoming ket are fixed
observations, by Birth. The finitely
many matrices and bare stencil coefficients
of the retained word are bounded at
fixed $t,d$ by Columns and Products.
The scalar coefficients are bounded at
fixed $t,d$ as well, by the fixed sum of
per-root costs of Products §§3–4 and
Translations (5). Take limits of these
coefficients on a common further diagonal
of the fixed $t,d$, lists and test orders,
using dense profiles and the uniform
bounds on slightly larger boxes for scalar
functionals. Limits §2 supplies the
incoming ket and history in variation,
including every retained position and the
ordered substitutions to $s$. Thus the
result at fixed $t$ uses the limiting
joint history. Its subsequent $t\to\infty$
limit is independent of all these further
choices by (4). This proves equality of
the two shrinking-loop constructions with
the continuum field (2), first at fixed
$d$ and then on the selected periods.
It concerns local curvature composites,
with their inverse matrices and contacts.
Taking the logarithm of a limiting
unrenormalized macroscopic Wilson loop
is not part of this construction.


## 4. Physical insertion made out of the actual derivative

Return to the original Columns prescription
at $N$. In the following formulas write
$\mathcal D_N$ and $\mathcal L_{N,r}$ for
**its** column and ordered inverse. Use
the mesh units of Equations §3 on profile
derivatives. This is the stated fixed
conversion at $r$. In particular the
two other differentiated field stencils
need not be literal differences of whole
currents. No equality between effective
vectors computed with different right
inverses is required.

Apply the one-label recursion in Equations
(7)–(9) through $r$ to $G$ of §2 and
denote the vector at the bare end by
$\mathsf w(G)$. In the subspace of Basis
§1 the only possible readings are the
five just used. Write $\mathsf w(G)_3$
for its $x_3$ coordinate. The bare
reading in §2 and Equations (10) give
$$
       |\mathsf w(G)|\le C,\qquad
       |\mathsf w(G)_3|\ge1/2                                     \tag{5}
$$
eventually. Indeed the proof of Equations
(8) only needs a single admissible raw
label and contraction after subtracting
the column of its readings. The Wilson
row is finite. For the full row use
Breaking, Lemma 1 and Support §4 on
the differentiated face. These hypotheses
hold also at coincidences because the
force occurs only once. On subtracting
the column at the initial level, the
difference from it propagates with the
zero-reading multiplier $C_j L^{-3/2}$
after each reading has been removed,
including the $L^4$ children. Its
regenerated readings lifted back have
the product bound of Equations (10).
The argument uses no derivative of a
conditional vacuum logarithm.

Write $c=a_r^4\mathcal L_{N,r}V$, the
original microscopic coefficients of the
physical insertion, and $c_3$ for their
third field coordinate. Use the following
stencil in place of $\mathcal D_N[c]$,
$$
 \boxed{\displaystyle
   \frac{c_3}{\mathsf w(G)_3}\,G+
      \mathcal D_N\!\left[c-\frac{c_3}{\mathsf w(G)_3}
                                       \mathsf w(G)\right].}      \tag{6}
$$
There is exactly zero third coordinate in
the second term. The other two field and
two derivative-profile entries are the
mixing coefficients. Thus this is a
construction by the action derivative
and the other four directions. The
map from $c$ to these coefficients is
invertible since (5) holds. It uses
no gauge or fermion test external to
the insertion. In particular (6) also
defines the simultaneous conversion on
the whole spinor multiplicity, before
imposing any field equation.

Use the same physical product on the
complementary positions. Add the contact
terms of the original field and those of
the difference of (6) from that field
by Breaking (14), (17), with the numerical
terms of Output §2. This fixes the
coefficients on each incident set.
For the resulting measure at fixed $s,d$
the error from $\mathcal H_{s,N}$ of
§3 is bounded by
$$
                      C_{s,d,I} M_{0,N}^{-1/20}|V|.               \tag{7}
$$
To see this, the raw difference is exactly
$$
           \frac{c_3}{\mathsf w(G)_3}
                \big(G-\mathcal D_N[\mathsf w(G)]\big).
$$
Its scalar vanishes by oddness. By (5),
Columns (8) and Equations (11), at $l\ge r$
its array has bound for each small $\epsilon>0$
$$
 \begin{aligned}
    C_\epsilon |V| M_{0,N}^{1/2+2\epsilon} M_{l,N}^{-3/2}
       &=C_\epsilon |V| M_{0,l}^{1/2+2\epsilon}
                                  M_{l,N}^{-1+2\epsilon}\\
       &\le C_\epsilon |V| M_{0,l}^{1/2+2\epsilon}
                                  M_{l,N}^{-1/20}.
 \end{aligned}                                                     \tag{8}
$$
There are only finitely many steps
below $r$. This is exactly the input
of Output (3)–(4) with total weight
$9/2$. It pays for all coincidences
with the other positions by the
distinguished-block recursion and
summation there. This proves (7) prior
to pairing with any output test. For
the shared graph use Support §3 on
the original derivative and Graph
on each physical stencil. The graph
error is smaller than any fixed power
of the spacing for these polynomial
coefficient costs. The result includes
all ranks, the original growing support
and the same fitted law for all terms.

By (4), (7) either choice of the actual
derivative gives the distribution (2)
on the polynomial functional, including
its stated extension to simultaneous
coincidences. This also gives its
comparison with the retained loops
by a sum of the two displayed errors.
The limit on ordinary polynomials does
not require a joint limit of the entries
of $c$ at $N$.

## 5. Comparison in current units before taking limits

For $G$ in §2 and also $O_3$ use the
physical current scale $Z_N$ of Contact
and the **same** linear rule for
$\mathsf w(G)$. Put
$$
           V_N(G)=a_r^{-4}\mathcal L_{N,r}^{-1}
                                             Z_N\mathsf w(G).      \tag{9}
$$
This is a vector of physical coefficients
in the original continuum field basis.
For any $\epsilon>0$,
$$
                    |V_N(G)|\le C_\epsilon M_{0,N}^{\epsilon}.     \tag{10}
$$
Indeed on this channel every coordinate
has total weight $9/2$. At each step the
forward matrix with child sum in mesh
units costs at most $C_j L^{-1/2}$
by Columns (5)–(6) or Equations (7)
and the single-label proof there.
Use the **forward** map here. The
factors $C_j$ over the interval cost
$C_\eta M_{0,N}^\eta$ for each $\eta>0$
by Breaking (1). The extra $Z_N$ costs
$C_\eta M_{0,N}^{1/2+\eta}$ by Breaking
(12). Use $\eta=\epsilon/2$ and (5).
The same proof of (5) covers $O_3$.

Take the original product with field (9)
and add the completed remainder
$Z_N(G-\mathcal D_N[\mathsf w(G)])$
as in (7). This gives exactly the
starting singleton $Z_N G$. Denote
this completion by $\mathcal B_N^P(Z_N G)$.
By (8) with $Z_N$ instead of the
coefficient there, its difference from
the product on (9) costs at most
$C_{s,d,I} M_{0,N}^{-1/20}$. Use the
retained start $t=N-m_*$ of Window (1)
for (9), with the same unmarked history
and the other positions all at this
retained start as in (4). Then
$$
 \boxed{\displaystyle
 \left\|\mathcal B_N^P(Z_N G)-
         \mathcal H_{s,t}\big(V_N(G),I\big)\right\|_{\rm TV}
              \le C_{s,d,I} M_{0,N}^{-1/40}.}                     \tag{11}
$$
Here (11) uses the centered history,
without the additional measured graph.
Indeed $M_{s,t-1}=M_{0,t}/(M_{0,s} L_t)$,
$M_{0,t}\ge M_{0,N}^{2/3}$ and
$L_t^{1/20}\le C_\epsilon M_{0,N}^{\epsilon}$
by delay. The cost from (4) is bounded
by $C_{s,d,I,\epsilon} M_{0,N}^{-1/30+2\epsilon}$.
Take $\epsilon=1/300$. This uses a
**simultaneous** estimate. Multiplying
the nested limit in §3 by a varying
vector without (4) would not justify
(11).

The two completions in (11) and Contact
use the very same $T_N$ on polynomial
lists. To express the difference in
Contact's prescription apply (11)
linearly to (3) and add exactly the
following change for each relevant $i$
on the right of (3),
$$
 \begin{aligned}
 &C_N(Z_N b_i)-C_N^P(Z_N b_i)\\
 &\quad -\frac{e_N^i}{q_N}
    \left[ Z_N\omega_{d,N}(\delta_{\mathcal E_1(f)}U)
                     + C_N(Z_N\mathcal E_1)\right].               \tag{12}
 \end{aligned}
$$
Here $C_N^P$ is the incident part of
$\mathcal B_N^P$ and $C_N$ that of
Contact §2. Use (3) itself to form
$C_N^P$ by subtraction in the same
order. The two terms involving $C_N$
in (12) are given together by Contact
(7), with no gauge completion needed.
The microscopic singleton cancels
identically between the two prescriptions.
Equation (12) is an explicit contact
change, including the measured endpoint
in Contact (3). Its use retains (11)
with the indicated change added to the
retained expression. The signed limits
are consequently Contact (10) for the
Wilson difference and zero for the extra
collar difference $-G_w$, with the
respective trace weights of that equation.
This last assertion uses Contact, not
convergence of the vectors (9) separately.


## 6. Additional measured sources

For the **fixed** continuum vector in
§1 one can include the exterior list of
Joint in its specified prescription.
At each fixed $t$ a side-two clover
reads finitely many retained links and
one slot before the ordinary ordered
substitution. Every incident term of
the retained construction of §3 has
finite stencil coefficients at fixed
$t,d$, uniformly in $N$ there. Thus
the first estimate of Sewing (2)
applies just as to the original retained
products. In detail the new terms
at fixed $t$ are a finite expansion
on the same level-$t$ gauge arguments
and ordered letters, with bounded
multipliers and the original birth
indicators. The proof of Sewing
applies its variation estimate before
these tests and uses the same incidence
operations for every new letter.
Their finite costs enter $C_{b,d,s,t}$
for the fixed number $b$ of labels.
For the second step apply (4) and
(7) to the unobserved polynomial
marginal. With the discrete measured
factor of Sewing (2) one therefore
has a comparison to that factor times
the microscopic product of (6), of cost
$$
 C_{b,d,s,t} x_N^{-1/60}
   +C_{b,d,s,I}\big(M_{s,t-1}^{-1/20}+M_{0,N}^{-1/20}\big) .      \tag{13}
$$
The measured factor is bounded in the
norm of Joint for the fixed labels by
its elementary estimates. The product
here is of coefficient measures, with
the original permutation, one denominator
in the marked marginal and no change of
the shared draws. For joint profiles
use Comparison (3). Include the two
fixed stencil choices and their finitely
many test costs at each stage in Joint
§2. This gives (2) also in that hierarchy
by taking $t$ on its slow diagonal, then
the selected period limit by Volume.

In (13) the **joint** experiment has
the loop product at the retained start,
and the **polynomial marginal** on the
comparison side has the action derivative
at the microscopic start. This does not
bound a product with an additional
elementary row multiplied directly into
the original action derivative at $N$.
Nor is the slow diagonal in (13) the
choice of $t$ in (11).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
