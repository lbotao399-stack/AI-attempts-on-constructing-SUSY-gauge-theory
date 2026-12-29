# Individual contacts and the normalized current

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e32dbea65a30f50886f46bf3072b7adeb596136d).

## 1. Reading any marked product

Keep [Chain](chain.md) and the original orientations.
Use the following notation, first in the original current
units. Write $d_\infty>0$ for the successive limit of
$d_N=g\sqrt{a_N}Z_N/(h_Nt_N)$ of
[Compensation §1](../overlap_adjoint_20261205/overlap_equation_compensation_dec29.md),
$\kappa$ for its clover variance and
$c=2d_\infty\kappa$. Use the reflected coefficients
on the opposite output. Use the same fields, true common
gauge law and product $T$ as in [Marks](marks.md).
Order the elementary labels before the physical labels,
retaining the sign of that permutation. An odd physical
operation after an elementary word of parity $p$ has
the extra sign $(-1)^p$. Equivalently put its own odd
parameter on the left of the marked input and perform
the indicated whole-coefficient shuffle before taking
the parameter out. In a nonzero unvaried measured
coefficient $p=0$.

Here is an explicit way of forming the active measure
$\mathfrak p_{ij}$ from
[Tree §3](../overlap_adjoint_20261205/overlap_tree_compensation_dec29.md),
[Frames §1](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md)
and [Action §§1,4](../overlap_e12_individual_fermion_rays_20261229/action.md).

* Take clover $i$, ordinary $j$. Move $j$ to the front
  of the old odd list with its Koszul sign. Use the
  active spin row $f B_{\rho\sigma}C^{-1}$ against the
  given spin column with $B_{\rho\sigma}=\gamma_\rho
  \gamma_\sigma P_+$, the inverse color metric, actual
  weights, overlap of cells and spin transitions.
  No extra color divisor occurs. The active pair
  requires six-run data with agreement in directions
  $3,1,4$. Use the actual straight direction-2
  connector, including the identity at equality.
* Pair each remaining equation to a different remaining
  ordinary by the ordered mixed entry of
  [Table §1](../overlap_adjoint_20261205/overlap_joint_schedule_table_dec26.md).
  Pair remaining ordinary positions by the shared
  birth covariance, clovers by their passive entries.
  Use the connector table of Tree, also the ray and
  local-column rules of Action and
  [Local tangents](../overlap_adjoint_20261205/overlap_local_tangents_dec29.md).
  The odd pairs in field order use the negative of
  each ordered source entry with the indicated
  permutation to those pairs. This is the pairwise
  implementation of the single whole-coefficient
  conversion. Do not repeat that conversion.
* Sum complete assignments and use zero when none
  exist. Keep every transporter, occurrence, gauge
  reading and graph test on the same comparison law.
  Take the limits of the resulting $\mathfrak p_{ij,N}$
  as in [Bounds](bounds.md). This construction includes
  the full complement even if some of its separate
  means vanish.

For $M$ the marked elementary positions and $L_0$
the marked physical positions, put
$$
 \begin{aligned}
 P_H(M)&=\sum_{i,j}\mathbf1_{i\in M}\,\mathfrak p_{ij}\otimes T(I),
 &P_Y(M)&=\sum_{i,j}\mathbf1_{j\in M}\,\mathfrak p_{ij}\otimes T(I),\\
 P_J(L_0)&=(-1)^p\,\mathfrak m_K\otimes
                \sum_{A\cap L_0\ne\varnothing}J(A).
 \end{aligned}
$$
Use the differentiated joint test in each term.
The $J(A)$ include every field and scalar jet of
[Marks §1](marks.md), determined on the smaller
unmeasured inputs there. Thus they are specified by
the finite-coefficient limits, equivalently by the
invertible detector systems and then the vacuum.
There is no unknown multiplier to choose from a
Ward identity. With these conventions the limiting
operations are
$$
 \boxed{\begin{aligned}
      L(M,L_0)&=-c P_Y(M),\\
      G(M,L_0)&= c P_H(M)-P_J(L_0),\\
      R(M,L_0)&= c\big(P_Y(M)-P_H(M)\big)+P_J(L_0).
 \end{aligned}}                                                     \tag{1}
$$
A further mark on any of the indicated gauge averages
or the joint graph adds zero. In the last line $R$
uses the **positive** current derivative. At finite
cutoff its multipliers are $-1,-q_N$. The original
variation uses $+1,+1$ and its limit is $-R$.

Indeed by [Observations (1)–(3)](observations.md)
the elementary operations are $-2d_\infty D_{Y,M}$
and $-2d_\infty\kappa D_{H,M}$ in the unvaried
reading. The ordered pairing of the new clover in
$D_Y$ gives $+\kappa\mathfrak p_{ij}$ and the new
equation in $D_H$ gives $-\mathfrak p_{ij}$. For
the latter the odd derivation sign and motion of
the new equation to the front cancel. This proves
the elementary part with its individual signs. The
separate transport estimates and the removals of
earlier incidents in Observations precede this use
of the pairing formula. For the physical arguments
use (4)–(5) of Marks. In the finite definition add
the marked elementary operation, the joint gauge
operation where selected and the physical extraction
once each. These act on different factors of Chain
(3). Within a common source square or physical
block use the connected mark once, including on
coefficients produced by earlier subtractions.
Equation (1) follows by addition. The complementary
rectification $K_\alpha$ of
[Conditional (2)](conditional.md) has already been
used on the physical factor. Adding it again on the
elementary marks would change (1).

For example, on the two-argument plateau with
$H_i,Y_j$ and $P=\mathfrak p_{ij}$ of nonzero
reading, the marks have the following values in
the given convention.

| Mark | $L$ | $G$ | Positive derivative |
|---|---:|---:|---:|
| $i$ | $0$ | $cP$ | $-cP$ |
| $j$ | $-cP$ | $0$ | $cP$ |
| $i,j$ | $-cP$ | $cP$ | $0$ |

The separate nonzero first two readings are
consistent with the last line. If a physical list
is appended use its actual product on these terms.
For an additional physical mark use the **unvaried**
measured factor for $P_J$, zero in this odd example.
If a passive equation and ordinary are also present,
both the assignment of the passive equation and
the choice of active ordinary matter.

## 2. All marks and physical normalization

Marking every argument gives $P_H=P_Y$. By
Marks (3), the remaining term is exactly the
current insertion on the initial derivative, times
the measured reading, as in
[Measured (4)](../overlap_adjoint_20261205/overlap_gap_ward_measured_dec27.md).
There is no mixed polynomial and measured remainder
on the joint test. The proof on tensor sections
uses the same cutoff, sublists and signs. The
extension of Bounds (5) determines the distribution,
also on a coincidence set between the families.
A putative additional term supported on such a set
would vanish on all tensor tests and all joint graph
multipliers, hence vanish on the completed domain.
The finite unassigned term of Marks (6) is included
before this limit. Conditional (6) preserves all six
breaking terms in their exact ordered sum.

For a plateau in the physical positions use
[Ward (1)](../overlap_adjoint_20261205/overlap_full_action_ward_dec26.md).
More explicitly choose common coordinate $y_A$
with multiplicities $m_i$ and sum $m_A$, and use
$x_0-y_A$ as the additional relative coordinate.
The change of normal derivatives there is
$$
 \partial_{x_i}=d_i^A+\frac{m_i}{m_A}
                  \big((\partial_{x_0}+D_A)-\partial_{x_0}\big).
$$
Expand derivatives, retaining those on the common
argument in the field representative. A derivative
in $x_0-y_A$ at fixed incident positions acts on
the constant profile and gives zero. The surviving
coefficients are exactly the enclosing flux on
each incident block with top plus derivative order
$\le 4+\sum_{i\in A}(\Delta_i-4)+1/2$.
For a general profile keep all normal derivatives.
A separated detector outside the plateau reads
these same outputs. On the elementary positions
one still uses the first two terms of (1), with
the given plateau value inside the active pair.
They do not replace the enclosing flux by the
action of either pure input alone.

To state the physical units, write $a_{\rm tr}$
for the **positive translation coefficient** in
[Line (4)](../overlap_adjoint_20261205/overlap_physical_current_line_dec26.md).
This is unrelated to $a_N$. On the two indicated
scalars the difference of the two enclosing
reflected shells, against the inner current,
is $a_{\rm tr}\sum_\nu(\gamma_\nu C^{-1})_{\alpha
\dot\alpha}$ contracted with the corresponding
translation $(\partial_\nu B)(g)=-B(\partial_\nu g)$.
Take the original transported fields of Line (3)
and the phase convention of
[Modulus (1)–(3)](../overlap_adjoint_20261205/overlap_absolute_modulus_dec27.md).
Apply Line (5) to **every** entry of (1). In
particular multiply each row by $a_{\rm tr}^{-1/2}$
after the representative transfer and reflect with
the conjugate phase. The product of the two factors
turns $a_{\rm tr}$ into one on both scalars. The
nonzero separated detector there fixes this scale.
This is a test outside the marked collision and it
fixes the scale even when a particular row vanishes
on the chosen list. The mixed and equal-chirality
identities on whole words then use Measured §2
with this normalization.

The result specifies the two renormalized actions
in the chosen prescription. Its covariance and its
limitations are detailed in [Schemes](schemes.md).
