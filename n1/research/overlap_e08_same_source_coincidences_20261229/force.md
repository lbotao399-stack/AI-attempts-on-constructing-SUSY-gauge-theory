# Actual action derivative, direct column and two clovers

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E08.2 and E07.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

## 1. Two uses of curvature

Use the force convention of
[Curvature (1)–(3)](../overlap_adjoint_20261205/overlap_equation_curvature_dec27.md)
and [WForce §§1–2](../overlap_adjoint_20261205/overlap_local_ward_force_dec28.md)
with the orientation and units of
[Test](test.md). Write $G_W,G_w$ for
the Wilson and collar contributions,
the latter always taken with its
weight. Write $O_3$ for the original
curl stencil of Curvature. In the order
total, Wilson, curl we have
$$
 \begin{aligned}
     G_W+G_w &= b_6+\mathcal E_2,\\
     G_W &= b_6+\mathcal E_2+b_4,\\
     O_3 &= b_6+\mathcal E_2+b_4+b_3 .                             \tag{1}
 \end{aligned}
$$
Use the full gauge equation. In particular
the cubic and one-slot terms cancel in
the first line even on a direct hit, by
the exterior identities of WForce,
before estimating. This includes the
products in which a second force
visits the same face. The prescription
for (1) in current units is the indicated
linear combination multiplied by $Z_N$.
It uses the **same** rows as the complete
breaking, on the same measured assignment.

There is also a fixed physical vector $V$
of weight $9/2$. In the convention
$\nabla=\partial-iA$,
$[\nabla_\mu,\nabla_\nu]=-iF_{\mu\nu}$
the intended geometric vector for the
force represents
$$
                 (\nabla_\mu F^{\mu\nu})\cdot\gamma_\nu X .
$$
This sign is the negative action derivative
in Curvature (1) with its squared coupling
restored. It uses the physical lift,
including all four other mixing directions.
The assertion on $V$ below does not
multiply this physical limit by $Z_N$.

## 2. One estimate for the changing stencils

Use the bare-end vector $\mathsf w(D)$ of
[FieldEq (7)–(11)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
in the **original** five columns
$\mathcal D_N$. Here $D$ is any of
the three left sides of (1), or either
clover $H$ of Curvature §3 at $N$.
For both clovers keep the same unit
central covariant difference, and
divide the two-spacing loop by four
before taking it. Use the exact placement
and birth rules there. For the two
clovers the reading is $e_3$ by the
affine-curl test. WForce §2 and Curvature
(5) give
$$
   |\mathsf w(D)|\le C,\qquad
             |\mathsf w(D)_3|\ge1/2
$$
eventually, with the bare coordinate
numbered as in those notes.

Let $\alpha_N$ cost at most
$C_\epsilon M^{1/2+\epsilon}$
for each $\epsilon>0$. Set
$$
       Q_N(D;\alpha)=
        \alpha_N\big(D-\mathcal D_N[\mathsf w(D)]\big).           \tag{2}
$$
Keep this as one rooted difference,
with its full source units. Include
all such differences in the extended
basis of [Rough §1](rough.md). We
verify the two hypotheses there.

* For the joint startup use
  [Startup §§2–4](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
  Terms of (1) are its actual rows
  without their current multipliers.
  For each clover instead, the support
  has a fixed enlargement and each
  link factor is a matrix entry of a
  bounded number of unitary matrices.
  Each prescribed variation on it
  has at most that fixed number of
  alternatives. In the smooth chart
  the derivatives of any required
  fixed order have that same fixed
  stencil with constants depending on
  the order. Thus the estimates for
  the short field terms there apply,
  with powers of $y$ absorbed by an
  arbitrarily small exponent. Use
  the usual bare column estimate for
  the subtraction. At a collar face
  use Startup (2) with **all** its
  visits and just one face weight.
* The singleton number is zero. At
  any $l$ at or above the reference,
  the per-root bound of FieldEq (11),
  with Curvature §§2,4 and WForce
  (6)–(7), gives
  $$
        C_\epsilon M^{1/2+2\epsilon} H_l^{-3/2}
       = C_\epsilon m_l^{1/2+2\epsilon}H_l^{-1+2\epsilon}.
  $$
  This gives Rough (1) by taking a
  smaller $\epsilon$. At the finitely
  many lower levels use the fixed
  maps. The factor $M^\epsilon$ in
  FieldEq is used here **before**
  weakening the power of $H_l$.

If at least one input is (2), for
every fixed list including further
such inputs, we obtain at fixed $q,t,d$
$$
   \boxed{\displaystyle
        \sum_\lambda\|U_\lambda\|_{\rm TV}
                   \le C e^{-c y^{1/40}} .}                         \tag{3}
$$
Indeed apply Rough (2) followed by
[Measurements (2)](measurements.md)
and [Clover §2](clover.md), using the
polynomial absolute envelope of the
discrete comparison coefficients on
$H_t^{-1/20}$. This proof works before
the signed summation over measured
fermions. Without small gauge averages
it gives $C M^{-1/20+\epsilon}$.
Use the same statement after the
change in [Transport](transport.md),
by putting $S_N=c_N=0$ on (2).
Then (3) of Transport has no occurrence
of its parameter, so the selected
difference remains in the microscopic
product in every term. The bounded
operations there preserve (3).

## 3. Same-cutoff replacements

For any $G$ on the left of (1), use
the raw $Z_N G$ by (1). For the
alternative stencils use the same
row minus $Q_N(G;Z)$, or the same row
minus $Q_N(G;Z)$ plus
$Q_N(H;Z\mathsf w(G)_3/\mathsf w(H)_3)$.
The scale bound follows from
[Break (12)](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md).
By (2) these are literally
$$
 \begin{aligned}
    &Z_N\mathcal D_N[\mathsf w(G)],\\
    &Z_N\left\{\frac{\mathsf w(G)_3}{\mathsf w(H)_3}H
             +\mathcal D_N
              \left[\mathsf w(G)-
                    \frac{\mathsf w(G)_3}{\mathsf w(H)_3}
                               \mathsf w(H)\right]\right\}.        \tag{4}
 \end{aligned}
$$
In the second line the bracket has
zero third coordinate. Both have
the original bare-end vector because
$\mathsf w(\mathcal D_N[u])=u$.
Use the original mesh convention in
the profile directions of $\mathcal D_N$,
including their full input multipliers.
These derivatives are separate from
the comparison current difference.
Each replacement has error (3).
Telescoping proves the same estimate
for *any* subset of a fixed number
of these occurrences, including
coincident occurrences and different
choices of $H$.

This specifies the completion of (4)
on **every** sublist by actual row
contacts and the rooted differences
(2). In particular the singleton
representative uses exactly
$a_r^{-4}\mathcal L_{N,r}^{-1}Z_N\mathsf w(G)$
in the notation of WForce (1).
There is no need to take a limit
of this vector. We do not identify
the induced higher contacts on (4)
with a separate fit performed on
that moving vector.

For a fixed physical $V$ put
$c=a_r^4\mathcal L_{N,r}V$. Use
the physical field plus
$Q_N(D;c_3/\mathsf w(D)_3)$, namely
$$
   \frac{c_3}{\mathsf w(D)_3}D+
   \mathcal D_N\left[c-\frac{c_3}{\mathsf w(D)_3}
                               \mathsf w(D)\right].               \tag{5}
$$
The needed bound on $c$ is FieldEq (7).
This time the comparison is to the
**fixed** physical field. For its
current transfer use $S_N$ equal
to the physical field and $c_N=0$
on this occurrence. Equivalently use
(2) with zero comparison as above.
Thus (5) has the same physical limit
for either action derivative or
either shrinking loop, also in
all these products. Curvature (4)
identifies the geometric vector by
the shrinking-loop construction.
The output is in its original
physical units.

## 4. Signs of the moving force

Let $E$ consist respectively of
$\{6\},\{6,4\},\{6,4,3\}$.
Under [Test](test.md) use the finite
direction
$$
           \sum_{i\in E}P_i+
             \frac{1+\sum_{i\in E}e_N^i}{q_N}\,\xi_N
$$
from Transport (1). Its physical
limit is
$J(\partial f)-\sum_{i\in E}\ell^i
J^\flat(\partial f)$.
Under Transport (4) use instead
$\sum_{i\in E}P_i$, with physical
limit $-\sum_{i\in E}\ell^i
J^\flat(\partial f)$, as in WForce (8).
Here these are the indicated slots
in the **completed** product with
the common measured factor. Use
$G_w=-b_4$ and $\ell^4=0$ from
[Weights (3)](../overlap_adjoint_20261205/overlap_regulator_weights_dec27.md).
Subtracting any two lines of (1)
cancels the extra limiting $J$ of
the first convention. Neither
convention permits discarding the
trace of part three on the strength
of its bare curvature error.
