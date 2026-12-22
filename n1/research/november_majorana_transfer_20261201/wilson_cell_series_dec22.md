# An analytic source estimate at fixed physical Wilson resolution

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at D02–D04 and E10. Li Botao, operator. OpenAI Codex
GPT-6 /root, 22 December 2026 UTC. [Task and base](wilson_cell_target_dec22.md).

## 1. Original fields and a local quadratic insertion

Keep either domain of [segments §1](wilson_cell_strips_dec22.md)
at **29489bffb6291477be6b7b74b1feadc89c6e4385**.
Take $b=3^j$, $a=1/(36b)$, $N=36b^2$ and $\beta=4\log N$.
The tree thus has **fixed positive physical side** $ab=1/36$.
Observe up to $N^{B_0}$ distinct terminal gauge products $W$ on
the original grid, with $B_0$ fixed. Use $\mathcal A_s$ of segments
§3, with $s\ge0$ fixed. Write $\mathcal I$ for their density with
insertions, in units of the signed $Z_1$. With no observations use
the scalar reading and absolute value. Use $O$ of [the readings
§1](wilson_spacetime_readings_dec22.md), blob
**1ebfc45c795f3c1142ad07182b254974df895fef**. This permits fixed
even products of local gauge singlets, with bounded degrees and
coefficients in unscaled links and gluinos. First hold their
positions fixed. The original bounded physical sums are then allowed.

Use the original fields (2) of [the raw hierarchy](wilson_raw_hierarchy_dec22.md)
at this common side $b$, in a fixed compact physical box. Attach
independent commuting color covectors $f_{u,\mu\nu}$ to the clovers
and independent odd covectors $\xi_u,\zeta_u$ to the equations and
gluinos. There is one variable per component at each fine site $u$.
The odd tags stand on the left, anticommute with the fields and
are ordered with $\xi$ first. Let $R_u$ be the adjoint transport to
the corner of the $b$-cell along the time-first ternary tree, with
the spin sign on fermion rows only. Denote the exponential of
$$
 \sum_{u\ {\rm sites}}\left[
      a^{3/2}\xi_u R_u (D_W(m)\lambda)(u)
          +a^{5/2}\zeta_u R_u\lambda(u)\right]
$$
with the original equation–equation correction by $\mathcal E$.
This is the positive equation quadratic counterterm of
[ordered contacts (3)](wilson_critical_products_dec21.md),
blob **a71f928510b93ca042d71b72a31e3ead6c82b118**. In ordered
field notation that prescription removes all and only the
equation–equation contractions.

Choose a ternary side $B$ dividing $b$, with
$$
                       \beta^3\le B\le a^{-1/5}.                    \tag{1}
$$
Each small cell with corner $z$ consists of the sites
$u\in z+[0,B)^4$. Write $R_{z,u}$ for the transport inside it.
For the original four-leaf $F_{\mu\nu}$ define
$$
 \begin{aligned}
 Y_z&=\frac{a^2}g
  \sum_{\substack{u\ {\rm sites\ in\ cell}\ z\\
                   \mu<\nu\ {\rm planes}}}
                    f_{u,\mu\nu} R_u F_{\mu\nu}(u),\\
 \mathcal Q_z&=\frac{a^4}{6g^2}
    \sum_{\substack{u,v\ {\rm sites\ in\ cell}\ z\\
                   \mu<\nu,\ \rho<\sigma\ {\rm planes}}}
    (f_{u,\mu\nu}\cdot f_{v,\rho\sigma})
    \left[R_{z,u} F_{\mu\nu}(u)\cdot R_{z,v} F_{\rho\sigma}(v)\right].
 \end{aligned}                                                      \tag{2}
$$
The dots use the inverse adjoint metric for the two covectors and
the adjoint metric for the two vectors, extended bilinearly.
The coefficients use the given normalization of the
[Wilson clover (4)](../stage30_20261124/wilson/ward/current_and_ward.md).
For $Y_z(R)$ insert $\operatorname{Ad}(R)$ just before each transport
in $Y_z$. Orthogonal projection in two adjoints and cancellation
of their common prefix give
$$
        \int Y_z(R)\,dR=0,\qquad
        \frac12\int Y_z(R)^2\,dR=\mathcal Q_z .
$$
The factor $1/6$ is $1/(2\cdot3)$. In particular $\mathcal Q_z$
is an actual gauge singlet supported inside the small cell plus
one layer of clover links. It is a polynomial of the retained fine
field. No gauge-field expectation was used to choose its coefficient.
Its physical range tends to zero uniformly in (1).

## 2. Simultaneous bound at all orders

Introduce a commuting variable $t_z$ on each small cell. Define
$\|\cdot\|$ on the series by summing $\mathcal A_s$ of each coefficient
in the ordinary powers of $f,t$ and ordered exterior monomials of
$\xi,\zeta$, with a fixed weight $R>0$ per $f,\xi,\zeta$ and
$\beta^{-5}$ per $t$. Finite-cutoff series are formed by expansion
at zero. In the mixed contact below $C^{-1}$ is the given inverse
charge matrix with the inverse adjoint metric. Products with
$\zeta_u$ mean contraction with its transposed list.
Put
$$
 \begin{aligned}
 H&=\mathcal I\!\left[O\,\mathcal E
      \exp\!\left(\sum_{z\ {\rm cells}}
              [Y_z-\mathcal Q_z+t_z\mathcal Q_z]\right)\right],\\
 H_0&=\mathcal I\!\left[O
      \exp\!\left(\sum_{z\ {\rm cells}}t_z\mathcal Q_z\right)\right],
 &E&=\exp\!\left(-a^4\sum_{u\ {\rm sites}}\xi_u C^{-1}\zeta_u^T\right).
 \end{aligned}                                                      \tag{3}
$$
Here the subscript on $H_0$ denotes the comparison series. The
polynomials $\mathcal Q_z$ in the two readings are always integrated
against the same underlying signed functional, including the original
$O$. They are not independently averaged. For any fixed $R,s,B_0$
and support, some $C_0,D,c>0$ give
$$
 \boxed{\begin{aligned}
 \|H_0\|&\le C_0,\\
 \|H-E H_0\|&\le C_0\left[
       a^{1/2}\beta^{9/2}
       + B^{-4}\beta^9 + a^2 B^8\beta^{3/2}
       + a^2 B^4\beta^D + N^D e^{-cB/\beta}\right].
 \end{aligned}}                                                     \tag{4}
$$
The bound tends to zero, even at $B=\beta^3$ if this is a ternary
side. For $B=3^{\lfloor j/6\rfloor}$ the error is at most
$C_0 a^{1/2}\beta^D$ on increasing $D$. The same estimates hold if
the $\mathcal I$ in $H_0$ is replaced by the original integrated
reading with **no** observed products, embedded as a constant
density in $W$. In particular at $t_z=0$ the resulting leading
term is just $E\langle O\rangle$.

[The cell decomposition](wilson_cell_rotation_dec22.md) and
[the sum over occupied cells](wilson_cell_count_dec22.md) prove
(4) below. The distinction between the two source radii matters.
The unmodified clover word is recovered **coefficientwise** at
$t_z=1$. Formula (4) does not bound the entire unsubtracted series
at that value. The comparison yields actual information about
those coefficients in [the contact calculation](wilson_cell_contact_dec22.md).

## 3. Eliminating every equation before the cell decomposition

At fixed gauge links apply ordered contacts (3) with the ordinary
rows followed by all the fermion slots of $O$. Since the transport
and sign are identical at two matching sites, the entire block
from an equation to ordinary tags is $-a^4 C^{-1}$ on that site and
zero elsewhere. Thus the common factor $E$ comes out **before**
integrating the links, with norm at most
$\exp(C_R a^4\,\#\{\text{sites in the box}\})\le C_R'$.
The minus sign corresponds to moving the second left tag past
the first field. The ordered field pair retains $+C^{-1}$.

To see the other assignments explicitly, give the fermions in
one monomial of $O$ their own auxiliary odd tags on the right of
the two tag lists, and extract their coefficient with the
original ordering sign. The mixed equation block gives the
additional exponential of the contractions against these auxiliary
tags, still with a minus for two left tags. Taking the coefficient
leaves at most the fixed number of slots of $O$ assigned to
equations. Each such assignment fixes an equation position at
that slot, consumes its gluino, and contributes one transported
color with weight $C_R a^{3/2}$. Unassigned slots of $O$ remain in
the full coherent product. The equation rule does not commute
two fermion fields to the same location and then discard a
contact. It holds for the full Berezin polynomial, even at zeros
of the fixed-field Pfaffian. All uses of the estimate after this
step can therefore treat the finitely many assigned positions
as fixed additional carriers. The term without any such assignment
has the full original $O$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
