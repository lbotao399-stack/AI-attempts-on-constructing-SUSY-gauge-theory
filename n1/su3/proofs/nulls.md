# Interacting equation space and its contact prescription

OpenAI Codex, 2027-01-01. We apply
[the effective-vector construction §§3–4](../../research/overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
to [deletions](deletions.md) and
[the full enlarged space](short.md). The profiles, signs and
numerical corrections are those of extension and jetlimits.
The microscopic identities here are on the physical and
centered auxiliary marginal. We specify separately where the
measured factor is used.

## 1. Effective vectors of the rows

At $s\ge r=r_{\bar w}$ use units $a_s$ for derivatives on
a single profile. Write $B_s=\operatorname{diag} b_s^{-2|\gamma|}$,
$D_s=\mathcal D_s B_s$, $L_{s,i}^*=B_s^{-1}\mathcal L_{s,i}B_i$
(the star here denotes a change of units). These arrays use
one root and its microscopic descendants. Each argument
of the profile is within $C a_s$ of the center, including
a fixed number of microscopic translates. An extended kernel
chain in deletions §3 does not move the root. In jetmaps §1
the monomial at the parent becomes
$(\ell+\delta)^\alpha/(L^{|\alpha|}\alpha!)$ at a child
with $|\delta|\le 2L$ for the step ratio $L$. Thus the
proof of jetmaps (1)–(5) applies with $1/L$ as the change
of profile unit. In particular the bound on the inverse
per step is $C_j L^{\bar w-4}$ without a factor depending
on $b_s$, and
$\mathcal T_sD_{s+1}v=D_s(L_{s+1,s}^*)^{-1}v$ after
the sum over the children. Measured against the larger
units $\rho_s$ the same functional norms only decrease.

Write $\mathcal P_s$ for the readings in these units. For
each single row $R$ of deletions §2, set
\[
 c=(\mathcal P_N D_N)^{-1}\mathcal P_N R,\quad Q_N=R-D_Nc,\quad
 z_s=(\mathcal P_s D_s)^{-1}\mathcal P_s\mathcal T_sQ_{s+1},
 \quad Q_s=\mathcal T_s Q_{s+1}-D_sz_s.
\]
On every entry include the full charge and profile coordinates.
With $m_s=M_{0,s}$ and $j=J_i$ when stepping from $i$,
jetmaps (1) gives
\[
 |Q_s|+|z_s|\le C_{J_N}\prod_{i=s+1}^N
                       C_{J_i}L_i^{-(\bar w-3)}.                   \tag{1}
\]
Omit $z_N$. This uses the $L_i^4$ child count. Increase
the pre-ratio conditions of protocol §1 by
$L(j)\ge(4C_j)^{1000j}$ for the constants and products here
for every upper weight through $j$. Define
\[
 w=c+\sum_{r\le i<N}L^*_{N,i} z_i,\qquad
 r_s'=\sum_{r\le i<s}L^*_{s,i}z_i.
\]
The first sum is bounded by
$C_{J_N}\sum_{i<N}\prod_{l=i+1}^N C_{J_l}^2/L_l
\le L(J_N)^{-9/10}$. The transported row minus $D_Nw$
has nonscalar array $Q_s-D_sr_s'$ by telescoping. For
every $0<\eta<1/10$ this has norm
\[
                   \le C_\eta m_N^\eta M_{s,N}^{-(\bar w-3)}.       \tag{2}
\]
Indeed each product of constants in (1) or the inverse
costs at most $C_\epsilon M^\epsilon$ on its interval, and
the two endpoint costs fit $C_\epsilon m_N^\epsilon$.
Use $\epsilon<\eta/5$ and sum $M_{i,s}^{-1+2\epsilon}$.

Let $w_i$ come from a basis in deletions §4. The span still
has the same dimension $\nu=\dim\mathcal N^0$, with a uniform
lower singular value. In the original reference coordinates put
\[
 \mathcal N_{d,N}=\mathcal L_{N,r}^{-1} B_N
                  \operatorname{span}\{w_i\}.                      \tag{3}
\]
For $V$ there write $B_N^{-1}\mathcal L_{N,r}V=\sum\alpha_iw_i$.
Then $|\alpha|\le C_\eta m_N^{\bar w-4+\eta}|V|$ since $B_r$
is fixed. Put $R^V=a_r^4\sum\alpha_iR_i$ and
$G^V=R^V-a_r^4D_N\sum\alpha_iw_i$. By (2),
\[
 |G_s^V|\le C_\epsilon |V| m_s^{\bar w-4+\epsilon}\omega_s,\qquad
                 \omega_s=M_{s,N}^{-1/20},                         \tag{4}
\]
using $2\eta\le\epsilon\le1/10$. The stronger power before
relaxation is $M_{s,N}^{-1+2\eta}$. The finitely many
steps below $r$ only change constants. The same conclusion
applies to a single row after subtracting its own effective
vector with any coefficient of size
$C_\eta m_N^{\bar w-4+\eta}$ for every $\eta>0$. It does
not require using a row whose leading term is zero as a
basis element.

## 2. A spectator and a small array

Take $Y$ a word of finite polynomial lists at $N$, with
all their collisions, and finitely many observations on
fixed auxiliary levels with bounded Borel coefficients.
For distances to $f$ use all retained arguments and margins
of jetplanes, with every periodic image. If this distance
is $\delta>0$ then
\[
                |\omega(R_i(f)Y)|\le C_{d,Y,f}a_N^{-C}
                                               e^{-c\delta/a_N}.    \tag{5}
\]
To prove it integrate out unused conditional draws before
varying the original links. The buffer at $l$ covers that
at $l+1$ since $8L_{l+1}b_l-b_l\ge8b_{l+1}+2$. Keep
joint draws for overlapping reads. Thus all microscopic
arguments stay at least $\delta/2$ away for large $N$.
The one-norm of a retained normalized row at $l$ costs
at most $\sqrt{32}(d/a_N)^2 M_{l,N}^{-1/2}
\exp(\sum_{u=l}^{N-1}|z_u^{\rm wave}|/2)$ by Cauchy–Schwarz
and the contraction of each averaged transport. This is
polynomial in $1/a_N$ since $M_{l,N}\ge3^{N-l}$ and waves
are bounded. All physical stencils and their coefficients
have polynomial cost by extension (2) and orderstep (1).
Even before cancellation the scalar sum costs at most
$C\sum_{l=0}^N(d/a_l)^4m_l^C$ by the local Taylor bound.
The translation correction preserves a polynomial bound.
The partition count and word degrees are fixed.

The derivative of $Y$ in the varied links is therefore zero.
In each remaining term of deletions (3) a chain must reach
a deleted letter in $Y$, at cost $Ce^{-c\delta/a_N}$
in absolute sum by deletions §3. For absolute integration
of the remaining microscopic slots use retained (2) with
level zero, all lengths zero and no events. The packing
constant can be the fixed number of slots. Pair the output
with the unit bra. Its cost is polynomial, including after
the vacuum division. This proves (5), also for a charge
component. No bound uniform in $d$ is used at this step.

For one insertion with bound (4), subtract all its extracted
scalars, writing $G^{\rm ren}=G-\mathsf s^0(G)$ as for a
singleton in extension §3. Beside $Y$ at a distance,
\[
       |\omega(G^{\rm ren}(f)Y)|\le C_{d,Y,f}|V|a_N^{1/20}.          \tag{6}
\]
Here and below the factor $|V|$ means a uniform bound on
the normalized input. More generally let $O_i$ be additional
polynomial labels, of any fixed weights and with a joint
smooth test, separated from $Y$ and allowed to meet $f$.
There are contact coefficients $c^{G}_N(J)$ for nonempty
subsets of these labels such that (6) holds on replacing
$G^{\rm ren}Y$ by
\[
 G^{\rm ren} T_N(O)Y+
 \sum_{\varnothing\ne J}\pm c_N^G(J)T_N(O_{J^c})Y .                \tag{7}
\]
The signs move the indicated ordered subset to the front
after the distinguished argument. Each coefficient consists
of a number and starting stencils on the common diagonal
of $f,O_J$, of weight $w'$ and total profile order $l$
with $w'+l\le w_J=\bar w+\sum_{i\in J}(\Delta_i-4)$.
A number has weight zero.

Indeed run extension (1) with (4) as the singleton. Use
ordinary scalar subtractions first. Every incident
partition contains exactly one part with the mark. In
extension §2 the extra factor costs $\omega_{s+1}/\omega_s
=L^{1/20}$ in forcing and is absorbed by local costs there.
The homogeneous projection in the weighted units costs
$C_j L^{-1+1/20+\epsilon}\le1/4$. The upward sum uses
$\omega_i\le\omega_s$ for $i\le s$. Thus (2) of that proof
gains $\omega_s$ on every marked subset. Cross-group terms
use the same cover traversal of extension §4 with this
gain. The bare diagonal and the negative local scalar
terms give $c_N^G(J)$. The remaining scalar sum is bounded
by $C\sum_s m_s^{-9/10}\omega_s\le C'm_N^{-1/20}$.
At a fixed level above all auxiliary observations the
density in jetlimits (1) therefore gains $\omega_s$ on
each partition. Integrate the remaining fixed steps at
this $d$ to prove (7). In (7) take $T_N$ with the corrected
scalar exponent of jetlimits §5. To see this, first take
the coefficient on any subset $K$ of the ordinary labels
of the exponential of that correction, leaving the
uncorrected product on the rest. Apply the estimate and
regroup at fixed $J$ over $K\subset J^c$. The coefficient
is bounded in fixed higher test norms by jetlimits §5,
including derivatives in the other arguments. The signs
agree by associativity of the exterior source product.
This also proves the assertion on joint tests by the
smooth tensor expansion of whole §3.

## 3. Equality of dimensions

Write $\mathsf d_V$ for the corrected scalar increment of
jetlimits §5 at the single label. In the original word,
\[
 O_N(V;f)=R^V(f)-(G^V)^{\rm ren}(f)-\mathsf s(R^V(f)),\qquad
               \mathsf s(R^V)=\mathsf s^0(R^V)-\mathsf d_V .
\]
Since $\omega(R^V)=0$ exactly, (6) implies
$-\mathsf s(R^V)=\omega(O_N(V;f))+O_{d,f}(a_N^{1/20}|V|)$.
For even fields this number need not tend to zero.
It follows from (5),(6) that any limit of bounded vectors
in (3) is null in the connected separated tests. First
take a limit point of the planes at each fixed side, then
a limit point as the sides grow. The bounded linear
dependence of all evaluations on the finite coefficient
space at each limit follows from jetlimits and whole.
Every such plane has dimension $\nu$ and is contained
in $\mathcal N$ of short_rank. By (1) there equality
holds. Thus every iterated limit plane is the same and
\[
             \dim\mathcal N=\nu,\qquad
   E_q^{-1} B_q^{-1}\mathcal L_{q,r}\mathcal N\longrightarrow
                       \mathcal N^0
\]
on interior levels, by the inclusion of all limit planes
in short_rank §1. The field acts as its mean also beside
colliding spectators at a distance as in §2. For measured
spectators at a distance first take the joint limit of
whole, then integrate this identity for each fixed measured
array against the finite measured coefficients there,
keeping the corresponding auxiliary arguments in $Y$.

The physical complement of descendants §1 spans the
same quotient after small-scale normalization. Indeed
the lowest constituent parts of the total derivative
image $I$ span the free derivative image $I^0$ by the
graded cycle lifting in that section. In particular
their dimensions agree. In the inner product there,
different constituent counts are orthogonal. A nonzero
$u\in I^0\cap I^\perp$ would have a lowest part $u_b$.
Lift it to $u_b+h\in I$ with strictly higher parts, then
subtract lifts of the projections of successive parts
of $h$ onto $I^0$. The resulting inner product with
$u$ equals $\|u_b\|^2$, a contradiction. Thus the same
complement works for free total derivatives. Induction
with freejets (1) shows that its profile descendants
plus $\mathcal N^0$ span the enlarged space. Spanning
persists under small perturbations of that plane, so
the preceding convergence proves the assertion after
the invertible change of normalization in short §1.
This gives the on-shell dimensions of freejets §2 in
the interacting connected quotient.

## 4. Coincidences in the polynomial marginal

For bounded $V_N$ in (3), take $\delta^{V_N}$ to be
the combination in §1 of deletions (3), with the profile,
normalization and charge projections of the rows. Write
$c^{(1)}_N(J)$ for the exponent coefficient containing the
distinguished label and exactly $J$ of the others, including
its translation correction. With $Y$ separated as in §2,
and the external tests implicit,
\[
 \begin{split}
 \omega(T_N(V_N,O)Y)={}&\omega((\delta^{V_N}T_N(O))Y)
           +\omega(O_N(V_N))\omega(T_N(O)Y)\\
 &+\sum_{J\ne\varnothing}\pm\omega\big((c^{(1)}_N(J)
                   +c_N^{G^{V_N}}(J))T_N(O_{J^c})Y\big)
                      +O_d(a_N^{1/20}).
 \end{split}                                                       \tag{8}
\]
Expand the source exponential once in the distinguished
label. Insert §3, use (7) for the term with a minus sign
and apply the exact row variation to the entire remaining
word. Terms hitting $Y$ are exponentially small by the
chain proof of (5), even allowing hits on other near slots
in the same double deletion. This gives (8). Both contact
families have the order bound of §2 and vanish for empty
common support. Every row with nonzero free vector can be
included in a homogeneous basis by linear extension within
its block. The limiting plane is independent of this choice.
Several equation labels are allowed by using one of them
as the distinguished label. Formula (8) controls the
combined variation and subtractions. Individual contacts
with measured links or elementary rows at an incidence
require further estimates.
