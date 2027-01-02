# From the local limits to the closed physical rows

## Exact domains

Take a unit two-spinor with coefficient column $\xi$,
the time-index reflection matrix $S$ of
[the localized charges](local_charges.md), and put
$T=\xi^T\mathcal Q$ and
$T^\natural=-\xi^\dagger S\overline{\mathcal Q}$.
The two strong limits on $\mathcal D_{\rm loc}$ of
[the infrared estimate](time_test.md) give these two
operators separately. On smooth vectors they are form
partners by the physical positive pairing of
[the vacuum construction](vacuum_fibres.md). For the
Pauli matrices $\sigma_i=i t^i S^T$ of
[the cone calculation](full_cone.md) use the unit direction
$n_i=\xi^T\sigma_i\bar\xi$, $B_n=H+n\cdot\mathbf P$.
In the physical units the norm identity there gives
$$
       \|Tv\|^2+\|T^\natural v\|^2
        =2\|B_n^{1/2}v\|^2\le4\|H^{1/2}v\|^2.                    \tag{1}
$$
Both rows preserve the local span. Move an enclosing
row through each homogeneous word by (3) of
[the field calculation](locality.md). The result is
a finite list of compact fields, including all
derivative and unit terms, and the row on the
invariant line vanishes by (1) for the enclosing
action. The graph core of $H^{1/2}$ thus implies
that closing either row from the local span or
from the smooth space gives the same graph.

Write $T,T^\natural$ also for these closures. The
form relation gives $T^\natural\subset T^*$. If
$(v,w)$ is a graph pair of $T^*$ and $u>0$, for
every smooth $x$,
$$
 \langle x,T^\natural e^{-uH}v\rangle
   =\langle e^{-uH}Tx,v\rangle
   =\langle T e^{-uH}x,v\rangle
   =\langle x,e^{-uH}w\rangle .
$$
The heat range is smooth and dense as the time
decreases. Thus $(e^{-uH}v,e^{-uH}w)$ lies in the
graph of the partner on smooth vectors and tends
to $(v,w)$. This proves equality. See
[the graph proof in Lean](../lean/Adjoint.lean) with
$u=1/(n+1)$ and real parts of the two inner products.
Testing also on $ix$ recovers the complex pairing.
In particular
$$
     \mathcal Q_\alpha^*
       =-\sum_{\substack{\dot\beta\\\mathrm{dotted\ frame}}}
               S_{\alpha\dot\beta}\overline{\mathcal Q}_{\dot\beta}
$$
where the combination means closure on the common
core. The same proof with the two roles exchanged
identifies the opposite adjoint. No finite-radius
adjoint limit has been substituted.

For either closed row,
$$
 D(T)=\{v:\sup_{0<u<1}\|T e^{-uH}v\|<\infty\},\qquad
       Tv=\lim_{u\downarrow0}T e^{-uH}v\quad(v\in D(T)).            \tag{2}
$$
Indeed $\|Te^{-uH}\|\le2/\sqrt{2eu}$ by (1).
The graph is invariant under heat by closure of
the commutation on smooth vectors, giving necessity
and the limit there. Conversely bounded outputs
along the reciprocal integers have a weakly convergent
subsequence. Closed linear graphs are weakly closed,
so the limiting pair is in the graph. Applying (1)
to the smoothed inputs and using monotone convergence
gives
$$
 D(T)\cap D(T^*)=D(B_n^{1/2}),\qquad
 \bigcap_{\substack{\alpha=1,2\\\mathrm{spin\ frame}}}
       (D(\mathcal Q_\alpha)\cap D(\mathcal Q_\alpha^*))
                    =D(H^{1/2}).
$$
For the last equality sum (1) over the two basis
vectors, obtaining $4\|H^{1/2}v\|^2$. The two
Hermitian combinations $T+T^\natural,i(T-T^\natural)$
on the smooth space are essentially self-adjoint
by the heat argument with identical partner.
Each has square $2B_n$ on the core by the enclosing
brackets, giving maximal domain $D(B_n^{1/2})$ by
(2). A general nonzero coefficient vector scales
the normalized one. The zero row has full domain.

## Products without a product of uncontrolled limits

The common core $\mathcal D_{\rm loc}$ is invariant
under all four rows and adjoints, compact smooth
fields, translations and their infinitesimal generators.
The latter differentiate profiles. The space
$\mathcal D_\infty$ is invariant under these operations
and also under the Schwartz fields. Fixed words act
from sufficiently high graph order to any fixed lower
one, by (1), the cone and (3) of
[the energy calculation](operators.md). In particular
two unit rows cost at most $4\|Hv\|$ on $D(H)$ by
joint spectral truncation. No spectral truncation
occurs in the definitions of the charges.

There is a common spatial radius version of the
[ordered product estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/domains.md).
Use any finite ordered product on a fixed local vector,
including arbitrary fixed intervening local operations,
momenta and global rows. Number the localized places
from left to right. At the same spatial radius $R$
use (3) of [the time construction](time_test.md)
with $L_1=R$ and
$$
                       L_{i+1}=\exp(L_i^{2q}).                     \tag{3}
$$
Here $q=p+5$ can be fixed once. Spatial profiles, time
widths and allowed convolutions can differ. Then
in each graph order $j$ the error in replacing all
these occurrences by their global limits is bounded
by $C_j R^{-p-2}$.

Indeed telescope from the rightmost localized place.
At place $i$ everything on its right is already a
fixed local vector, since the global actions preserve
the local span. Equation (7) of the time proof
bounds the error there in any prescribed higher
order by $C R^3 L_i^{-q}$. Everything on the left
costs, for $i>1$, at most
$$
              C R^C \exp(C L_{i-1}^{3q/2}(\log L_{i-1})^3)
$$
by (2) of the local construction and (4) of the
time proof. The fixed number of factors is absorbed
into $C$. The product with $L_i^{-q}$ beats every
inverse power of $L_{i-1}$ since
$(\log L_{i-1})^3/L_{i-1}^{q/2}\to0$. At the first
place the multiplier is fixed and $R^{3-q}=R^{-p-2}$.
This proves the stated simultaneous estimate. It
uses distinct time profiles at the ordered occurrences
even if the fields have the same label.

For exchanging the two orders while keeping the same
profile attached to each occurrence, use instead
distinct radii satisfying $R_{i+1}\ge\exp(R_i^{2q})$
and $L_i=R_i$. Replace the largest radius first
regardless of position. Move the global rows and
momenta on its right through all local factors there
by the single variation and translation laws. This
leaves a finite sum of local words on the vacuum
whose supports lie in a diamond of radius
$C(1+R_{i-1})$. For this step (3) of
[the local proof](local_charges.md) therefore applies.
The error, up to signs, is the operations on the
left times such a word applied to $X_{R_i}\Omega$.
All remaining radius costs, now on **both** sides,
have the preceding exponential bound with the next
smaller radius. Only a fixed number of extra profile
derivatives or label changes occur. Use (6) of the
time proof and iterate. Both orderings converge
with error $C_j(\min_i R_i)^{-p-2}$ on every fixed
local vector. These two constructions also prove the
iterated limits on that core. They make no assertion
on a product with all finite profiles identical.

## Transported graphs

Write $d(g)$ for the chiral field spin matrix of
[the boost proof](boosts.md), with block
$\exp(z\gamma_4\gamma_i/2)$ for the time-space plane
at angle $z=-i\beta$ and the ordinary lifted spatial
rotations. On the invariant local core the single
variations and the group law in the fibre give
$$
 \begin{aligned}
 U(g)\mathcal Q\,U(g)^{-1}&=d(g^{-1})\mathcal Q ,\\
 U(g)\mathcal Q^*\,U(g)^{-1}&=\overline{d(g^{-1})}\mathcal Q^*,\\
 U(g)\overline{\mathcal Q}\,U(g)^{-1}
           &=S^{-1}\overline{d(g^{-1})}S\overline{\mathcal Q}.
 \end{aligned}                                                     \tag{4}
$$
In the second row the star takes the Hilbert adjoint
component by component. For example the first boost
matrix is $\exp(-\beta\sigma_i/2)$. A full turn gives
minus one. Each component on the right is closed
from the local span. Since this span maps onto itself
by the group, the domain is the transported maximal
domain, also given by (2) for the resulting linear
combination. The group preserves $D(H^{1/2})$ by
$e^{-|\beta|}H\le U H U^{-1}\le e^{|\beta|}H$.
Translation commutation holds on the closed graphs
and infinitesimally on the two invariant spaces by
the [individual shell estimates](time_test.md).
Conjugation of each product limit is allowed by the
same energy comparison at every fixed graph order.

For a bracket alone a simpler simultaneous limit
uses nested supports with a **fixed** radius ratio.
If $\chi$ for the inner row is supported in
$|y|\le c$, use inner radius $R$ and outer radius
$(2c+2)R$, with bounded time widths. For all large
$R$, (3) of [the interior calculation](local_charges.md)
gives on smooth vectors
$$
 \{X_{\rm out},Y_{\rm in}\}=\{T_{\rm out},Y_{\rm in}\}.
$$
Here $T_{\rm out}$ is the corresponding global row.
Equation (7) of [the time proof](time_test.md) on
the local vector and on its global image, with one
extra power to bound the global row on the left,
now gives the limiting bracket in every graph norm.
This last estimate needs no growing ratio between
the two radii.
