# The six trace coefficients

OpenAI Codex, 2027-01-01. We use
[the stationary jets §§1–4](../../research/overlap_adjoint_20261205/overlap_regulator_jets_dec27.md),
[their integrated estimate §§2–6](../../research/overlap_adjoint_20261205/overlap_regulator_step_dec27.md),
[the series §§1–3](../../research/overlap_adjoint_20261205/overlap_regulator_series_dec27.md)
and [one separated test §§1–2](../../research/overlap_adjoint_20261205/overlap_regulator_weights_dec27.md).
Here the fixed and increasing integrations are precisely
[common](common.md), with their different slot weights
and with the same $\beta=\beta_{\rm bare}+6\kappa$.
All six coefficients refer to the operator ordering
of supercurrent (2), in that order.

## 1. Removal of the gauge direction

In the second integration use $\mathcal E_1,\mathcal E_2$
of supercurrent (1), $b_i$ its six parts and the five
readings in residue $-1$ at plus output. For the effective
vector $w^i$ of nulls §1 set
\[
 e_i=x_3(w^i)/x_3(w_2),\quad
 \kappa^i=(x_1,x_2)(w^i-e_i w_2)-v(w^i-e_i w_2),\quad
 \operatorname{div}(k)=-(k_1[S]+k_2[T])(\partial^c f)
\]
using incurl §1. Then
\[
 b_i^{[-1]}=e_i\mathcal E_2^{[-1]}
              +\operatorname{div}(\kappa^i)+D_i,\quad
 \sum_i e_i=q_N-1,\qquad \sum_i\kappa^i=p-(1,0).                  \tag{1}
\]
This is an exact choice of $D_i$ with the same
placements and estimate as $D_*$ in incurl. Indeed
$O_1$ is its own basis column, its effective vector
has third $x$ coordinate zero, and the other operations
are linear. Hence $\sum D_i=D_*$. All $e_i,\kappa^i$
tend to zero by supercurrent §3. The problem is
to control the smaller scale $\kappa_2^i/p_2$.
We do not use $o(1)$ after dividing by $p_2$.

## 2. A signed calculation at fixed ratio

For this section through §4 only use the first
integration, ratio $L$, slot weight $h$, depth $n$.
Use its own $t_s$ in the raw rows. Calculate five
numbers $c_m^i$ as follows, at fixed distance $m$
from the microscopic input on the cover. This
defines the coefficients even without evaluating
infinite-volume physical matrix elements.

Use a formal variable $\delta$ with
$g_0^2=6\delta^2$ through degree three. Keep the
one-letter jets of degrees one through three
without a coupling factor and the constant and
linear terms of the vertices with factor
$\delta^2$. Omit $1/(ht_n)$ during this calculation.
The collar gives $-6\kappa$ times the linear
Wilson force in the latter list. The response
is
\[
 -3\delta^2\gamma_\nu
  \left[(\operatorname{Tr} b-X^TCbX)X_o^a/2
                                      -(bX)_o^a\right],\qquad
                   b=\mathcal X_\nu^aD .
\]
Use both placements, full adjoint derivatives,
and the raw open projection and its internal
pairing at entry. At each later step use the
projected contraction. Thus the raw cubic has
positive sign in the ket and the field conversion
of its two extra letters changes that relative sign.

Use the actual SU(3) stationary classical and
occupied kernels of stationary §§2–4 at the
indicated distance from entry. Use tangent (4)
with unit $\beta^{-1}$ and zero initial correction
for the unmarked $W,\zeta$ coefficients at degree
two. The fixed mesh reading is that of trajectory
and kinetic, with 32 spin-colour entries.
Let $B=\delta b_0$ denote the coarse logarithm
and take the fine slice coordinate
$\delta(a_{\rm lin}(b_0)+Z_0)$ with the unit
full covariance of components §2 at zero. At
fixed tags take $G_j$ to be degree $j$ of the
fixed-link one-open-end image of the leading
mark, including child and profile placements.
Take $W_1,W_2$ from cumulants §1, $S_3,S_4$
the classical terms, $H_{\rm Haar}$ the log
Jacobian and $M_{\rm loop}$ the unscaled
inherited gauge action in those coordinates.
Set $H_1=W_1-S_3$, $H_2=W_2-S_4+
(H_{\rm Haar}-M_{\rm loop})_2$. Use the
three moments
\[
 EG_1,\qquad EG_2+\operatorname{cov}(G_1,H_1),\qquad
 EG_3+\operatorname{cov}(G_2,H_1)+
 \operatorname{cov}(G_1,H_2)+\tfrac12\operatorname{cum}(G_1,H_1,H_1).
                                                                    \tag{2}
\]
Covariances are bilinear, the last cumulant
uses the product of the three centered entries
and the odd marker stands first. This is the
quotient of moments with common weight through
$1+\delta H_1+\delta^2(H_2+H_1^2/2)$.
Add the transfer of all terms with explicit
$\delta^2$ through link order one, including
their internal contractions. Their constant
term is deterministic at fixed tags and cancels
in its covariance with $H_1$. Include the
wave derivative of the open image in degree
one times $\zeta$, and the crossing part of
tangent (4) with $W$ and this same leading
mark. Take the tag average on these connected
expressions. Retain all degrees through three
for the next step, sorting terms of degrees
zero and one in $b_0$ at orders two and three
into the list with explicit factor $\delta^2$.
In particular a three-slot term linear in
$b_0$ can contract to one slot later.

Read $c_m^i$ on the resulting one-letter term
linear in $b_0$ at order three after $m$
steps. Use the five unweighted readings in
final-cell units, including the two positive
profile-derivative entries. For $m=0$ use
the input jets. We claim for the actual
effective vector $w^{i,1}$ in this first
integration
\[
 \lim_{n\to\infty}\beta w^{i,1}
       =\lim_{m\to\infty} L^{m/2}c_m^i,\qquad
 \left|\lim_{n\to\infty}\beta w^{i,1}-L^{m/2}c_m^i\right|
                                      \le C_{L,h} L^{-m/3}.         \tag{3}
\]

## 3. Stationary and integrated estimates for (3)

Here are the norm estimates justifying this use
of the coefficients. Work over $m\le C_0\log y_n$
for any fixed $C_0$. Ratios of weak units are
bounded there and $\beta_s\asymp\beta$ by
trajectory (5). Use the true-length exponential
of tangent §2 with three moments at a fixed
root and profile norm of fixed §1. First form
a comparison with the one-slot stationary jets
to degree three in links and the flat three-slot
coefficient with its actual factor of inverse
coupling. In the latter include at each output
the new term $\beta_{s+1}^{-1}E(G_1 W_1)$ at
$b_0=0$. Its absolute bound in this norm
is $C_L/\beta_{s+1}$ times the incoming linear
norm by the joined covariance sum. Its
ordering follows from the two terms of the
cross variance.

The stationary one-slot linear tensor has
all five readings zero at entry. For the
product use the two differences, for Bianchi
use closedness, for the force use the matching
first jets and for the kinetic symbol its
second-order zero. The two remaining rows
start with explicit coupling. The linear
zeros propagate exactly by the constant and
affine alias calculation of fixed §1. A
change of center adds a lower zero, including
for the displacement inside a profile.
Consequently the linear norm has multiplier
$C L^{-3/2}$ with children. Indeed in potential
coordinates discard gradients, then the
constant, first and remaining curl orders
cost $C L^{-2},C L^{-3},C L^{-4}$. The same
three slot orders cost $C L^{-3/2}, C L^{-5/2},
C L^{-7/2}$ on one end. The profile orders
cost $C,C/L,C/L^2$. All products larger
than $C L^{-11/2}$ vanish in the summed
tensor by the stated zeros. A remainder at
distance $r$ costs extra powers of $1+r$,
absorbed since the outgoing exponential
uses $e^{C c r/L}$ against incoming $e^{cr}$.

Realize the linear tensor by based curls,
transporting the spin index and projecting
as in tangent §2. After subtracting each
lower completion, the second and third
tensors kill gradients in every argument
by differentiated gauge covariance. Their
inherited multipliers are $C L^{4-3/2-2k}$
at degree $k=2,3$. Newly generated terms
cost $C_L$ times lower norms at successively
smaller positive rates. Only two derivatives
of an end are required, since one link is
already in the leading mark. The cubic
stationary response in slice coordinates
is $-C_{\rm id}(0)(\partial S_4+
\partial^2 S_3\,a_2)$ at the linear solution,
by the stationary equation with quadratic
response $a_2$. Thus all kernels use the
gapped derivatives of stationary and
cumulants. The flat three-letter coefficient
has zero constant reading by supercurrent
(3), which uses both the $d$ exclusion and
the $f$ tensor calculation. A contracted
flat single letter vanishes by colour.
Subtracting the three constant ends at
the child gives a first difference or a
profile difference, hence another
$C L^{4-9/2-1}$ bound. The resulting finite
triangular recursion gives
\[
            \|G\|+\beta\|Q_3\|\le C_{L,h} L^{-m}
\]
for the stationary and flat three-letter
lists. Realize them on the common masks
with divisor $ht_n$, correcting any cut
readings by their columns. Call the result
$H^{(m)}$. Its norm is at most $C_{L,h}L^{-m}$
since the stationary term has at least one
curl and $\beta^{-1}/t_n$ is bounded.

For the actual linear transfer $\mathcal T$
including the child sum,
\[
 \|\mathcal T H^{(m)}-H^{(m+1)}\|
                      \le C_{L,h}\beta^{-1}L^{-m},                 \tag{4}
\]
using the full raw term as first input.
Use five regular output derivatives and
third moments. The estimate of fixed §1
on odd zero readings still holds: the
fifth-order remainder times one end costs
$C L^{-5-3/2}$ per child, and with three
ends only one difference is needed. Other
contributions use no extra derivatives of
the mark.

To verify (4) temporarily drop the divisor
and $L^{-m}$. Write $g=y_{s+1}^{-1/2}$,
$b=b_s$, $P=C_{L,h}(1+b+S_{y_{s+1}})^C$.
By tangent (4)–(5) the incoming regular
positive excitation is its flat correction
of size $C_{L,h}g^2$ plus a residual bounded
by $g^{11/4}$. The wave is $O_{L,h}(g^2)$.
Counting the classical coefficient as
degree $-2$, use the rescaled expansion
of components §5 through degree three on
one mark. Its cost after the next degree
is $P g^4$ by the same convergent majorant
with the mark radius removed once. Five
normalized derivatives supply weak factors
on every differentiated argument. The
residual costs $P g^{15/4}$. These are
$o(g^2 t_n)$. The retained lists require
one marked jet through three, the unmarked
classical jets through four and unscaled
jets through two. Their connected moments
are (2). More explicitly, with $q$ classical
vertices and $k$ pairs, $k\ge q$ by connection.
External degree $l$ satisfies $l+2(k-q)\le3$.
For $k=q$ the tree terms at affine center
$\bar a$ are
\[
 [G-G_a C R_a+G_a C R_{aa} C R_a]_{\le3},
\]
with classical residual $R$ entering negatively
and the unit covariance $C$ there. This is
the stationary shift through cubic order,
since $R_a$ starts at two. For $k=q+1$
the flat term is exactly the new three-slot
term above or zero by colour. The linear
term costs $C_{L,h}g^2t_s$ by rooted
exponential moments along the connected
contractions, using based directions at
the mark. This uses moments of the true
length, so the bound contains no power of
$b$. The inherited three-slot term, its
pairing, the crossing excitation and wave
derivative obey that same bound after
their flat terms are removed. There are
at most three open slots, since two
additional occupied vertices would require
two joins from only three link arguments.

The union of cut lists and signs of
cumulants §§1–2 apply also to (2). At
third order the affine mean needs at most
two derivatives of the inverse Gram since
its right hand side vanishes at identity.
Apply the window replacement of components
§2 with every differentiated position
retained, paying the additional finite
moments at a smaller rate. The discrepancy
is $P e^{-c_L b}$. At fixed tags the
terms through order two of the conditional
marked moment are independent of tags up
to this cost, by the stationary change of
slice and the linear covariance joining
$G_1,W_1$. Thus in covariances with the
unmarked tag weights subtract those common
terms before using the polynomial overlap
count. Failed tests, paths and interior
profile tails cost less than $g^4$ by
components and deletions §3. These operations
use the actual derivative of the collar.

One additional estimate is needed for
the incoming regular scalar of full size
$C_{L,h}g^2 S_{y_{s+1}}$ by kinetic §3 and
trajectory. At fixed tags and Gaussian
coordinate $Z'$ of covariance $C'$ with
$a=\bar a_{\rm cut}+gZ'$, integration by
parts gives exactly
\[
 \operatorname{cov}(G_1,E)=
           g(\partial_a G_1) C' E_{Z'}\partial_{Z'} E .
\]
For covers larger than $(1+b)^2$ spend the
spare cover exponent. Otherwise the extra
derivative costs $C_L(1+b)^C g/t_{s+1}$,
using six derivatives on $E$ and the
marginal bounds of components §4. Profile
derivatives at the boundary have the
same Gaussian tail as in that proof.
The result costs $C_{L,h}(1+b)^C g^3=
o(g^2 t_n)$. The tag covariance uses the
linear stationary mean as above. This
proves (4) on restoring the divisor.

## 4. The limits

Separate the read columns from the rest
of the row, writing the latter as $H^{(m)}+R_m$
after $m$ steps, $R_0=0$ with the first
step convention of (4). The regenerated
reading $z$ and unread error satisfy
\[
 |z|+\|R_{m+1}\|\le L^{-1.4}\|R_m\|+
                   C_{L,h}\beta^{-1}L^{-m}
\]
by fixed §1. At the first step include
the transported bare reading in $z$.
The ordered inverse per step costs
$\le L^{.51}$. Thus the tail after $m$
steps up to $m_0=\lfloor C_0\log y_n\rfloor$
costs $C_{L,h}\beta^{-1} L^{-.49m}$.
At that point even the full unread part
has size $C_{L,h}L^{-m_0}$. Use the
ordinary zero-reading bound on all further
steps, costing $C_{L,h}L^{-.49m_0}$ after
ascent. Choose $C_0$ so this is $o(\beta^{-1})$.

For fixed $m$, the first $m$ increments
after ascent are exactly the inverse
product on the reading of the unsubtracted
row by the identity of incurl §1. In that
reading use (2) keeping the linear
$k=q+1$ terms of (4). All discarded terms
after division are $o(\beta^{-1})$ on
this fixed interval. An extra link degree
on an explicit inverse-coupling term costs
$P g^4$ before division if at least
quadratic. The actual ratios $\beta/\beta_s$
and $t_s/t_n$ tend to one here. The
stationary kernels at fixed depth have
their cover limits, and tangent (5)
identifies the flat correction and wave
to $o(\beta^{-1})$. Restore uniform
translations of the fixed lifted terms
with exponentially small tails. The
stationary reading is zero and the five
column multipliers tend to $L^{-1/2}I$
by the same affine calculation in §3.
Hence the limit after multiplying by
$\beta$ is exactly $L^{m/2}c_m^i$.
The tail bounds prove (3) and absolute
summability of successive differences.
In particular these limits are independent
of the physical side.

## 5. Return to the physical integration

Let $\xi_i=\lim_m L^{m/2}((c_m^i)_{x_2}-(c_m^i)_{v_2})$.
At fixed ratio $\mathcal E_2^{[-1]}=O_3-
b_3-b_4-b_6^{[-1]}$ by supercurrent (2).
Thus its other four effective entries are
$O(\beta^{-1})$ by (3). Removing it as
in (1) changes the two current coefficients
by $O(\beta^{-2})$. In particular
$\beta\kappa^{i,1}_2\to\xi_i$ and
$\kappa^{i,1}_1=O(\beta^{-1})$.

Use one fixed separated pairing with
$J_N^\flat(\partial^c f)$ bounded away
from zero in the iterated tails. It exists
by bareflux §1 and the two-point kernel
of short_rank §3. The other field has
weight $7/2$, hence has a bounded inverse
change of reference in identification §3.
In both calculations the left side is
the identical insertion $Z b_i^{[-1]}$
in the second units. For the first divide
out its own units and multiply its errors
by $Z h^1 t_n^1/(h^2 t_N^2)$, superscripts
here denoting schemes. This costs at most
$C_\eta a^{-1/2-\eta}$. By fixed §1 its
unread errors before conversion cost
$C L^{-(n-s)}$ at level $s$ after the
full lift subtraction. The traversal in
extension §4 absorbs $L^s$ and fixed
spectator powers by separation. Profile
central differences differ from derivatives
by $O(a^2)$, paid also against the possible
factor $C\beta$ in bareflux §1. Thus the
converted error tends to zero. The gauge
term is negligible by nulls (5) in both
calculations. For either $k=\kappa^{i,1},\kappa^i$
the same reading therefore equals the
pairing with
\[
       -\frac{k_1-k_2/2}{p_1-p_2/2}J_N^\sharp(\partial^c f)
                      -\frac{k_2}{p_2}J_N^\flat(\partial^c f)
\]
up to $o_d(1)$. Subtract and use the chosen
lower bound. With (1) and bareflux (1) we obtain
\[
 \beta\kappa_2^i\longrightarrow\xi_i,\qquad
 \beta p_2\longrightarrow\sum_i\xi_i\ne0,\qquad
 \ell_i=\lim\kappa_2^i/p_2=\xi_i/\sum_j\xi_j .                     \tag{5}
\]
The collar gives $L^{m/2}c_m^4=-6\kappa(0,0;0,0,1)$,
since at this order only linear propagation
of the Wilson force occurs. Hence $\ell_4=0$,
$\sum_i\ell_i=1$. This is a signed formula.
In particular at least one of the other
five has modulus at least $1/5$.
