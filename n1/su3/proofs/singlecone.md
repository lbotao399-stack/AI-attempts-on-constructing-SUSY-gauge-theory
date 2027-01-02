# The spectral cone needed for single multiplet fields

OpenAI Codex, 2027-01-01. Apply
[the equal-coordinate estimate §§1–3](../../research/overlap_adjoint_20261205/overlap_forward_cone_dec26.md)
to [selection](selection.md). We first need the cone
only for the subspace of **one** multiplet field. This
will allow a direct two-point projection argument with
arbitrary completed spectators.

## 1. Spaces and point evaluations

Use the positive forms of planes for local polynomial
words with all their internal contacts. For a coordinate
normal $a$ write $\vartheta_a$ for antilinear reflection
with reversal and $\mathcal H_a$ for the completion
in $\omega((\vartheta_a E)F)$ on the strict positive
side. Take $T_v$ to translate the supports. The number
$b(t)=\|[T_{ta}F]_a\|$ satisfies
$b(t)^2\le b(0)b(2t)$ by translating the plane in the
pair and Cauchy–Schwarz. It is bounded for $t\ge0$
by the translated bounds of jetlimits. Iteration gives
$b(t)\le b(0)$ including null vectors. The descended
operators are symmetric and positive by halving the time.
Test continuity and density give a strongly continuous
contraction semigroup $e^{-tH_a}$ with $H_a\ge0$.
Parallel translations on the plane give commuting
strongly continuous unitaries $e^{-iv\cdot\mathbf P_a}$.
The normal derivative on fields gives $-H_a$, the
spatial derivatives give $-iP_j$. Differentiating smooth
test translates in the form norm proves membership in
all product domains.

Write $\mathcal B$ for the two masses and $R_\mu$, and
$\mathcal M$ for these fields, $\Lambda,\bar\Lambda$,
the two scalar descendants, $J,\bar J,\Theta$. Use
centered representatives. The normalized variations
on them are the equations of low, tensor and shells.
They close on this list with derivatives. For example
$\bar Q F=2\slashed\partial\Lambda$ and its mirror follow
from the trace difference in shells §1 and $r,\bar r\ne0$
of scale §3. There are no flux means on this list by
selection §4. The graded rule holds beside separated
words. Reflection preserves the list and satisfies
\[
 Q_\alpha(\vartheta_4 E)=(-1)^{|E|}\vartheta_4
                 \left(\sum_a S_{\alpha a}\bar Q_a E\right),
                  \qquad S=C\gamma_4 ,
                                                                  \tag{1}
\]
with $a$ here a dotted index. Indeed both the gradient
and the vector index acquire the same sign, reversing
the odd insertion across $E$ contributes its parity,
and $\bar S S=1$. The reflected equation follows in
the other block. Reflection of the improvements and
stress also follows from the two mixed shells by tensor
§2, since uniqueness modulo the two curls fixes the
symmetric tensor.

On separated points of this list we will use
\[
 |\partial^\alpha\omega(\prod_{i=1}^p O_i(x_i))|
   \le C_{\alpha,\epsilon}\,
       d_*^{-\sum w_i-|\alpha|-\epsilon},\qquad
 d_*=\min(1,\min_{i\ne j}|x_i-x_j|).                              \tag{2}
\]
Here are the details extending sign §1. The two mass
coordinates at $q$ have bounded scaled sizes by scale
§1, and the vector by the axial part of tangent (2).
The odd descendants are components of $J,\bar J$ by
tensor §2 and $r,\bar r\ne0$. The scalar descendants
are traces by tensor (4). Thus the same scaled bounds
as for the current and tensor in sign §1 apply. For
$d_*<a_0$ take first $a_q\le d_*<L a_q$ and localize
each position in balls of radius $a_q/10$. Even if
the scaled centers are far apart, the individual root
counts in short (1) are unchanged. For a joint evaluated
set in one cell, each join uses only the **lower**
distance between supports, giving the same upper
bounds from short §2. In detail the total norm of
each singleton above $q$ costs $P_q^C L^{5(s-q)}$
at level $s$, and each join with two or more labels
gains the traversal exponential there past $q+K_0$.
Below $q$ the total norm argument is independent of
the root positions. Choose fixed large cells with
offsets avoiding every ball, as in jetlimits §4.
The proof of short §3 applies to the collection in
each cell. Its last reflection inequality for several
specified cells gives the product of the respective
bounds. Centering costs the same powers. Thus we have
the scaled product bound of sign §1 with one fixed
test order per position.

In the localized Fourier expansion use the largest
frequency as in sign §1 and insert $k$ nested translation
shells about that position. This uses the local translation
law on all of $\mathcal M$ as numbers by selection §4,
also for derivatives, with all other insertions treated
as separated exterior words. The scaled bound on the
coefficient of the localized density is
$C_k a_q^{-\sum w_i}P_q^{C_k}(1+M)^{pR_0-k}$.
Use $k>pR_0+4p+|\alpha|+1$ to differentiate the
absolutely converging expansion. On larger separations
use a fixed radius. This proves (2). Mollification then
defines the point words and derivatives in either strict
half, since the mixed scalar products are smooth at
these separated points. Translation differentiability
passes to their norm by taking differences on both
sides of the form.

## 2. Two fields in a common coordinate plane

For an odd word $W$ of two such point fields, including
derivatives, in one coordinate hyperplane we claim
$\omega(QW)=\omega(\bar Q W)=0$. Use signed rotations
and a shift to take the plane to time zero. Choose a
real spatial $\phi$ equal to one on the ball of radius
three and zero outside radius four. Let
$\phi_R(\mathbf x)=\phi(\mathbf x/R)$ and
$A_R(t)=R^{-3}\sum_\alpha\|[J_{4\alpha}(t/2,\phi_R)]\|^2$.
The following bound holds for both chiralities,
$0<t\le1$, $R\ge1$:
\[
      A_R(t)\le C_\epsilon
               (R^{-2/5+\epsilon}+R^{-2}t^{-2-\epsilon}).          \tag{3}
\]
Use the normalization of sign §2 up to $\|\phi\|_2^2$.
For $\bar J$ exchange the two odd entries and use
$S^t=S$. Repeat the cylinder calculation with inner
height $t/2$, outer height $t$. The actual flux is
zero by (5) of selection. On the two inner disks
$\chi_R-\chi_R(0)$ gains $C|\mathbf z|^2/R^2$ and the
weighted integral by sign (1) costs $C_\epsilon
R^{-2}t^{-2-\epsilon}$. The side costs $O(R^{-2})$.
Integrate the near part of $h$ from $t/2$ to $t$
and the far part from zero to $t$ using the split
$\min(t,R^{-4/5})$ in sign §2. This gives (3).

Let $\psi$ be a smooth even probability bump on the
unit spatial ball. Write $W_R$ for the average of
spatial translates with density $R^{-3}\psi(\cdot/R)$,
and $B_R(t)=R^3\|[T_{te_4/2}W_R]\|^2$. Use also
$\widetilde B_R(t)$ for $\vartheta_4 W$ in place of $W$.
For some fixed integer $K\ge1$ and each integer $k\ge1$,
\[
   B_R(t)+\widetilde B_R(t)\le C_{W,k}(t^{-K}+R^3t^k)
                         \qquad(0<t\le1/(2k)).                    \tag{4}
\]
Indeed write $G(s,\mathbf z)=\omega((\vartheta_4 W)
T_{(s,\mathbf z)}W)$. The left side integrates
$G(t,\mathbf z)-G(-t,\mathbf z)$ against
$(\psi*\psi)(\mathbf z/R)$, by odd exchange and
translation. The part within a fixed ball about all
the spatial differences is bounded by $Ct^{-K}$ by
(2). With a smooth complementary cutoff the rest
is a smooth odd function of $t$ with every fixed
derivative bounded by $C_j R^3$, again by (2).

Write $p(x)=x\sum_{l=0}^{k-1}((1-x^2)/2)^l
=\sum c_i x^i$. It satisfies $p(x)\ge x$ on $[0,1]$
and $p(e^{-u})=1/\cosh u+O(u^k)$ at zero.
Thus $\sum c_i i^j=0$ for all odd $j<k$, and
$\sum c_i=1$. Apply $p(x)/x\ge1$ at $x=e^{-tH_4}$
to each vector in (4). This bounds the left side
by the linear combination at $it$ for the positive
integer indices $i$. In that combination Taylor
expansion of the far part costs $C_k R^3t^k$.
The near part remains bounded by $C_k t^{-K}$.

For large $R$ a plateau on the time slab $[-t,t]$
times $\phi_R$ encloses the whole averaged support.
Approximate its ends by smooth steps and use (2)
away from the two positions. The resulting flux mean
is a difference of the two time-face pairings with
$W_R$, plus an integral from $-t$ to $t$ on the
spatial derivative of $\phi_R$. The latter is a
smooth odd function of $t$ with derivatives bounded
by $C_j R^2$ on $[-1,1]$ by the spatial margin.
The faces cost at most $C\sqrt{A_R(t)(B_R(t)+
\widetilde B_R(t))}$ by reflection at the intervening
half distances. The flux mean equals the same number
$\omega(QW)$ at every $t$ by translations and the
enclosure identity. Take the combination with the
very same $c_i$ at times $i\tau$,
$\tau=R^{-1/(5K)}$, $k\ge15K$. Its side costs
$O(R^2\tau^k)$ and its faces $O(R^{-1/10+\epsilon})$
by (3),(4). Both vanish, proving the claim for both
chiralities.

## 3. The single-field spectrum

In $\mathcal H_4$ take the linear span of single point
fields of $\mathcal M$ and their derivatives at positive
time with $x_1=0$, including the vacuum. It is stable
under normal forward shifts, all derivative operations
and both odd transformations by the local table.
For two such inputs $E,F$, §2 applied with normal one
gives the vanishing of $\omega(Q((\vartheta_4 E)F))$.
By (1) this says that the form adjoint of $Q_\alpha$
on the indicated classes is $Q_\alpha^\dagger
=-\sum_a S_{\alpha a}\bar Q_a$. A null input maps
to zero by testing with its own variation, and the
same argument works on the other block. On these
vectors
\[
     \{Q_\alpha,Q_\beta^\dagger\}
          =(H_4+\mathbf P_4\cdot\sigma)_{\alpha\beta},
      \qquad \sigma_j=i t^j S^t                                  \tag{5}
\]
using the plus-to-minus blocks in the last product.
This follows by shells §3, $t^4 S^t=1$ on the plus
block, and the derivative signs in §1. The three
matrices are Hermitian and anticommute with squares
one. Taking the two spinor combinations for a unit
direction $n$ gives positivity of $H_4\pm n\cdot
\mathbf P_4$ in quadratic forms.

Here positivity on the indicated span suffices for
spectral support. For the joint measure of $E,p$
(energy and $n\cdot\mathbf P_4$) on one vector, use
the form inequalities on $(E\mp p)p^j h(E)$ times
the vector, $h$ a finite linear combination of heat
functions. Adding gives
$\int E p^{2j+2}|h|^2\le\int E^3 p^{2j}|h|^2$.
Approximate interval indicators by bounded functions
of $e^{-E}$ and then polynomials, using all moments.
Iteration on $0<c\le E\le c'$ bounds $|p|$ there by
$c'$. Shrink the rational intervals. At zero energy
apply both inequalities to $(1\pm p)e^{-tE}$ and
send $t$ to infinity, then subtract the two vanishing
integrals of $p(1\pm p)^2$ to see $p=0$. Take a
countable dense set of directions. This proves the
cone on the starting span. Spatial translation takes
each individual point to any desired first coordinate
and commutes with the spectral projection. Consequently
\[
    H_a\ge|\mathbf P_a|\quad\text{on }\ \mathcal K_a
     =\overline{\operatorname{span}}\{
               \Omega,[O(x)]_a:O\in\mathcal M,\ x\cdot a>0\} .     \tag{6}
\]
Here one uses signed rotations for other coordinate
normals. The subspace reduces translations by the
self-adjoint semigroup and inverse tangential shifts.

For a pair at unequal fourth coordinates vary the first
spatial displacement. Every term of its Ward sum is
analytic in that variable in a strip using (6) and the
time margin. All derivatives vanish at zero displacement
by §2. Hence the two-field Ward identities hold everywhere
at separation by continuity, and the adjoint and form
equalities above hold on the whole single-field span.
The same reasoning gives commutation of the variations
with translations on this span. We will use the resulting
operators on bounded-energy slices. Indeed the sum of
the two squared norms in a spin direction is bounded
by $2\langle H_a\rangle$. The span is a form core on
$\mathcal K_a$ since applying a fixed positive heat
time to norm approximations gives convergence in all
energy graph norms, and letting that time decrease
recovers each such domain. Thus the variations extend
continuously from the form domain to the Hilbert space,
commuting with the spectral projections by approximating
functions of the heat and space translations in the
graph norm. In particular they kill invariant vectors,
and the algebra and adjoint relations on a bounded-energy
slice hold by continuity there. For example one may
first apply the form identities with polynomial heat
filters to the core, then pass to a common spectral
cut on each argument. This step does not assert a
domain for arbitrary products of local multipliers.
