# Six clover columns in the actual octet vacuum

OpenAI Codex, 2027-01-01. This is a common input to the first physical
spectral and distribution tests. Compare
[open boxes](../../research/overlap_adjoint_20261205/overlap_thermal_boxes_pressure_dec23.md),
[local charts](../../research/overlap_adjoint_20261205/overlap_slice_gaussian_dec23.md)
and [plane moments](../../research/november_majorana_transfer_20261201/wilson_clover_planes_dec23.md).
Here the Gaussian lower estimate uses a small **linear transverse**
representative of each tree array with a controlled nonlinear return.
It will allow a simple free-singular-value count for the lower bound.

## 1. Statement

Use the physical probability $d\mathbb P_m=G_\beta p_m\,dU/Z_m$ of
[finite](finite.md), $p_m=\mathrm{Pf}(CD_m)$, on cubes
\[
 a=(32\cdot3^j)^{-1},\quad N=32\cdot3^i,\quad i\ge j,\quad
 \beta=\frac{27}{4\pi^2}\log(1/a),\quad g^2=6/\beta,\quad
 e^{-C_0\beta}\le m\le1                                             \tag{1}
\]
for a fixed $C_0$, say 10. The logarithmic coefficient is
$6b_0/(8\pi^2)$ by [running](running.md). This is an intermediate
window. No fitted physical scale is inferred. The proof also holds
with $\beta$ in a fixed positive multiple interval of $\log(1/a)$
and the mass bound as written, changing constants. Define at every
site the real $8\times6$ array $Y=(F_p^a/g)$ from [ward §1](ward.md),
and its polar array
\[
 P=(YY^T)^{\dagger\,1/2} Y=Y(Y^TY)^{-1/2}
\]
at rank six, with the first formula using the positive square root
of the Moore–Penrose inverse. Set $P=0$ at smaller rank. The left
expression is the row construction on the image. In SU(3) full **row**
rank is impossible. At maximal rank $P^TP=I_6$ and $PP^T$ is the
rank-six colour projector.

Write $\ell=1+\log\beta$, $L=\lfloor\beta^{1/16}\rfloor$,
$d=\beta^{-1/128}$. For a compact physical support choose a cube
of side $n=16\cdot3^{j+c_0}$ containing it with a fixed positive
margin, $c_0$ fixed, $i\ge j+c_0$. Work on its lift, moving AP seams
out of the support by site signs. Partition it into rectangular boxes
$Q$ of sides between $L$ and $2L$, volume $v_Q$. Use increasing-axis
tree frames in each. Let $I_Q$ omit one layer on every side. A good
box has internal energy $E_Q=\sum_{p\subset Q}s(U_p)/g^2\le A v_Q$,
$A$ a sufficiently large constant. The complement of a common event
has probability at most $C\beta^3/(nd^4)$, uniformly in the entire
surrounding volume. On the event, for all twelve columns $h,h'$
of $Y,P$,
\[
\begin{split}
 E_{\rm tile}&\le C n^4,\quad
 \sum_{\rm bad}(v_Q+E_Q)+
 \sum_{\rm omitted}|Y_x|^2\le C n^4 d^2,\\
 \sum_{\rm good}v_Q\,|\operatorname{av}_Q h|^2
    &\le C n^4 d^2,\\
 \sum_{\rm good}v_Q\,|\operatorname{av}_Q(h\cdot h')-
                      G_{\alpha\alpha'}\delta_{pp'}|
    &\le C n^4 d,\\
 \sum_{x\in\cup_{\rm good} I_Q}
  [ (|Y_x|-C_1\sqrt\ell)_+^2+\mathbf1_{\sigma_{\min}(Y_x)<2d}]
    &\le C n^4d^2 .                                                 \tag{2}
\end{split}
\]
Omissions here include all sites off good interiors whose clover
is internal to the tile. Average by $v_Q$ with zeros outside $I_Q$.
The types $\alpha,\alpha'$ are linear and polar, $p,p'$ are plane
indices, and $G$ is computed in §5. In particular spatial averaging
does not cost a power of the surrounding volume. The unbounded
linear columns obey $|Y_x|\le C\sqrt\beta$ pointwise at all fields.

## 2. A single open box of physical size

Divide the large torus into sides $n$ so that there are an even number
of tiles per direction. Remove the constants $e^\beta w(1)$ per face
in all normalized comparisons. All remaining face factors are bounded
by one by finite §1. Truncate the sign in the Hermitian $M=\Gamma D_m$
at $k=\lceil\beta^2\rceil$ terms. The polynomial $M_k$ has range
at most $2k$ and error $Ce^{-ck}$ on the original support. In each
tile compress it to sites at distance at least $3k$ from the boundary.
Use only internal links and faces and include in each open weight
$\exp\operatorname{Tr}h_m(M_{k,\rm in})$, with
\[
 h_m(x)=\tfrac12\log\max(m/2,\min(|x|,2)).
\]
This is a positive open comparison weight defined directly by finite
words. On the actual support the uncut trace on $M$ gives $\log p_m$.
The Lipschitz bound of $h_m$ costs $C/m$ and its variation plus
supremum costs $C(1+|\log m|)$. Ordered eigenvalues move by at most
the operator perturbation, and the cumulative eigenvalue count
changes by at most the deleted dimension on principal compression
by the min-max principle. Integration against $dh_m$ therefore gives
\[
 |\log p_m-\sum_{\rm tiles}\operatorname{Tr}h_m(M_{k,\rm in})|
 \le CV(e^{-ck}/m+(1+|\log m|)k/n)\le CV\beta^3/n .                 \tag{3}
\]
Here $V=N^4$. The compressed entries do not see a seam placed on
tile cuts. The polynomial is computed on the interior by its actual
finite paths even for a tile not yet embedded.

The ratio of the torus partition to the product of open partitions
is between $\exp(\pm C V\beta^3/n)$. The upper bound follows by
dropping crossing factors. For the lower, sort all tangential
boundary links of a tile into joint bins of fixed small HS diameter
per link. The heaviest bin retains at least $e^{-C n^3}$ of the
open mass by compactness and the boundary count. Reflect independent
copies from this bin alternately in each coordinate, so two facing
boundaries have matching tangential bins, with identical orientations
after any other common reflections. A reflection permutes site
indices and uses the spin conjugation by $\Gamma\gamma_\mu$, changing
the sign of just $\gamma_\mu$ and of $\Gamma$. The Hermitian kernel
changes by conjugation and a minus, the polynomial sign is odd and
$h_m$ even. Thus the open integral has that symmetry. Restrict all
crossing links to a fixed sufficiently small identity ball, of cost
$e^{-C V/n}$. A crossing face with one cut direction compares matched
links. With two cut directions it uses only small crossing links.
Every such collar has a fixed positive lower bound and its action
costs at most $C\beta$. Applying (3) proves the lower bound.

Relative to product open probabilities and independent crossing Haar,
the torus density has logarithm bounded above by $CV\beta^3/n$.
By nonnegativity of relative entropy to the product of one's own
marginals, the joint divergence dominates the sum of tile marginal
divergences. The latter coincide by translations, including the
spin-frame changes. Thus for one prescribed tile
\[
 D_{\rm KL}(\mathbb P_m|_{\rm tile}\Vert\mathbb P_{\rm open})
          \le C n^4\beta^3/n .                                     \tag{4}
\]
An event of open probability at most $\exp(-c n^4d^4)$ therefore
has original probability at most $C\beta^3/(nd^4)$, by the binary
entropy inequality $P(E)\log(1/Q(E))\le D(P\Vert Q)+\log2$.

## 3. Direct determinant comparison in the open law

Use $W=n^4$ for the tile volume. For the open analysis alone,
extend internal configurations to a $2n$ torus by exact reflections
in each face, using identity crossing links. All crossing faces
are one, and each original face is repeated 16 times up to conjugation
and reversal. The uniform closed collar gap applies. The 16 compressed
traces are identical by reflection. Write $p_m^0$ for the free AP
Pfaffian on this $2n$ torus. In particular $|\log p_m^0|\le CW$.
Indeed for $|D^0|$ the count below $t$ is at most $C W t^4$ for
$0<t\le1$, by its unique simple momentum zero, four AP offsets
and the momentum grid. Dyadic summation gives the log bound,
also for $D_m^0$. This counting bound will control the lowest slots.

Gauge fix each $Q$ by its rooted tree, retaining probability Haar
on all off-tree links and transformed crossing links. The rotation
variables integrate to one for the present tests, which use the
actual tree frames. At $E_Q\le A v_Q$ every off-tree log satisfies
\[
 U_e=\exp(g X_e^a T_a),\qquad \max_e|X_e|\le C_A L^{5/2},
 \quad T_a=-it^a.                                                  \tag{5}
\]
Commuting a last hop through the higher axes uses at most $6L$
distinct faces. Telescoping and Cauchy–Schwarz give chord
$C g\sqrt{L E_Q}$, strictly small. Take the unique principal
log. On a good box the represented links therefore differ from
identity by $O(g L^{5/2})$.

For an **upper** determinant bound increase the mass to
$u=\max(m,\beta^{-1/8})$ using monotonicity on the full reflected
torus. In its tree frames replace crossing links and all bad
internal links temporarily by identity for comparison to free.
The resulting uniformly small configuration has the support gap
for large $\beta$ and its $D_u$ differs from free by at most
$C g L^{5/2}$ by the two-resolvent identity. To compare to the
original at $u$, truncate both signs at $k'=\lceil C'\ell\rceil$
terms. Off the bad boxes and a $2k'+2$ layer at all box boundaries
the polynomial rows agree in the common frames, including AP signs.
Thus the rank cost is at most $C(\sum_{\rm bad}v_Q+W k'/L)$,
including the fixed copy and colour counts. The min-max count for
a rank perturbation gives a trace price $C\ell$ per changed slot.
The two truncation errors have cost $CW e^{-ck'}/u$, made at
most $CW/\beta$. The free trace change from $m$ to $u$ costs
$CW\beta^{-1/4}$ by $\log(1+u^2/t^2)\le u^2/t^2$ and the free
count when $m<u$. Consequently (3) on $2n$ gives
\[
 \operatorname{Tr}h_m(M_{k,\rm in})
 \le \tfrac1{16}\log p_m^0+C_A W\ell^2/L+
                    C\ell\sum_{\rm bad}v_Q.                         \tag{6}
\]
Here $\beta^{1/8}g L^{5/2}=o(1/L)$. We will absorb the last cost
on bad boxes with a second, higher threshold used only for this
determinant comparison.

In fact the fixed threshold in (2) suffices. In the comparison
at $u$ replace a bad box by identity only if $E_Q>\ell^2 v_Q$.
For all boxes below that threshold (5) holds with the extra
factor $\ell$, still giving $o(1/L)$ in the Lipschitz cost.
The last term in (6) thus runs only over this smaller exceptional
set and is at most $(C/\ell)\sum_{\rm bad}E_Q$. In what follows
the threshold defining good is always the fixed $A v_Q$.

For a **lower** bound suppose that in some frames *all* links
of the reflected torus are within $C g\sqrt\ell$ of identity.
The singular values move by at most $t_0=C' g\sqrt\ell$ by the
resolvent estimate, uniformly in $m$. Slots larger than $2t_0$
in the free massive operator lose at most $2t_0$ times the
reciprocal free singular value in their log. Their total loss
is $CW t_0$ by the same counting estimate. The other slots are
at most $CW t_0^4$ in number, with log loss at most $C\beta$
each by (1). Thus
\[
 \operatorname{Tr}h_m(M_{k,\rm in})
 \ge\tfrac1{16}\log p_m^0-C W(t_0+\beta t_0^4+\beta^3/n)
 \ge\tfrac1{16}\log p_m^0-C W/L .                                \tag{7}
\]
The restriction producing these frames is constructed next. There
has been no mass change in the physical expectation.

## 4. Transverse lower set and upper Gaussian comparison

Let $B$ be the open linear curl on edges, $B_T$ its restriction
to arrays vanishing on the tree. It is injective there. Indeed a
zero curl integrates to a potential by commuting paths on the
rectangle, and the tree condition makes that potential constant.
Its range is the full curl range since one can subtract a gradient.
Write
\[
 G_Q=(g^8 J_0)^{b_Q}\int
               \exp(-\|B_T X\|^2/2)\,dX ,
\]
where $b_Q$ counts off-tree edges, $J_0$ is normalized Haar density
at zero in the $T_a$ coordinates and the integral has $8 b_Q$
real variables. Since $\|B\|\le\sqrt{24}$ by counting face and
edge incidences, $G_Q\ge(c g^8)^{b_Q}$. The coefficient $1/2$
in the exponent uses $\operatorname{tr}T_a^* T_b=\delta_{ab}/2$.

On the good chart (5) a product of four exponentials differs
from its linear expansion in scaled HS norm by at most
$C_A g L^5\le C_A/L$. Thus each normalized curvature and
the corresponding linear curl differ by at most $C_A/L$,
in the common tree frame. This includes the clover since
all its positive leaves give the four translated linear curls.
The inequality $|x+y|^2\ge(1-1/L)|x|^2-L|y|^2$ gives the
upper integration comparison by the Gaussian of precision
$1-1/L$ times $G_Q e^{C_A v_Q/L}$, dropping collar quotients
and using $J(gX)\le J_0$ from the sinc formula in compact §2.
The precision normalization is included in this cost.

For a bad box there is an independent-face integration bound.
For each off-tree edge $(x,\mu)$ choose the highest axis
$\nu>\mu$ with $x_\nu>0$ relative to the lower corner. Use
the face based at $x-\hat\nu$ in that plane. Both $\nu$ edges
are tree edges. Its other $\mu$ edge is lower in coordinate sum.
The transformation to these faces is triangular and preserves
product Haar by inversion and translation. The integral of
$\exp[-c\,s(U)/g^2]$ on one such face is at most $C_c g^8$
by the small log chart and compactness of its complement.
Use half the internal energy on these faces, spend at most
$E_Q/8$ on (6) at large $\beta$, and retain $E_Q/8$ for an
energy tilt. The remaining quarter gives
$G_Q\exp[(C-A/4)v_Q]$, so choosing $A$ large pays also a
tilt by $v_Q$. This does not constrain the topology of the upper
integral.

For the partition lower bound generate the Gaussian in $G_Q$ as
follows. On all edges use the subspace orthogonal to gradients
with Gaussian precision $B^*B$ restricted there. Subtract the
gradient of the tree integral $r$ to obtain $X=A'-dr$ with
zero tree values, where $A'$ denotes the transverse sample.
This linear map is bijective and preserves the curl, hence maps
the normalized Gaussian to the desired normalized Gaussian by its
constant Jacobian. Each coordinate of $A'$ has bounded variance.
For detail the open one-form Laplacian $B^*B+dd^*$ is the sum
of the one-dimensional path Laplacians, using $d_i d_i^*$ for
the edge direction and $d_j^*d_j$ for each transverse site
direction. The mixed entries cancel since coordinate differences
commute. On gradient-orthogonal forms its inverse is the desired
covariance and on gradients it is positive. On an interval of
length $l$ the site eigenvectors are normalized cosines at the
half sites, with eigenvalues $4\sin^2(\pi b/(2l))$ for
$0\le b<l$. Applying $d_i$ and normalizing gives the sine basis
on the edges for $b\ge1$. Each product eigenvector is bounded
by $C L^{-2}$ and its eigenvalue is at least $c|b|^2/L^2$.
The diagonal inverse is bounded by
$C L^{-2}\sum_{0<|b|\le4L}|b|^{-2}\le C'$.

Thus $\max|A'_e|\le C_2\sqrt\ell$ and $\|B A'\|^2\le C_3 v_Q$
together have Gaussian probability at least $1/2$ per box by
a union bound and Markov. On this set $|r|\le C L\sqrt\ell$.
Put the physical links equal to $\exp(g X_e^a T_a)$ in the tree
frame. The site transformation $\exp(-g r^a T_a)$ gives logs
$g A'_e+O(g^2 L^2\ell)$ in generator coordinates by multiplying
the three factors. Hence in these frames every link is within
$C g\sqrt\ell$ of identity. The action before this transformation
differs from $\|B_T X\|^2/2$ by at most $C v_Q/L$ by the same
face expansion and the energy bound. The log loss of the Haar
and collar ratios is at most $C v_Q/L$ by smoothness and
stationarity at identity. The maps to these frames depend only
on internal links. Restrict each transformed crossing edge
between boxes to distance $g$ of one at Haar cost at most
$C\ell$ in its negative log. Crossing faces cost $C\ell$ each
in action and log collar. There are $O(W/L)$ of these edges
and faces. Reflect the transformed frames at the outer tile
boundaries, which preserves identity crossing links there.
Consequently (7) applies. The open partition is at least
\[
 (p_m^0)^{1/16}\Big(\prod_Q G_Q\Big)\exp(-C W\ell/L).               \tag{8}
\]
All restrictions in this paragraph apply only to its lower bound.

Combining (6)–(8), nonnegative tests estimated on independent
good-box Gaussians can be passed to the true open measure with a
log cost $C W\ell^2/L$, summing over at most $2^{C W/L^4}$ bad
sets and extending the unused Gaussian lists independently.
In this assertion use tests for which the good-box restrictions
and pointwise errors above imply the specified Gaussian event,
with nonnegative box errors so that dropping the bad boxes is
legitimate. The same budget allows a tilt by a small fixed multiple
of the total bad energy and bad volume, and half the crossing
energy before discarding the crossing action. The total internal
good energy is bounded by $AW$. The omitted internal face list in
good boxes has at most $CW/L$ entries with bounded multiplicity.
Its Gaussian covariance has bounded operator norm since the
scaled curl covariance is the orthogonal projection onto its
range divided by $1-1/L$. Diagonalizing gives log moment
$O(W/L)$ for a sufficiently small fixed multiple of its squared
norm. Every actual squared clover is bounded by a constant times
the sum of scaled face energies, by the skew and traceless
projections. These bounds and exponential Markov give the first
line of (2) with failure at most $e^{-c Wd^2}$ in the open law.
In particular $\mathbb E_m s(U_p)\le C/\beta$ for each face
by translation, summing a complete internal tile and using
(4) and the deterministic cap on its exceptional event.

## 5. The rectangular polar law

For one Gaussian colour let $\Sigma_x$ be the $6\times6$
clover covariance on an interior site. Its eigenvalues lie
between two fixed positive constants. Indeed each clover
$\mu\nu$ has a private $\nu$ edge at $x+\hat\mu$ of weight
$1/4$. The full curl adjoint on a combination of the six
averaging rows thus has norm at least $|z|/4$ in terms of
their coefficients $z$. Use $\|B\|\le\sqrt{24}$ and the
common range in §4 for the lower bound. Bounded multiplicity
gives the upper bound, also for the full list of clovers
over all sites. The eight colour lists are independent.

Extend the open curl projections by zero on omitted faces.
After deleting the crossing face rows the periodic curl range
of the whole tile projects onto the same direct sum of internal
ranges. The dimensions lost or added in identifying these
subspaces are at most the number of deleted rows. Explicitly,
their intersection contains the periodic range with zero crossing
components, of codimension at most that number in the periodic
range and also in its projected image. The trace norm difference
of the projections is thus $O(W/L)$. Composing with edge-bounded
clover averages and retaining diagonal blocks by averaging
independent site signs gives
\[
 \sum_{Q,x\in I_Q}\|\Sigma_x-\kappa I_6\|_1\le C W/L,
\quad
 \kappa=\int_{[-\pi,\pi]^4}
 \cos^2(t_\mu/2)\cos^2(t_\nu/2)
 \frac{u_\mu+u_\nu}{\sum_i u_i}\frac{d^4t}{(2\pi)^4},\qquad
 u_i=4\sin^2(t_i/2).                                               \tag{9}
\]
Here the subscript 1 is trace norm. The precision change is
$O(1/L)$. In midpoint Fourier coordinates the curl is exterior
multiplication by $2i\sin(t/2)$ and the clover adds the two
cosines. Projection onto the wedge range gives (9). At zero
momentum take zero. Unshared axes give odd factors and disjoint
planes have zero overlap. Periodic sums differ by $O(1/n)$
by the derivative bound $C/|t|$ away from a grid cell about zero,
whose contribution is $O(n^{-4})$. In particular $0<\kappa<1/2$.

Let $Y_0$ have 48 independent real normal entries of variance
$\kappa$, $H=(Y_0^TY_0)^{1/2}$, $P_0=Y_0H^{-1}$ almost surely.
Orthogonal invariance on the plane indices gives
\[
 G=\begin{pmatrix}
 8\kappa&\mathbb E\operatorname{tr}H/6\\
 \mathbb E\operatorname{tr}H/6&1
 \end{pmatrix}.                                                     \tag{10}
\]
For example $\operatorname{tr}P_0^TP_0=6$ identically.
The off-diagonal is positive. Equality in the determinant
inequality would require $Y_0=cP_0$ almost surely with constant
$c$, contrary to $\operatorname{Var}|Y_0|^2=96\kappa^2$.
This verifies full rank, equal magnetic and electric normalizations
and absence of a complementary-plane term.

At a Gaussian interior site the least column singular value is
below $4d$ with probability at most $C d^3$. A unit minimizing
combination has a coefficient of modulus at least $1/\sqrt6$.
Conditioning on the other five columns leaves that column with
isotropic covariance bounded below by the Schur complement bound
from $\Sigma_x\ge cI$. Its distance from their span is then
tested in at least **three** dimensions with bounded density.
This argument permits dependent planes. Multiply the polar
map by a linear ramp from zero to one between singular values
$d$ and $2d$. The resulting $P_d$ is $C/d$-Lipschitz. Indeed
for $Y=P H$ at full rank the component of $dP$ normal to the
image is $(1-PP^T)dY H^{-1}$ and $P^T dP$ solves a Sylvester
equation with right side $P^T dY-dY^T P$ and eigenvalue sums
at least twice the smallest singular value. Integrate on a
line with the ramp. The singular value itself is 1-Lipschitz.

For completeness a Lipschitz function of independent standard
normals with constant $b$ has tails $2e^{-c t^2/b^2}$ around its
mean. Jensen first subtracts an independent copy in the exponential
moment. Integrate the derivative on the quarter-circle joining
the copies and use Jensen in the angle. At every angle the tangent
is an independent standard Gaussian, giving moment at most
$\exp(\pi^2 b^2 z^2/8)$ at real tilt $z$. Mollification handles
nonsmooth functions. This also bounds variance by $Cb^2$.

Apply this estimate to the counting norm divided by $\sqrt W$
of the site ramp one below $3d$ and zero above $4d$. Its mean
is at most $Cd^{3/2}$ and Lipschitz constant $C/(d\sqrt W)$.
The length excess above $C_1\sqrt\ell$ has mean $o(d)$ by the
normal tail and constant $C/\sqrt W$. The normalized full
Gaussian length is bounded outside failure $e^{-cW}$.
These estimates give the last line of (2) with Gaussian failure
$C e^{-cWd^4}$, using the $C_A/L$ discrepancy in §4. They bound
the normalized norm difference from the actual polar columns
on good interiors by $C(d+1/(Ld))$.

The Gaussian columns and the ramped polar columns have zero
mean by colour symmetry. Averaging over each box with zero
padding gives component variance at most $C/(d^2 v_Q)$ by
the Lipschitz estimate. The normalized norm of the box averages
has mean at most $C/(dL^2)$ and Lipschitz constant $C/(d\sqrt W)$.
For products use the root mean square $r_Q$ of any column or
sum of two columns, again padded by zero. Its variance is at
most $C/(d^2 v_Q)$. If $r_*$ is the corresponding single-site
root mean square at the limiting Gaussian without the ramp, then
\[
 W^{-1}\sum_Q v_Q|\sqrt{\mathbb E r_Q^2}-r_*|^2
      \le C(1/(d^2 L)+d^3).
\]
Couple each site by the same normal coordinates in the two
covariance square roots. The input squared error is at most
$C\|\Sigma_x-\kappa I\|_1^2$ by diagonalization. Use the
Lipschitz estimate, (9), the small singular probability and
the fraction of omitted positions. This proves the inequality
by the reverse triangle inequality in the combined site and
probability norm. The mean squared distance of $r_Q$ from its
own root second moment is at most twice its variance. Hence
the normalized norm of $r_Q-r_*$ has mean $O(d)$ since
$1/(d\sqrt L)=o(d)$. Its Lipschitz constant is $C/(d\sqrt W)$.
Concentrate once more, restore the good-box arrays and use
Cauchy–Schwarz to compare squares. Polarization gives the
remaining lines of (2). There are only finitely many tests.
The open comparison cost in §4 is absorbed since $\ell^2/L=o(d^4)$.
Equation (4) finishes the assertion for the actual sea.
