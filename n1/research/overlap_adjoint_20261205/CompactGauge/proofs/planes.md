# Six planes in the physical probability

## The local window

Let $\alpha=\log(1/a)$ and use the lattice lengths, couplings and common
mass

$$
 a^{-1}=32\cdot3^j,\quad N=32\cdot3^i,\quad
 i\ge j,\quad g_0^{-2}=K\alpha,\quad
 e^{-C_0\alpha}\le m\le1 .
$$

The lengths are equal in lattice units, $K$ in each orbit stays in a
fixed compact subinterval of the positive axis and $C_0$ is fixed.
The simultaneous limit uses $i=2j$. The elementary ray and ordinary
tests below will use the narrower window $m\ge\alpha^{-1/8}$. These
intermediate tests allow $m/a$ to diverge. For dimension zero only the
flat finite law occurs.

Use the normalized probability $G_\beta p_m\,dU/Z_m$ of
[the finite integral](finite.md), $p_m=\operatorname{Pf}(CD_m)$.
On each site stack the six columns of the [clover](ward.md) in a real
$d$ by six matrix $Y$, dividing each block by its own $g_0$. At rank
$r=\min(d,6)>0$ use the row polar matrix

$$
 P=((YY^T)^\dagger)^{1/2}Y ,
$$

where the dagger is the Moore–Penrose inverse. At lower rank put $P=0$.
The two actions of the orthogonal color and plane groups intertwine this
prescription. We also allow a restriction to any fixed nonzero invariant
block of colors with its own polar matrix, applying the argument to its
dimension.

For a fixed compact physical support take a cube of side
$n=16\cdot3^{j+c_0}$ with a positive physical margin. Here $c_0$ is
fixed and $i\ge j+c_0$. Move spin seams out of its interior by site
signs. In this tile of $W=n^4$ sites form rectangular boxes $Q$ of
side lengths between $L=\lfloor\alpha^{1/16}\rfloor$ and $2L$.
Write $v_Q$ for the number of sites, $I_Q$ for the interior omitting
one layer, and $E_Q$ for the sum of internal squared lifted chords
divided by the respective $g_0^2$. Use the tree from the lower corner
in increasing axis order in each box. On an allowed box the component
connection becomes trivial in this frame by flatness. On a contractible
tile any change of local lifts by central elements disappears from
the corrected plaquettes. We do not make this gauge choice on the torus.

Put $\ell=1+\log\alpha$, $\tau=\alpha^{-1/256}$, and call
$E_Q\le A v_Q$ good, with $A$ a fixed sufficiently large constant.
For $h,h'$ any columns of the two arrays, let $\operatorname{av}_Q$
divide the sum over $I_Q$ by $v_Q$, and let $G(h,h')$ denote the
single-site Gaussian moment computed below. With probability at least
$1-C\alpha^3/(n\tau^8)$,

$$
\begin{aligned}
 E_{\rm tile}&\le CW,\\
 \sum_{\substack{Q\\\mathrm{bad}}}(v_Q+E_Q)
 +\sum_{\substack{x\\\mathrm{omitted}}}|Y_x|^2
 &\le CW\tau^2,\\
 \sum_{\substack{Q\\\mathrm{good}}}v_Q
 \left|\operatorname{av}_Q h\right|^2&\le CW\tau^2,\\
 \sum_{\substack{Q\\\mathrm{good}}}v_Q
 |\operatorname{av}_Q(h\cdot h')-G(h,h')|&\le CW\tau,\\
 \sum_{\substack{x\\\mathrm{good\ interiors}}}
 \left((|Y_x|-C_1\sqrt\ell)_+^2+
       \mathbf1_{\{\sigma_r(Y_x)<2\tau^3\}}\right)&\le CW\tau^2 .
\end{aligned}
$$

Here $\sigma_r$ is the $r$th largest singular value, $|Y|$ the Euclidean
array norm, and omitted sites are those outside the good interiors with
internal clover. All constants are independent of the enclosing volume.
We prove the estimates in the original sea.

## An open marginal with an area cost

Divide out the face values at one. Each resulting factor lies between
zero and one. Tile the torus with an even count per direction. Use the
[sign polynomial](finite.md) through $k=\lceil\alpha^2\rceil$. Compress
$\mathrm{chir}\,D_m^{[k]}$ to sites at distance at least $3k+3$ from
the tile boundary. Denote this internal Hermitian matrix by $M_{\rm in}$.
Give an open tile its internal face density times
$\exp\operatorname{Tr}h_m(M_{\rm in})$, where

$$
 h_m(t)=\tfrac12\log\max(m/2,\min(|t|,2)).
$$

It is even, with Lipschitz constant at most $1/m$, supremum and total
variation bounded by $C(1+|\log m|)$. On the torus the exact trace
on $\mathrm{chir}\,D_m$ is $\log p_m$. The operator error bounds
each ordered eigenvalue error. Interlacing charges the variation and
supremum once per deleted coordinate. Hence for $V=N^4$,

$$
 \left|\log p_m-\sum_{\substack{Q'\\\mathrm{tiles}}}
                 \operatorname{Tr}h_m(M_{{\rm in},Q'})\right|
 \le CV(e^{-ck}/m+(1+|\log m|)k/n)\le CV\alpha^3/n .
$$

Place seams on cuts. The torus partition divided by the product of
the open integrals is at most $\exp(CV\alpha^3/n)$. For the reverse
inequality, bin tangential boundary links jointly into fixed small
diameter sets per link. Some bin carries open probability at least
$\exp(-Cn^3)$. Use independent copies from it, reflected alternately
along each axis. A coordinate reflection on spin uses
$\mathrm{chir}\,\gamma_\mu$, reversing $\gamma_\mu$ and chirality,
hence conjugating the Hermitian polynomial up to sign. This preserves
the open trace. Opposite tangential links match to the bin tolerance.
Restrict crossing links to a fixed identity ball. Faces meeting two
cuts then use only small links. Faces meeting one cut have matched
tangents. All crossing factors are bounded below by $c e^{-C\alpha}$
and the measure of the link restriction exceeds $e^{-CV/n}$,
including for disconnected groups. This gives the reverse bound.

The relative entropy to the open product with crossing Haar is at most
$CV\alpha^3/n$ by the pointwise upper ratio and partition lower bound.
It dominates the sum of the single-tile relative entropies, by
subtracting the divergence to the product of the actual marginals.
Translations with seam moves make those equal. Thus for any prescribed
tile and event $E$ therein,

$$
 {\mathbb P}_m(E)\log(1/{\mathbb P}_{\rm open}(E))
 \le C W\alpha^3/n+\log 2 .
$$

The entropy cost depends on the observed tile alone.

## Determinant and chart bounds

Reflect a tile exactly into a $2n$ torus with identity crossing links.
The closed plaquette bound holds, and the sixteen traces are identical.
In the free four-cut matrix the count of singular values of $D$ below
$t\le1$ is at most $CWt^4$, by the simple isolated zero of the Fourier
symbol and the four half offsets. The same bound holds for $D_m$ by
$D_m^*D_m=m^2+(1-m^2)D^*D$. Dyadic summation bounds the log and the first
two inverse sums by $CW$. Use $p_m^0$ for this free Pfaffian.

After tree fixing, non-tree links are Haar, including the component
cost of the identity chart. Returning a hop to tree order crosses at most
$6L$ distinct faces. The triangle and Schwarz inequalities give the
distance bound $C\sqrt{LE_Q/\alpha}$. When $E_Q\le Bv_Q$,
$B=A$ or $\ell^2$, each link thus has unique small logarithms
$g_0 X_e$ with $|X_e|\le C\sqrt B L^{5/2}$. Here and below a link
on the tree has $X_e=0$. Central sheet uniqueness identifies every
face of these logarithms with its physical corrected face.

For an upper comparison increase the mass in the reflected determinant
to $u=\max(m,\alpha^{-1/8})$ by monotonicity. Replace interbox links
and boxes with $E_Q>\ell^2 v_Q$ by identity in tree frames. The changed
configuration has small links throughout. The resolvent formula
for the sign (integrate the difference of $(H_W-it)^{-1}$ on the real
$t$ axis) and the uniform gap bound the free operator distance by
$C\ell L^{5/2}/\sqrt\alpha$. The log cost per site is
$C\ell L^{5/2}\alpha^{-3/8}=o(1/L)$. To compare with the original,
truncate both signs at $k'=\lceil C'\ell\rceil$ for sufficiently large
$C'$. The trace error is bounded by $CW/\alpha$ using $u^{-1}$,
and differing rows have total rank at most
$C(W k'/L+\sum_{\substack{Q\\ E_Q>\ell^2v_Q}}v_Q)$.
Interlacing costs $C\ell$ per rank. For the free change from $m$ to
$u>m$ use $\log(1+u^2/t^2)\le u^2/t^2$. Consequently

$$
 \operatorname{Tr}h_m(M_{\rm in})
 \le \tfrac1{16}\log p_m^0+CW\ell^2/L+
       (C/\ell)\sum_{\substack{Q\\\mathrm{bad}}} E_Q .
$$

For a lower set with all links in some frames within
$C\sqrt{\ell/\alpha}$ of one, the free singular values move at most
$t_0=C'\sqrt{\ell/\alpha}$. Above $2t_0$ the log loss is bounded by the
first inverse sum times $2t_0$, below it by $CWt_0^4(1+C_0\alpha)$.
The compressed trace is therefore at least
$\tfrac1{16}\log p_m^0-CW/L$. Both mass comparisons apply to partition
estimates only.

Let $B$ now denote the linear curl of an open rectangle, $B_T$ its
restriction to arrays zero on the tree. A zero curl integrates by
commuting paths to a site potential. Tree fixing kills this gradient
and preserves the range. If $b_Q$ counts non-tree edges, set

$$
 G_Q=\left(J_0\prod_{\mathrm{blocks}}g_0^{\dim\mathrm{block}}\right)^{b_Q}
 \int_{\mathbb R^{d b_Q}}\exp(-\|B_T X\|^2/2)\,dX ,
$$

with $J_0$ the physical Haar density in exponential coordinates at
zero. The norm here sums all block components. The half follows from
the stated trace metric. Since $\|B\|\le\sqrt{24}$,
$G_Q\ge(c\alpha^{-d/2})^{b_Q}$. On a good chart expanding the four
exponentials gives per scaled face and clover an error
$C_A\alpha^{-1/2}L^5\le C_A/L$ from linearization. Compact Haar in this
chart has Jacobian at most $J_0$ by the factors
$\sin(t/2)/(t/2)$ of the skew adjoint. Use
$|u+v|^2\ge(1-1/L)|u|^2-L|v|^2$ and drop the collar ratios. Good
integrals are dominated by the Gaussian with precision $1-1/L$ times
$G_Q e^{C_Av_Q/L}$.

For each non-tree edge $(x,\mu)$ select the largest $\nu>\mu$ with
$x_\nu$ above its lower boundary. Use the face based at $x-\hat\nu$.
Its $\nu$ edges are tree edges, the lower $\mu$ edge is earlier in
coordinate sum. This triangular change preserves product Haar by
inversion and translation. Half the internal action on those faces
integrates at most $(C\alpha^{-d/2})^{b_Q}$ by the unique chart and
positive quadratic Hessian. This argument integrates over the full
supported set. On a bad box an eighth of its energy pays the determinant
error for large $\ell$, another eighth allows an energy tilt and a
quarter gives $e^{-Av_Q/4}$. Choose $A$ large to absorb the exponential
comparison constant and a volume tilt as well.

## Lower set and concentration

For the lower set generate the normalized Gaussian by taking a one-form
$A'$ orthogonal to gradients with precision $B^*B$, then subtracting the
gradient $dr$ of its tree integral. This linear bijection preserves curl.
Coordinate variances of $A'$ are bounded. Indeed the inverse of
$B^*B+dd^*$ dominates the covariance. The operator is the sum of path
Laplacians, with $d_i d_i^*$ in the edge direction and $d_j^*d_j$ in the
others, because coordinate differences commute. For a side of length
$l$ the site basis consists of normalized half-site cosines with
eigenvalues $4\sin^2(\pi b/(2l))$, $0\le b<l$. The normalized gradients
give the edge sine basis omitting zero. Thus the diagonal inverse is
bounded by $C L^{-2}\sum_{\substack{0<|b|\le4L\\\mathrm{modes}}}|b|^{-2}
\le C'$ in four dimensions. By Gaussian tails and Markov, with probability
at least $1/2$ per box,
$\max|A'_e|\le C\sqrt\ell$ and $\|BA'\|^2\le Cv_Q$. Then
$\max |r|\le CL\sqrt\ell$. In the tree frame exponentiate $g_0(A'-dr)$.
The site change $\exp(-g_0 r)$ restores logs
$g_0 A'+O(g_0^2 L^2\ell)$. The action loss from the quadratic integral
and the log Haar and collar losses are bounded by $Cv_Q/L$ by the
expansion above and stationarity at one. Restrict interbox links in
the restored frames to an $\alpha^{-1/2}$ ball, at negative log cost
$C\ell$ per link and face. The $O(W/L)$ crossings and reflected
copies obey the determinant lower estimate. This proves

$$
 Z_{\rm open}\ge (p_m^0)^{1/16}
       \left(\prod_{\substack{Q\\\mathrm{boxes}}}G_Q\right)
       \exp(-CW\ell/L).
$$

The good Gaussian comparison therefore costs at most
$CW\ell^2/L$ in the logarithm, including the at most $2^{CW/L^4}$
bad sets. Extend unused Gaussian lists independently. Retain half of
the crossing action for a tilt. The omitted internal faces of good
boxes are at most $CW/L$ with bounded multiplicity. Their Gaussian
curl covariance is a compression of the range projector divided by
$1-1/L$, so a small fixed tilt of their squared norm costs $CW/L$ by
diagonalization. Squared clovers are bounded by a constant times the
incident face energies. Together with the bad tilts and good internal
energy cap this proves the energy and omission estimates with open
failure at most $C e^{-c W\tau^2}$. In particular translation on the
torus, the bounded single-face cap $C\alpha$, and the marginal estimate
give $\mathbb E_m |Y_x|^2\le C$ and mean squared unscaled face chord
at most $C/\alpha$ throughout.

For a single Gaussian color denote the interior clover covariance at
$x$ by $\Sigma_x$. Each $\mu\nu$ clover has a private $\nu$ edge at
$x+\hat\mu$ with coefficient $1/4$. Thus the adjoint curl on a linear
combination of averaging rows has norm at least $1/4$ of the coefficient
norm. Using $\|B\|\le\sqrt{24}$ gives $\Sigma_x\ge cI$. Bounded
multiplicity bounds even the joint covariance above. The open curl
range extended by zero is the projected periodic tile range after
deleting the crossing faces. Both ranges contain the periodic curls
vanishing there, with codimensions at most $CW/L$. The projectors
differ in trace norm by at most $CW/L$. Compose with clover averaging
and compress to the site diagonal by independent site signs.
In Fourier coordinates centered on edges the periodic curl is exterior
multiplication by $2i\sin(t/2)$, and each centered average contributes
two cosines. Therefore, with $u_i=4\sin^2(t_i/2)$,

$$
 \sum_{\substack{Q,x\in I_Q\\\mathrm{boxes,\ sites}}}
         \|\Sigma_x-\kappa I_6\|_1\le CW/L,\qquad
 \kappa=\int_{[-\pi,\pi]^4}\!
 \cos^2(t_\mu/2)\cos^2(t_\nu/2)
 \frac{u_\mu+u_\nu}{\sum_{\substack{i\\\mathrm{axes}}}u_i}
                       \frac{d^4t}{(2\pi)^4}.
$$

The subscript one is trace norm. Disjoint planes give zero,
off-diagonal planes sharing one axis give odd factors. The grid error
is $O(1/n)$ by the derivative bound $C/|t|$ outside the zero cell
and boundedness on that cell. Precision change costs $O(1/L)$.
By permutation symmetry and strict cosine attenuation $0<\kappa<1/2$.

## Rank at six and the mixed test

Take $Y_0$ with independent normal entries of variance $\kappa$,
and its polar $P_0$. Orthogonal invariance gives the type matrix
on each plane, with zero response between distinct planes,

$$
 G=\begin{pmatrix}
 d\kappa&\mathbb E\,\operatorname{tr}(Y_0^TY_0)^{1/2}/6\\
 \mathbb E\,\operatorname{tr}(Y_0^TY_0)^{1/2}/6&r/6
 \end{pmatrix}.
$$

The trace here is of the positive square root. The cross entry is
positive. Equality in Schwarz requires $Y_0=cP_0$ almost surely for
one constant, contradicting $\operatorname{Var}|Y_0|^2=12d\kappa^2$.
This fixes the electric and magnetic coefficients and rules out any
Hodge term. For additional block restrictions use the same Gaussian
with the indicated rows retained in both entries.

At a Gaussian interior site, if $d\ge6$ condition on all columns except
one having coefficient at least $1/\sqrt6$ in a minimizing combination.
The remaining column has conditional covariance bounded below by the
Schur complement estimate. If $d<6$, apply the argument to the rows.
A union over the possible choices and integration transverse to the
span give

$$
 {\mathbb P}_{\rm Gauss}(\sigma_r<4s)\le C s^{|d-6|+1}\le Cs,
 \qquad s=\tau^3 .
$$

This includes the square case. Multiply the polar by the linear ramp
from zero at $s$ to one at $2s$. Its Lipschitz constant is at most
$C/s$. For full columns write $Y=PH$, $H>0$. The normal differential
is $(1-PP^T)dYH^{-1}$ and the tangential part solves
$H(P^T dP)+(P^T dP)H=P^T dY-dY^TP$. Transpose for full rows.
Integrating along lines with the ramp gives the bound globally.

For a Lipschitz bound on scalar statistics in the Euclidean
norm of the underlying independent normals, a constant $b$ gives
tail $2e^{-ct^2/b^2}$ at distance $t$ from the mean. Indeed subtract
an independent copy by Jensen and integrate along the quarter-circle
of the copies. At every angle the derivative direction is an independent
normal. Jensen in the angle bounds the moment at tilt $z$ by
$\exp(\pi^2 b^2z^2/8)$. Approximate Lipschitz functions by mollification.

Use the counting norm divided by $\sqrt W$. For the singular-value
indicator ramped from one at $3s$ to zero at $4s$ the mean norm is
$O(\sqrt s)$ and the Lipschitz constant $C/(s\sqrt W)$. For the
length excess in the first section they are $o(\tau)$ and $C/\sqrt W$.
Thus outside Gaussian failure $Ce^{-cW\tau^8}$ both norms are
$O(\tau)$. The good-chart error $C_A/L$ is $o(s)$, and the actual
polar differs in this norm from the ramped Gaussian version by
$O(\tau+1/(Ls))$. Zero-padding in each box, the Gaussian column
averages are centered with variance at most $C/(s^2v_Q)$.
Their normalized repeated norm has mean $O(1/(sL^2))$ and Lipschitz
constant $C/(s\sqrt W)$.

For any column or sum of two let $r_Q$ be its padded root mean square
in a box and $r_*$ the single-site Gaussian root moment without ramp.
The variance of $r_Q$ is at most $C/(s^2v_Q)$. Coupling covariance
square roots by the same normal coordinates, their difference costs
at most $C\|\Sigma_x-\kappa I\|_1$ by the positive lower bound.
The reverse triangle inequality in the site and probability norm gives

$$
 W^{-1}\sum_{\substack{Q\\\mathrm{boxes}}}
 v_Q(\sqrt{\mathbb E r_Q^2}-r_*)^2
 \le C(1/(s^2 L)+s).
$$

Here the terms include missing sites and the rank tail. The mean
squared distance to one's own root second moment is at most twice
the variance for nonnegative variables. The repeated norm of
$r_Q-r_*$ therefore has mean $O(\tau)$ and Lipschitz constant
$C/(s\sqrt W)$. Concentrate it, restore good arrays, compare squares
by Schwarz and polarize. The positive errors restrict to any good
subset. Since $\ell^2/L=o(\tau^8)$ the comparison cost is absorbed.
The open marginal inequality proves all claimed estimates without
an upper bound on the enclosing period.

