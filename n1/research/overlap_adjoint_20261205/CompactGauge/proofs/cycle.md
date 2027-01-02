# A fixed interaction test for each simple ideal

## Six local bilinears and two scales

Use the signed fields $\mathsf M_+,\mathsf M_-,\mathsf A_\mu$
of [the tangent calculation](tangent.md), with the field-order
conversion on every word. The physical lift at weight three
has factor $a_0^{-3}h_0^2$ by [the fixed prescription](collisions.md).
Take a sum over one orbit of isomorphic simple ideals under
the components. Write $d$ in this note for the **sum** of
their color dimensions. Equivalently contract the entire
measurement in a common parallel frame, selecting the same
simple copy at each position and averaging the complete
word. We use the orbit sum below. No torus bilinear occurs
in this stencil. Use the one fit per orbit, in particular
$\beta_0=x_*$ and the momenta of [the calibration](fit.md).

Let $W$ be the connected six-by-six pair matrix on four-space.
Take $D_q=\prod_{i=0}^{q-1}\Lambda_i$ from the tangent on this
orbit in the ordered limits of [the joint hierarchy](source_limit.md).
These matrices have a common real orthonormal eigenbasis, using
both eigenlines of the signed pair plane when $2h^\vee=4$.
They commute with the reflected placements. With
$r=a_q$, for separated smooth joint profiles in a compact
scaled box one has
$$
 r^6 D_q W(rx,ry)D_q\longrightarrow
 \frac{d}{\pi^4|x-y|^6}
 \begin{pmatrix}
    \left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)&0\\
    0&2(2nn^T-1_4)
 \end{pmatrix},\qquad n=\frac{x-y}{|x-y|}.                           \tag{1}
$$
Indeed $L^{-4}M_s^{-1}=L^{-1}(h_{s+1}/h_s)^2\Lambda_s^{-1}$
at this weight. The physical vector at $q$ is thus
$a_0 h_0^2 H_q^{-1}(h_q/h_0)^2 D_q^{-1}v
   =r h_q^2D_q^{-1}v$, $H_q=M_{0,q}$.
The short insertion on $h_q^2 v$ equals the physical insertion
on $D_q v/r$ on the scaled profiles. The two test Jacobians
give the sixth power in (1). By (3)–(4) of
[the separated comparison](wick.md) the discrepancy in using
$h_q^2 v$ costs $P_q^C\epsilon_q^2$ using [the array bound](short.md).
The means may be subtracted throughout. The same physical
profile and numerical field changes are used before either
limit once $q$ is fixed. The finite-depth matrices used to
derive the limiting identity need only converge at this fixed
$q$ by the countable selection. No adjustment to pair data
is involved.

For the matrix calculation let $U$ have as rows the six
upper triangles of $CP_+,CP_-,C\gamma_\mu\mathrm{chir}$
in increasing spin pairs. Apply $-d\,U(\bigwedge^2 K)U^T$
of [the rank calculation](rank.md). At $n=e_4$ the two
mass entries pair with each other with value one in units
of $d/\pi^4$, while only equal axial entries pair, giving
$(-2,-2,-2,2)$. Indeed the plus and minus rows pick the
opposite signs on $12,34$ and $\gamma_4$ exchanges their
two spin blocks. The mixed contractions are zero. Clifford
covariance of this **free** kernel gives (1) for every $n$.
Summing over an orbit gives the stated $d$, since cross
copies have no common Wick line. The [sector estimate](short.md)
was made before taking this sum. The Fourier extension of
[the joint bounds](source_limit.md) on a finite cover by
separated charts extends the convergence to joint tests
by the fixed-order error estimate.

For each late plateau take $q$ and $p>q$ as in
[the small box](short.md), $x_p$ nearest $2x_q$ on the
tested orbit and $s=a_p$. The finite set of slopes need
only be comparable to get the common buffer on all copies.
Since $\beta_i/x_i\to(B_g-B_f)/B_g=9/11$ by
[the running fit](fit.md), the interval estimate of
[the tangent](tangent.md) gives
$$
       D_q D_p^{-1}\longrightarrow\operatorname{diag}(1_2/2,1_4).
                                                                    \tag{2}
$$
Use **the same** $D_q$ at distance $s$ too. This divides
the limiting mass block by four there. This conclusion
requires both eigenlines in (2). The lattice chiralities
cannot be separated by distinct characters in the order-four
case.

## The Gaussian constraint and an explicit open ball

Set $u=(1,1,1,1)/2$ and
$$
        x_1=0,\qquad y_1=su,\qquad x_2=(r+s)u,\qquad y_2=ru .
$$
Call the pair matrices at $(x_1,y_1),(x_2,y_1),(x_2,y_2),(x_1,y_2)$
respectively $A,B,C,D$ in this section. Use $D_q$ on both
ends, with factors $s^6,r^6,s^6,r^6$ respectively.
All inequalities on these matrices below are in units
$d/\pi^4$. Here $C$ in a tuple denotes a pair matrix.
Write $B_r$ for the dimensionless matrix of (1) at unit
gap $u$ and $B_s$ for it with mass block divided by four.
The target tuple is
$$
                (A_0,B_0,C_0,D_0)=(B_s,B_r^T,B_s^T,B_r).
$$
The subscript zero on the last matrix here is unrelated
to a physical side. Both gap matrices are symmetric.
We justify taking their central values from smooth
measurements below.

For a Gaussian adjoint Majorana the full connected pair
on this sublist, before scaling, must have the form
$$
              -d\,Z(x)(\bigwedge^2 S(x,y))Z(y)^T.                   \tag{3}
$$
In a parallel frame the elementary covariance has orthogonal
color identity times a four-spin matrix $S$ on each simple
copy. This follows by invariance under the connected colors
and simplicity. There is no invariant linear map between
different ideals even when they are isomorphic, since their
connected transformations can be chosen independently.
The component permutations equate the spin matrices and the
orbit coefficients. Thus the color trace is exactly the sum
of the dimensions. The within-vertex pairing cancels the
mean. The two remaining pairings of spins $\alpha<\beta$ and
$\gamma<\delta$ give
$-S_{\alpha\gamma}S_{\beta\delta}+S_{\alpha\delta}S_{\beta\gamma}$
in the ordered spin array. Gaussian parity excludes a mixed
spin-boson pairing. The prescribed stencils involve exactly
these undifferentiated slots. A single simple curvature or
its derivative has no invariant contraction, and extra central
or other-orbit fields would change the measured operator.
In (3) allow even arbitrary deterministic six-by-six vertex
mixing $Z$, scalar shifts and arbitrary spin matrices at the
four gaps. The formula includes all Wick contractions of
the fixed one-adjoint local generators. Different species,
a random choice of Gaussian laws and nonlocal replacements
of those generators do not implement this prescription.

For nonsingular $B,D$, the matrix $AB^{-1}CD^{-1}$ is
similar to a scalar times $\bigwedge^2 H$ for a four-by-four
$H$, by cancellation of the vertex matrices at the joins.
Indeed invertibility of $B,D$ forces every vertex matrix
to be invertible. The eigenvalues are the six pairwise
products of the four eigenvalues of $H$ times that scalar,
by triangularization. They admit a partition into three
pairs of equal product, using complementary subsets.
This applies even to singular $A,C$. With
$T_0=A\operatorname{adj}(B) C\operatorname{adj}(D)$ one also has
$$
      (\det T_0)^2(\operatorname{tr}T_0)^3
               -(\operatorname{tr}\operatorname{adj}T_0)^3=0
$$
by the same pairing for invertible inputs and polynomial
continuation. The limiting cycle from (1)–(2) has eigenvalues
$b=1/16$ twice and one four times. Its trace defect is
$$
           (2b+4)^3-b^2(2/b+4)^3=-57375/512 .
$$

The following bound avoids evaluating a high-degree polynomial
on noisy matrices. Suppose all four matrices are within $1/128$
of their targets in maximum absolute entry. The operator errors
are at most $6/128=3/64$. Both large-gap target inverses
have norm one. Hence $B,D$ are invertible and for
$X_0=A_0B_0^{-1}=C_0D_0^{-1}=\operatorname{diag}(1_2/4,1_4)$,
$$
 \|AB^{-1}-X_0\|=
 \|[(A-A_0)-X_0(B-B_0)]B^{-1}\|\le 6/61 .
$$
The same holds for $CD^{-1}$. The cycle differs from $X_0^2$
by norm at most $(67/61)^2-1=768/3721<1/4$.
The resolvent of this diagonal matrix has norm the inverse
distance from its spectrum. Along the linear perturbation
the two circles of radius $1/4$ around $1/16$ and $1$
therefore stay free of spectrum, by the Neumann series.
The two discs keep multiplicities two and four.
A pairing must contain one pair of large eigenvalues with
product of modulus at least $9/16$ and one containing a small
one with product at most $(5/16)(5/4)=25/64$.
This contradicts (3). The whole closed ball is excluded.

## Obtaining the test from finitely many smooth profiles

Use [the Euclidean profile argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_joint_covariance_profiles_dec27.md)
on the scaled distributions with their means removed.
Only [translations](translations.md) and the four coordinate
[positive forms](positive_limit.md), including the unit, are
needed. In a unit chart choose real smooth cutoffs supported
in balls of radius $\delta=1/32$ at $-u/2,u/2$, equal to one
on the concentric half balls. For each pair of labels take
the cutoff times Fourier modes of period one with frequencies
$m,n\in\mathbb Z^4$. Resolve ties for their largest absolute
component $M$ by a fixed order. Use that axis $i$ and write
the two profiles as $\Theta_i f,g$. Let $[f,g]_i$ be the
connected reflected form. With $T_v$ translation in that axis,
$$
 [T_v f,T_w g]_i=[T_{(v+w)/2} f,T_{(v+w)/2}g]_i.
$$
Indeed remove the relative displacement by simultaneous
translation after reflection. Set $F(v)=\|T_v f\|_i^2$.
Derivatives exist by differentiating the smooth test.
Differentiation in both arguments and symmetric Taylor
expansion at $\pm\delta$ give
$$
 F^{(2j)}(v)=4^j\|T_v\partial_i^j f\|_i^2,\qquad
 \|\partial_i^j f\|_i^2\le
     \frac{(2j)!}{(2\delta)^{2j}}
             \frac{F(\delta)+F(-\delta)}2 .
$$
Every even coefficient and the remainder after degree $2j+1$
are nonnegative. All the displaced profiles stay strictly
within their prescribed halves.

Let $A_j$ be the maximum of one and both cutoff norms
in $C^{2j}$. For $M\ge2$ take $j=j(M)$ the largest
integer $1\le j\le\log M$ satisfying
$$
           2^j(1+(2\delta)^{-1})^j(2j)!\,A_j^2\le M^{j/4}.
$$
Use zero if none or $M<2$. Every fixed integer eventually
qualifies. For both individual profiles also allow up to $j$
derivatives on the cutoff alone. Sum the endpoint mean squares
above over this list, all label pairs and modes, with weight
$\max(1,M)^{-j/2}$, giving $\mathcal T$. This is a **finite**
list of smooth joint tests. In fact for each ordered label
pair sum the product kernels before evaluation. At derivative
order $h\le j$ each tensor costs $C_h(1+M)^{2h} A_j^2$,
with at most $C(1+M)^7(1+j)$ terms per shell.
The defining inequality and $j(M)\to\infty$ prove absolute
convergence in every smooth seminorm. The gap in the chosen
axis is at least $2(1/4-2\delta)$ on every such pair.
Use the corresponding connected expression also for the
means, which are constant at the limits.

For the cutoff $\chi$ on the side of largest frequency
and the exponential $v$ there use
$$
 \chi\partial_i^j v
 =\sum_{\substack{0\le h\le j\\\mathrm{Leibniz\ orders}}}
 (-1)^{j-h}\binom jh\partial_i^h((\partial_i^{j-h}\chi)v).
$$
The left side gives $(2\pi M)^j$ in modulus. Apply the
derivative inequality and Schwarz on each term. Each
endpoint mean square is at most $M^{j/2}\mathcal T$ for
$j>0$. Thus the localized Fourier coefficient has modulus
at most $M^{-j/4}\mathcal T$ for positive $j$ and at most
$\mathcal T$ otherwise. This proves a smooth density on the
smaller balls, with error in its central partial sum at
resolution $J\ge1$ bounded by $e_J\mathcal T$, where
$$
 e_J=\sum_{\substack{M>J\\\mathrm{Fourier\ shells}}}
       ((2M+1)^8-(2M-1)^8)M^{-j(M)/4}\ \longrightarrow\ 0.
$$
A finite computable upper bound tending to zero can replace
$e_J$. For example take a fixed integer $h>36$. Above the
larger of $e^h$ and
$[2^h(1+(2\delta)^{-1})^h(2h)!A_h^2]^{4/h}$
one has $j(M)\ge h$. Use
$(2M+1)^8-(2M-1)^8\le16(3M)^7$ and the integral
$16\cdot3^7 J^{8-h/4}/(h/4-8)$ for the tail there.

Let $Y_J$ be the four central Fourier sums after translating
and scaling their charts (transpose for reversed gaps), $Y_0$
the target tuple above and $\mathcal T_*$ the larger absolute
reading of $\mathcal T$ on the two scaled charts. With maximum
absolute entry norm take the statistic
$$
       I_J=\max(0,\ 1/128-\|Y_J-Y_0\|_{\max}-e_J\mathcal T_*).
                                                                    \tag{4}
$$
All measurements are on compact noncoincident physical tests.
If (3) holds almost everywhere, the exceptional sets on the
four edges still have zero measure on a product neighborhood
of the four vertices by Fubini. The proved continuity of
the pair densities and the ball exclusion imply $I_J=0$.
For a generalized Gaussian with tempered forward spectral
support the covariance is smooth at the positive time gaps
by the exponential time damping on its cone. For an underlying
distributional Euclidean Gaussian with ordinary local Wick
products by common smoothing apply the same argument to the
smoothed fields. A real reflection-equivariant mollifier of
sufficiently small radius preserves the reflection form on
the strict chart margins, and convolution preserves translations.
The smooth covariance gives (3) before removal of smoothing.
Continuity of (4) in the fixed joint tests gives zero in the
distributional limit. This second argument needs no multiplication
of arbitrary weak limits of singular kernels. See
[the generalized comparison §§4 and 7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/D11-fixed-Wick-witness-profile-and-generalized-Gaussian-dec27.md).

By (1) and (2) the readings $\mathcal T_*$ stay bounded and
the finite Fourier readings converge to those of the stated
free charts. Choose $J$ so the two limiting chart errors are
each below $1/1024$, **then** take one large finite interior
$q$ with its associated $p$ making the partial sums differ
from those limits by less than $1/1024$ and the actual
$e_J\mathcal T_*<2/1024$. Then $I_J>1/256$. This specifies
a fixed test by existence, without a numerical cutoff onset.
Freeze the six labels, matrices, profiles and lengths here.
Every level of the construction uses the same finite tuple
and continuous functional on it, evaluated by the prescribed
sums and integrals even before any density assertion.
Continuity through the [two limits](source_limit.md)
gives $I_J>1/512$ at all sufficiently large selected continuum
sides and $I_J>1/1024$ on each corresponding cutoff tail.
No uniform-in-side interchange is used.

## Gaussianity of the six fields themselves

For $\mathsf M_+,\mathsf M_-,\mathsf M_+,\mathsf M_-$ at
times $0,1,2,3$ on axis four, suppress $\pi^{-2}$ per
free spin line. A single color contributes $1/t^6$ to
a plus-minus pair at time gap $t$. With one color on all
four vertices the two opposite spin pairings give the
square of the determinant between even and odd times,
$$
 \det\begin{pmatrix}-1&-1/27\\ 1&-1\end{pmatrix}^2
             = (1+1/27)^2 .
$$
Indeed the two ordered slots are $12$ and $34$ with opposite
internal signs, and $\gamma_4 C^{-1}$ connects them in
two disjoint spin pairs. Reversal of both pairs fixes the
positive disconnected sign. The disconnected subtraction
on that color is $1+1/729$. A connected cycle forces all
four colors equal. Thus the connected fourth cumulant at
the comparison points is
$$
     \frac{d}{\pi^8}\big((1+1/27)^2-1-1/729\big)
             =\frac{2d}{27\pi^8}.
$$
Translate and shrink these points into a compact scaled box.
Choose nonnegative smooth unit-integral bumps on disjoint
sufficiently small neighborhoods. The free cumulant remains
strictly positive by continuity. By [the Wick comparison](wick.md)
on this list and its proper sublists with the same field
changes as for (1), the physical cumulant $\kappa_4$ is
nonzero at one fixed sufficiently small scale, which may
also be taken to be the preceding $r$ by increasing $q$
before freezing it. Any Gaussian law on the six labels
themselves has zero fourth cumulant. Thus $I_J|\kappa_4|$
excludes both comparisons and stays nonzero through the
ordered limits. A connected fourth cumulant alone would
not exclude elementary Wick fields.

Use one such finite test for every simple orbit, keeping
all of them on the same subsequence. For an orbit of
permuted copies one can inspect any fixed copy in the
parallel frame by averaging its **whole** test over the
components. The leading comparison on each copy is the
same, with its own dimension in place of the orbit sum.
This follows before projection in [the sector bound](short.md).
No interacting claim applies to Abelian or zero Lie
algebras. Their physical comparison is instead the
[free law with its actual returns](factors.md).
