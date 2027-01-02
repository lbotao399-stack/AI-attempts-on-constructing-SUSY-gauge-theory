# A fixed two-distance interaction measurement in four-space

OpenAI Codex, 2027-01-01. Additional D05 witness for D11.
Use [the exterior-square test](../../research/overlap_adjoint_20261205/overlap_joint_covariance_interaction_dec27.md)
and [the two Gaussian comparisons, §§6–7](../../research/overlap_adjoint_20261205/D11-fixed-Wick-witness-profile-and-generalized-Gaussian-dec27.md).
Here the six physical columns have no charged mixing. We take
both distances on the same plateau and compute the connected
four-point test on one time axis. This avoids any lower bound
for a prescribed flux region on a growing torus.

## 1. Fixed fields and a pair of scales

Use the second integration of common. Take the six physical
weight-three fields of tangent §1 in its signed basis with
extension §1 factor $a_0^{-3}h_0^2$. At every stage take
connected values by subtracting means. By identification §3
these are also fixed invertible combinations of the six
fields of the first integration. Their test lengths are in
the fitted physical units throughout. Let $W$ denote the
connected matrix on four-space. For fixed $q$ write
$D_q=\prod_{i<q}\Lambda_i$ with the matrices of tangent (1),
selected at both limits on this countable list. These are
positive diagonal matrices, scalar on the two chiral labels
together and on the four axial labels. They commute with
all coordinate reflections.

At interior $q$ as in short §1 put $r=a_q$. On separated
smooth compact tests in a unit ball one has
\[
 r^6 D_q W(rx,ry)D_q\longrightarrow
 \frac1{\pi^4|x-y|^6}
 \begin{pmatrix}8\begin{pmatrix}0&1\\1&0\end{pmatrix}&0\\
                     0&16(2nn^T-I)\end{pmatrix},\quad
                  n=(x-y)/|x-y| .                                \tag{1}
\]
Indeed the ordered inverse to $q$ on weight three is
$M_{0,q}^{-1}(h_q/h_0)^2D_q^{-1}$ by tangent (1).
Consequently the short label at $q$ on $h_q^2v$ equals
the physical one on $D_q v/r$, including the volume
normalization. The two test Jacobians give the sixth
power in (1). By wick (5) replacing the label by $e_q(v)$
changes the limiting comparison by $O(P_q^C\epsilon_q^2)$
using short (1)–(2). Means drop out. The two spin traces
are computed in ratio §4. The other entries vanish by
the two distinct charged characters and neutrality. This
gives (1) first on products. The bounds of wick (6) in
fixed derivative order extend it to joint tests by the
Fourier argument of whole §3 on a finite cover of the
separated support. On each fixed pair of scaled charts
the same argument gives the iterated limit from the
chosen common cutoff, including the delayed start.

Choose interior $q$ with $y_q$ near the square of the
entrance value of its plateau. Choose $p>q$ with $y_p$
nearest $2y_q$ there. Both interior buffers fit by common
§1 and the bounded increment at a fixed index. Write
$s=a_p$. By orders (1), orderstep and common §3,
$\beta_i/y_i\to27/33$ as $i\to\infty$ in the iterated
limits. Indeed the centers differ from the logarithmic
line by $O((1+\log y_i)^{.01})$, the allowed deviations
are $o(y_i)$, and the initial offset is fixed. Thus by
tangent (2)
\[
                   D_qD_p^{-1}\longrightarrow
                              \operatorname{diag}(I_2/2,I_4).
                                                                    \tag{2}
\]
The error there tends to zero also on the limiting
sequence since $n_q$ grows at least as $1/a_q$.
Use the **same** label multiplier $D_q$ also at $s$.
The mass block in (1) is then multiplied by $1/4$
at the smaller distance. These multipliers come from
the predetermined response matrices, independent of
the measurements in the test below.

## 2. From a density to a finite number of profiles

We give the estimate of [the profile argument](../../research/overlap_adjoint_20261205/overlap_joint_covariance_profiles_dec27.md)
to specify the measurement and its hypotheses. We only
need translation covariance of the pair distributions
and reflection positivity at four coordinate planes,
including the constant and the conjugate labels. These
hold by jetlimits §5 and planes, both after the cutoff
limit at sufficiently large period and on four-space.
The centered form is the same positive form on fields
with their means removed. No property of point values
at finite lattice spacing is assumed.

Put $u=(1,1,1,1)/2$. Take smooth real cutoffs in balls
of radius $\delta=1/32$ about $-u/2,u/2$, equal to one
on the concentric half balls. In either unit chart
use the two cutoffs times Fourier exponentials of
frequencies $m,n\in\mathbb Z^4$ with period one, and
all pairs of labels. For each such entry choose the axis
$i$ of a largest absolute frequency $M$, breaking ties
in a fixed order. Write the profiles as $\Theta_i f,g$
in the reflected form $[f,g]_i$ on the positive side.
If $T_v$ denotes translation by $v$ along this axis,
translation covariance gives
\[
     [T_v f,T_w g]_i=[T_{(v+w)/2}f,T_{(v+w)/2}g]_i .
\]
The translated supports stay on the required sides up
to distance $\delta$ in either direction. Thus for
$F(v)=\|T_v f\|_i^2$,
$F^{(2j)}(v)=4^j\|T_v\partial_i^j f\|_i^2$.
Taylor to order $2j+1$ at both endpoints about zero,
using positivity of the next even derivative, gives
\[
 \|\partial_i^j f\|_i\le
 \frac{\sqrt{(2j)!}}{(2\delta)^j}
                 ((F(\delta)+F(-\delta))/2)^{1/2}.                \tag{3}
\]
All differentiated objects here are smooth in the
translation parameter by differentiation of tests.

Let $A_l\ge1$ be the maximum of one and the two cutoff
$C^{2l}$ norms. For $M\ge2$ choose the largest integer
$1\le l\le\log M$ with
\[
 2^l(1+1/(2\delta))^l(2l)! A_l^2\le M^{l/4},
\]
taking zero if absent or $M<2$. Then $l=l(M)\to\infty$.
Include up to $l$ derivatives on each side's cutoff
alone in making the list of **individual** profiles
$f,g$ at each frequency pair. Let $T$ be the sum over
these profiles of the mean of the two endpoint squared
norms in (3), each weighted by $\max(1,M)^{-l/2}$.
It is a finite collection of smooth joint tests by
summing the tensors first for each pair of labels.
Indeed at fixed derivative order $j\le l$ each tensor
costs $C_j(1+M)^{2j}A_l^2$, with $O((1+M)^7(1+l))$
terms on the shell. The weight and the condition on
$A_l$ imply convergence at every order. The endpoint
pairs stay separated by at least $2(1/4-2\delta)$
in their chosen coordinate.

On the side of largest frequency apply
$\chi\partial_i^l v=\sum_{j=0}^l(-1)^{l-j}\binom lj
\partial_i^j((\partial_i^{l-j}\chi)v)$ to the exponential
$v$. The left side produces $(2\pi M)^l$ in modulus.
Use (3), the zero-order bound on the other side and
Cauchy–Schwarz. Each endpoint mean square is bounded
by $M^{l/2}T$. Thus the Fourier coefficient of the
localized distribution is at most $M^{-l/4}T$ for
$l>0$, and $T$ otherwise. The Fourier series gives
a smooth density near the center and the entrywise
error of its partial sum through $M=J\ge1$ is at most
\[
       e_J T,\qquad
       e_J=\sum_{M>J}((2M+1)^8-(2M-1)^8)M^{-l(M)/4}\to0.          \tag{4}
\]
This argument uses only finite charts, also for a
continuum cube. Negative gaps are obtained by transpose.
By (1)–(2) the two readings $T$ for the scaled pair
charts are bounded uniformly as $q$ grows. In particular
(1)–(2) pass to these central values by first fixing
$J$ and then using (4).

## 3. The full Wick comparison

At the four vertices $x_1=0,\ y_1=su,\ x_2=(r+s)u,\
y_2=ru$ take the pair matrices in order
$(x_1,y_1),(x_2,y_1),(x_2,y_2),(x_1,y_2)$.
Call them $A,B,C,D$, applying $D_q$ at **every**
vertex and multiplying the four pairs by
$s^6,r^6,s^6,r^6$ respectively. A single Gaussian
adjoint Majorana comparison at these local generators
has connected pair matrices before rescaling of form
\[
                -8 Z(x)\bigwedge^2 S(x,y) Z(y)^T .               \tag{5}
\]
The invariant spin contraction in colour is diagonal by
irreducibility. The internal pairing cancels the means.
The two remaining pairings have opposite signs and
trace the eight colours. The $Z$ can be arbitrary
six-by-six vertex mixing matrices. There is no other
positive local singlet below this weight, no linear
curvature singlet at this weight and no gauge field
in this prescribed six-dimensional stencil. Thus even
arbitrary spin matrices and numerical scalar shifts
in (5) allow the complete elementary Wick comparison
on this sublist.

Let $T_0=A\operatorname{adj}(B)C\operatorname{adj}(D)$ and
\[
 P=(\det T_0)^2(\operatorname{tr}T_0)^3-
                     (\operatorname{tr}\operatorname{adj}T_0)^3 .
\]
For invertible parameters $AB^{-1}CD^{-1}$ is similar
to a scalar times $\bigwedge^2 H$ for some four-by-four
matrix $H$, since both endpoint changes cancel on
each joining index. The six eigenvalues of this square
are pairwise products, paired into complements of
product $\det H$. Thus
$(\operatorname{tr}T_0)^3=\det(T_0)(\operatorname{tr}T_0^{-1})^3$
and $P=0$. By polynomial continuation this holds also
for all singular inputs. If (5) holds almost everywhere
on the separated pairs, pull back the four null exceptional
sets to the product of the four neighborhoods by Fubini
and use continuity of the measured densities to reach
the given tuple.

Write $B_r$ for the right side of (1) at unit separation
$u$ and $B_s$ for that matrix with its mass block
divided by four. The actual scaled tuple tends to
$(B_s,B_r^T,B_s^T,B_r)$ by §2. These are symmetric
invertible matrices. On the cycle $AB^{-1}CD^{-1}$
the limiting determinant is $b^2$ and the limiting
traces of the cycle and its inverse are $2b+4,2/b+4$
where $b=1/16$. Thus
\[
           (2b+4)^3-b^2(2/b+4)^3=-57375/512.
\]
This gives $P\ne0$ since the adjugates only scale
the invertible cycle by a nonzero scalar.

Let $d_P$ be distance to the zero set of $P$ in the
maximum absolute entry norm, $Y_J$ the four central
Fourier sums of §2 and $T_*$ the maximum of the two
absolute readings of $T$ there. The statistic
\[
                 I_J=\max(0,d_P(Y_J)-e_J T_*)
\]
is continuous in finitely many separated joint tests
and means. Use the same formula on the finite cutoffs.
It vanishes for any comparison (5) satisfying the
Euclidean test conditions of §2. At the limiting tuple
the distance is positive. Choose $J$ first so that twice
the uniform tail bound is less than one quarter of this
distance. Then choose one sufficiently large finite
$q$ with $p$ as specified. The statistic in four-space
has a positive margin. By whole §3 and continuity it
retains half this margin at all sufficiently large
retained continuum periods and one quarter on their
respective cutoff tails.

## 4. Gaussianity of the six labels themselves

At times $0,1,2,3$ on axis four take $M_+,M_-,M_+,M_-$
in that order. In the free short-distance comparison
the connected density there is $16/(27\pi^8)$.
Here is the colour calculation. Suppress $\pi^{-2}$
per spin line. A plus and minus bilinear at distance
$t$ in one colour have contraction $1/t^6$.
For all four in one colour the two independent spin
pairs give the square of the determinant with rows
at the even positions and columns at the odd ones,
entries $(t_i-t_j)^{-3}$. This follows by ordering
$X_1,X_2$ at plus and $X_3,X_4$ at minus, since
$\gamma_4 C^{-1}$ connects the two opposite pairs
with opposite signs. The overall sign is fixed by the
disconnected product on the two nearest pairs. The
determinant is $1+1/27$. Subtract $1+1/729$ and multiply
by eight since only a single colour can run around a
connected cycle. This gives the stated value. The
[ordered Pfaffian check](../checks/cycle.py) sums all
$8^4$ assignments and obtains the full and disconnected
values $47152/729$ and $46720/729$ in these units.

Translate and shrink these centers into the unit ball
and choose fixed nonnegative unit-integral smooth bumps
in disjoint sufficiently small neighborhoods. By
continuity and homogeneity the free connected pairing
is still nonzero. Use (6) of wick at an interior level
on this list and each proper sublist, with the same
fixed numerical changes of units as in §1. The physical
connected fourth cumulant $\kappa_4$ is therefore nonzero
at one fixed sufficiently small scale. Fix this scale
also. A Gaussian law on the six fields themselves has
zero fourth cumulant regardless of its covariance.
Thus $I_J|\kappa_4|$ excludes the union of these two
comparison classes and has a positive margin through
the ordered limits. This last conclusion uses both
factors. The argument proves persistence of this
additional test. It makes no assertion that the
separate surplus experiment at fixed unit period
remains bounded below as the side grows.
