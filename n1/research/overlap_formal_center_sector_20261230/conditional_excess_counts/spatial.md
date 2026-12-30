# Measuring the missing correlations in spatial coordinates

Work first with the matrix of [defects](defects.md) (C1).
The entire calculation also applies to the smaller matrix $E_2$
of [pencil](pencil.md), with its **own** clipped law and the
hard determinant. This is because the opposite Weyl space has a
Kramers structure and every step defining $E_2$ intertwines it.
The $Q$ rows are real on color in the P/bridge basis and scalar
in spin. Restrictions, orthogonal complements, powers and the polar
isometry in (P3) respect this structure, including on the kernel.
For this choice interpret all quantities below inside the coarse
calculation. By (P8) its signed and positive-part integrals both
agree with the fine ones to $o(1)$ in absolute units. Even (C4)
holds there. For the rank tail use $N_{E_2}(t^2)\le N_A(t^2)$
and the fixed-$t$ likelihood bound of (P5). For the endpoint
use exact zero matching. There is no assertion that high-order
moments of the two clipped laws agree.

Let $D_0$ denote the quaternion dimension, $3V$ or $3V/81$.
Use one paired Weyl coordinate per site and real color. Choose
the sign of chirality as in (C1). For the positive Hermitian
matrix $K$ of squared heights ($A$ or $E_2$ in pencil notation)
put
$$
 B(x)=\min(xI,(I-K/t^2)_+),\qquad 0\le x\le1 .
$$
This spectral matrix can depend on the whole gauge field.
The labels below are spatial coordinates, with no assumption
of local dependence. $B(x)$ here is unrelated to the binary
face field.

## 1. Gauge-invariant lists of occupations

For $S$ a set of paired coordinates let
$$
 M_T(S;x)=\mathbb E_{P^T_t}
      \left[\sqrt{\det_{\mathbb C}B(x)_{S,S}}\right],\qquad
 M_T(\varnothing;x)=1.                                               \tag{S1}
$$
Use the appropriate $t$ law throughout. Average each minor
inside the expectation over independent Haar rotations of the
real color frame at every site before restricting to $S$. This
makes the individual readings gauge invariant and invariant
under permutations of the three color labels. A signed permutation
of determinant one effects each such relabeling and the unused
signs cancel in the determinant. These auxiliary rotations
do not change the input ensemble. Spin frame signs also cancel.
The same averaging works at the cell roots on the coarse space.

For a self-adjoint quaternionic positive matrix $B$ the positive
square root in (S1) is its principal Moore determinant. In a
paired complex basis it equals the Pfaffian of the standard
block skew form times $B$ restricted to the indicated pairs,
normalized by the Pfaffian of the same block form. Indeed the
square agrees by the determinant identity and the orientation
follows on the positive line to the identity, then by continuity.
Expanding the Pfaffian with a paired diagonal variable for each
coordinate gives
$$
 F_T(z,x)=\sum_S(-z)^{|S|}M_T(S;x).                                 \tag{S2}
$$
For example at order two the minor is the product of the two
quaternion diagonals minus the squared quaternion norm of the
off-diagonal entry. All $M_T(S;\cdot)$ are increasing absolutely
continuous functions for nonempty $S$, vanishing at zero. This
uses spectral monotonicity in $x$, ordered eigenvalues under
compression and the polynomial Pfaffian formula on bounded
matrices. Empty products and boundary ties require no division.

Define $u_T$ recursively by
$$
 M_T(S)=\sum_{\pi\text{ partition of }S}\prod_{L\in\pi}u_T(L)
                    \quad(S\ne\varnothing).
$$
All functions of $x$ are in the norm of (C3). Thus for distinct
coordinates $i,j$, the connected pair
$u_T(\{i,j\})$ is the covariance of the diagonal terms **minus**
the expected squared off-diagonal norm, both including the common
frame average. Two small one-point intensities alone give no
decay in separation for this difference.

For translation-invariant restrictions the fine singleton norm
is $o(J/V)$ by (C4), translation of the corrected fields and
AP seams and the color average. The same holds on the coarse
space using translations by three sites. The total singleton
norm is exactly $\mathbb E\sum d_i(1)$. Thus the smallness of
each singleton uses existing inputs. Matching their sums to
absolute error $O(1)$ needs an additional comparison.

## 2. A finite spatial criterion

For a radius $R\ge1$ define
$$
       c_T(S)=(2R)^{|S|}\|u_T(S)\|,\quad
       \max_{i,T}\sum_{S\ni i} c_T(S)\le1/4.                        \tag{S3}
$$
The inequality in (S3) is an extra assumption. It concerns
only the two separate laws at $t$. Under (S3) with $R=1$,
$$
 D_+\ \le\ \sum_{S\ne\varnothing}
              2^{|S|}\|u_{\mathcal A}(S)-u_{\mathcal I}(S)\|          \tag{S4}
$$
for the chosen calculation, hence with an added $o(1)$ in
passing back from the coarse calculation. In particular the
right side may stay bounded even for diverging sums of the two
separate singleton intensities. One may also apply the argument
at $x=1$ using absolute values in place of derivative norms to
bound $|D|$ alone.

Here is a variant requiring few *cross*-sector comparisons. Take
$4\le R\le\beta^4$, $K_R$ as in (C8). Then
$$
 D_+\ \le\ \sum_{1\le|S|\le K_R}
       2^{|S|}\|u_{\mathcal A}(S)-u_{\mathcal I}(S)\|+o(1),            \tag{S5}
$$
still assuming (S3) for **all** nonempty $S$. For a sufficient
condition requiring no orders above $J_R$ even in a single
sector, use (S3) restricted to $|S|\le J_R$ together with
$$
      \sum_{1\le |S|\le J_R} c_T(S)\le J_R\log R/8
                 \qquad(T=\mathcal I,\mathcal A).                    \tag{S6}
$$
Then (S5) again holds. Conditions on the singleton term of
(S3), (S6) at this radius are automatic by (C4) and symmetry
when $R=o(\beta^4)$, and also when $R=\beta^4$ since
$J/V=O(\beta^{-4-1/100000})$. The connected terms of order
two and higher remain uncontrolled. Orders of comparison
in (S5) grow like $\log N/\log\beta$ for $R=\beta$.

### Proof

Let $U$ be any subset of paired coordinates. Define
$Z_U$ by summing products of $(-z)^{|S|}u(S)$ over all
unordered families of disjoint nonempty subsets of $U$,
including the empty family. The full polynomial is (S2).
This is the finite partition expansion. It works also with
the $u$ interpolated linearly between the two events, without
claiming that the intermediate values come from a probability
law. If truncating at $J_R$, set the larger $u$ equal to zero.
This changes no coefficient through that degree.

Use the norm $\sum_j R^j\|f_j\|$ on series $\sum_j f_j z^j$
with the function norm of (C3). For $i\in U$, separate the
families containing $i$ according to its unique block. Then
$$
   Z_U/Z_{U\setminus i}
    =1+\sum_{i\in S\subset U}(-z)^{|S|}u(S)
                             Z_{U\setminus S}/Z_{U\setminus i}.
$$
Here containment permits equality. Inductively each deletion
ratio $Z_{W\setminus i}/Z_W$ in smaller domains has norm
$\le2$, starting at $Z_\varnothing=1$. The difference from
one on the right has norm at most
$\tfrac12\sum_{S\ni i,S\subset U} c(S)\le1/8$ since the final
quotient uses $|S|-1$ deletions. The inverse series has norm
at most $8/7<2$. This proves the induction. The log of the
displayed ratio costs at most twice its difference norm.
Delete one coordinate at a time, counting each $S$ only at
its first deleted member. This proves
$$
       \sum_j R^j\|[z^j]\log Z_U\|
                  \le\sum_{\varnothing\ne S\subset U}c(S).
$$
For the two original endpoints the convergent real log is
the formal log at one since the deletion factors remain
positive there. With the truncation, use this conclusion
only through order $J_R$ and apply (C7)–(C8) by (S6).
Without truncation the right side is at most $D_0/4$,
so the sum of orders above $K_R$ at one costs $o(1)$ for
$R\ge4$ directly.

Along the linear interpolation, derivative with respect to
a block variable in $\log Z_U$ is
$(-z)^{|S|}Z_{U\setminus S}/Z_U$. Its norm at radius one
is at most $2^{|S|}$. Integrate the derivative and use the
triangle inequality. Truncating the resulting series through
$K_R$ can only decrease its norm and ignores all changes of
block variables above that degree. This proves (S4)–(S5) by
(C3). It also supplies (C9) from a bounded partial sum in (S5).

## 3. An explicit correlation test on a periodic metric

One way to check the high-order smallness is the following
tree estimate. Take any nonnegative symmetric envelope $w_{ij}$
with $\sum_j w_{ij}\le b$, on distinct coordinates, and suppose
for all required sets with $m=|S|\ge2$ that
$$
      \|u_T(S)\|\le a\sum_{\tau\text{ tree on }S}
                                \prod_{ij\in\tau}w_{ij}.            \tag{S7}
$$
For each fixed root the total over size $m$ is at most
$a\,m^{m-2}b^{m-1}/(m-1)!$. Order the other labels, extend
their sums by positivity to permit collisions, sum leaves to
the root, and use the labelled tree count. Since
$m^{m-2}/(m-1)!\le e^{m-1}$ for $m\ge2$, the total
nonsingleton cost in (S3) is at most
$$
               2R a\,\frac{2eRb}{1-2eRb}\quad(2eRb<1).
$$
For example, take $R=\beta$, $a\le C J/V$ and $b\le c/\beta$
with $c$ sufficiently small. The bound gives (S3) and (S6)
for the separate-law costs eventually, using the automatic
singleton bounds and $D_0\le3V$. For matching through $K_R$,
a bound of the form (S7) for the **difference** with
$a\le C/V$ and $b<1/(2e)$ bounded away from the endpoint,
together with singleton differences of norm at most $C/V$,
suffices for a bounded right side of (S5). The envelope may
depend on the periodic separations, with no prescribed rate
beyond the row sum. These numerical tolerances are examples
of sufficient estimates. They have not been derived for the
interacting spectrum. The test concerns the actual joint
Kramers minors under each hard determinant and does not
follow from decay of bare link correlations alone.
