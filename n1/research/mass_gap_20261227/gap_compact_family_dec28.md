# One positive mass threshold across a compact interval of reference displacements

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Input 1aded38dcb04fc8e057c3d4d340f69cdafd7acda. Adjoint overlap and the Xu application.

## 1. Statement with its hypotheses

Use the hypotheses and scales of
[Interval §§1–4](gap_common_interval_dec28.md), including
the construction and [November estimates](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
used by Application. Keep the estimates and identities of the
works in the input table with their hypotheses. The estimates
we use before the gap concern local words, fixed tests and
operators with energy weights. In particular we require no
continuity of a sector, clustering rate or lower spectral
bound at a limiting value of a parameter.

The physical measure is A of Interval. Use periodic $SU(2)$
links, zero angle, trivial imposed center, the fixed collar,
one adjoint Majorana half-overlap with antiperiodic spin in
all four directions, the positive exponent, the original
orientation, full saturated insertions and the one physical
normalization. The bare mass is zero. Use the local Ward
calibration and the fit $\beta_0^1=x+\delta$ at the original
reference. Keep $x,n_0,L$, the unit of physical length and
the schedule fixed. Use the compact interval
$J\Subset\operatorname{int}[C_1,R_x/8]$ of Interval (1).
Keep its choice of the joint cutoff limits at fixed periods,
including the countable synchronization in §4. The period
limit may still be chosen along subsequences.

**Theorem.** For such a family of selected states
$\omega_\delta$, one for each $\delta\in J$, there is a **single**
$d>0$ with the following properties for every $\delta\in J$.

* In the reconstructed theory,
  $1_{[0,d]}(H)=\mathsf E$ where $\mathsf E$ is the projection
  onto all invariant vectors.
* There is a set $S_\delta$ of full measure in the sector
  decomposition of this theory. For every $\lambda\in S_\delta$,
  $$
         1_{[0,d]}(H_\lambda)
                      =|\Omega_\lambda\rangle\langle\Omega_\lambda|.
    \tag{1}
  $$
  The space here is the physical space of Sectors, with
  both parities. In particular one can take a pure vacuum
  of either sign of the chiral expectation.
* In both assertions, the joint spectral measure has support
  in
  $$
     \{0\}\cup\{p:\ p^0\ge0,\quad(p^0)^2-|\mathbf p|^2\ge d^2\}.
    \tag{2}
  $$

The statement concerns the theory at each displacement
separately. There is no disintegration over the interval,
no claim about every possible choice of physical limits,
and no estimate here on what happens when the initial
reference $x$ tends to infinity.

**Strategy.** If there is no common threshold, select
successively worse sectors and use Interval §5 for their
*original* states. We will show that on a subsequence the
inputs of Cutoffs admit common estimates. Its proof then
gives a positive threshold for this whole subsequence.
This uses neither a limit of the offending sectors nor a
passage of a gap through weak convergence. For example,
in a Hilbert space with a vacuum and one additional
eigenvalue $1/j$, a fixed probe can give that level weight
$1/j^2$. Its two-point function can lose all evidence for
the level in the limit.

## 2. Coordinates on a sequence of physical states

Take any sequence of the states. By Interval §5 extract a
subsequence with the diagonal limit there. Write $\omega_i$
for the subsequence and $\omega_*$ for the resulting
four-space limit. A displacement may occur more than once.
All are obtained from the actual A hierarchy in the given
units. For the limit one is allowed to vary the displacement
between the periods, as explained in Interval. We need
convergence on fixed separated tests and the uniform local
test bounds in that result. We will only need the local
field identities for $\omega_*$. In particular no assertion
about its small-energy spectral measures is used.

### A filtration and a finite list of tests

Take the centered spaces $\mathcal V_u$ of Symmetry,
including the derivative labels, separately for each
parity. For a finite list take a single sufficiently late
reference $r$ for all orders needed, as in Symmetry §1.
Moving each original reference there uses finite products
in Columns (7) with the fixed spacing factors of Short §1.
The step matrices and their inverses have common bounds
at those finitely many levels by Columns §4. Include their
limits in the fixed data of Interval. These changes preserve
the filtration and commute with the derivative labels.
Use the quotient
$\mathcal Q_u(i)=\mathcal V_u/\mathcal N_u(i)$ for $\omega_i$.
Adjoin constants separately. At any fixed finite order $U$,
the dimension of every filtered quotient at and below $U$
is the same as at $*$ by Interval §5, item 3. The projections
onto the null spaces converge. The inclusions here use the
same families of tests, hence
$\mathcal N_U(i)\cap\mathcal V_u=\mathcal N_u(i)$. In this
discussion $i$ can also have value $*$.

Select representatives at $*$ in increasing weight as in
Expansion §6. Their images are independent in the nearby
quotients since the Gram determinant after orthogonal
projection onto $\mathcal N_U(i)^\perp$ has positive limit.
The first representatives through $u$ already give
$\dim\mathcal Q_u(i)$ vectors there. Thus on a tail **the
same representatives** split all these filtrations. Write
$\Pi_i$ for projection onto their span along the null space.
The maps converge in the fixed coordinates and do not raise
weight. In particular
$$
   |V_u|\le A r^{u-\kappa}\ \ (u\le U),\quad 0<r\le1
   \quad\Longrightarrow\quad
   |(\Pi_i V)_u|\le C A r^{u-\kappa}.
 \tag{3}
$$
Indeed the contributing input weights are at least $u$.
Constants in this paper can depend on the sequence after
extraction and on the orders, tests and margins fixed in
the estimate.

For each of the finitely many output spaces in use, choose
pairs $(g_j,W_j)$ as in Expansion §6 at $*$. Take $W_j$
away from $\operatorname{supp}g_j$. For centered fields
the numbers
$$
    L_i(V)_j=\omega_i\big(\overline O_i(V;g_j) W_j\big)
 \tag{4}
$$
separate the quotient at $*$ by the definition of the
null fields. They may be chosen from smooth separated
tests, fixing the labels in the original coordinate spaces.
Use as many independent rows as the dimension. For the
identity summand also take the vacuum test with a profile
of integral one. Empty centered spaces require no inverse.
The resulting square matrices converge, so their least
singular values have a positive lower bound on a tail.
The same positive separation margin works throughout.
If a test of an element of a larger space is needed take
a new finite list at that order. All these choices can
precede taking any sector.

On those coordinates the inclusions and the center
derivatives $\partial_\mu$ converge. They are induced by
fixed linear maps, in particular $-e_\mu$ for differentiation.
The projected adjoint, reflection and discrete charge actions
have this property as well. They come from the same fixed
actions on the representatives, with their physical
conjugations. Conjugate-linear maps can equivalently be
treated over the reals. In this reasoning convergence is
only asserted at **fixed** orders. It does not prescribe
an onset common to arbitrarily high orders.

### Determining the charge and spin matrices in order

We record the normalizations because inverting a flux
relation in ill-conditioned coordinates could lose all
uniform estimates. Label the two odd currents by $J,\bar J$,
the axial current by $R$, the symmetric stress by $\Theta$.
Here $J$ with a spinor or field argument always denotes the
current. Write $a$ for the positive algebra coefficient of
Algebra, also denoted by $\mathfrak c$ in Curl, and
$r,\bar r$ for its two anomaly coefficients. They may all
depend on the theory. Keep one choice of spin bridges and
orientation.

1. The classes of $\varphi,\bar\varphi,J,\bar J$ converge.
   For the bilinears use the limiting matrix of Witness
   (15) and the choice $\mathsf M_+,\mathsf M_-$ in Algebra
   §3. For the current use the unit vectors after Current
   (16)–(18) with their reflected partners. All these
   coordinates are included in Interval §5. Transfer them
   by the graph in Interval (12). The graph limit there
   identifies their images in the quotient, even if lifts
   before taking the quotient grow without bound. The
   vectors have precisely the normalizations of the
   theory at $*$. By Vacuum, proof of Lemma 7, and the
   bounded deficits of Interval (4), $a_i\to a_*>0$.
   Equivalently, take the mixed bracket on a fixed
   nonzero derivative of a bilinear after step 2 below
   and read the coefficient by one row nonzero at $*$.
2. Apply the charge equations of Symmetry (1)–(2) against
   (4) at the output order. For an input $V$, the $j$th
   reading of $\mathsf Q_{\alpha,i}V$ is
   $$
       \omega_i\big(J_{\mu\alpha,i}(\partial_\mu f_j)
                     \overline O_i(V;g_j)W_j\big).
     \tag{5}
   $$
   Choose $f_j=1$ near $\operatorname{supp}g_j$ with
   support away from $W_j$. There is no constant term
   by zero vacuum energy and Symmetry, Theorem 2(a).
   For the reflected flux use its own current and the
   same ordering. These are separated readings, with
   fixed test functions, also at $*$. Inverting $L_i$
   gives convergence of both charge matrices. This
   includes all shifts by $1/2$ at the finitely many
   orders being used.
3. Put $\Lambda=\mathsf Q\varphi$ and
   $\bar\Lambda=\bar{\mathsf Q}\bar\varphi$ in spinor
   notation. Neither vanishes at $*$, by Algebra §3.
   The antisymmetrizations of $J,\bar J$ in Algebra
   (17) are $r\epsilon\bar\Lambda,\bar r\epsilon\Lambda$.
   These are contractions on the displayed current
   indices, independent of a choice of basis in the
   local field representation. Take a linear functional
   nonzero on each corresponding denominator at $*$.
   It follows that $r_i\to r_*$ and $\bar r_i\to\bar r_*$.
   Both limits are nonzero by Algebra, Theorem 3 applied
   to the older theory of Interval §5. Thus
   $$
         a_i+a_i^{-1}+|r_i|+|r_i|^{-1}
                      +|\bar r_i|+|\bar r_i|^{-1}\le C .
     \tag{6}
   $$
4. Let $R^0$ be the reference neutral vector bilinear
   in the older coordinates, transported to the
   quotient. It converges by the same graph argument.
   The field $R$ is a scalar multiple $t R^0$ with
   the same scalar on all four components. Algebra (17)
   fixes $t$ by
   $$
      t\,\mathsf Q_\alpha R^0_{\beta\dot\beta}
        =J_{\beta\dot\beta\alpha}
                 -\tfrac43 r\,\epsilon_{\alpha\beta}
                              \bar\Lambda_{\dot\beta}.
     \tag{7}
   $$
   At $*$ the symmetric part in $\alpha,\beta$ on the
   right is nonzero by Step 1 of the proof of Algebra,
   Theorem 2. Hence a component and a row can be fixed
   at $*$ to recover $t$ with denominator bounded away
   from zero on a tail. This proves convergence of $R$.
   Now invert the constant spin-vector bridge in the
   equation for $\bar{\mathsf Q}_{\dot\alpha}J_{\mu\alpha}$
   of Algebra (17), divide by $a$ and subtract
   $\mathcal C^1/2+\varsigma\mathcal C^3/4$. These
   improvements are fixed linear combinations of first
   derivatives of $R$. Thus $\Theta_i\to\Theta_*$.
   The equalities on the centered scheduled fields
   are those transported in Application §2.
5. Use the rotation equation of Symmetry (2) in the
   same rows as in (5). Its shell now contains $\Theta$
   and the known orbital correction is the reading of
   $V$ on $L_{\rho\sigma}g_j$. Thus the six infinitesimal
   matrices converge. Their exponentials converge
   uniformly on bounded parameter sets. A neighborhood
   of the identity of $\mathrm{Spin}(4)$ is covered by
   exponentials from a bounded set. Finitely many products
   of such neighborhoods cover this compact connected
   group. This proves uniform convergence of $D_i$ and
   their inverses on the group. The argument also gives
   convergence on compact sets of the continued boost
   parameters.

For clarity, one can realize all spin and multiplicity
coordinates at once. With $G=\mathrm{Spin}(4)$, normalized
Haar measure and the preceding common coordinates, set
$$
      S_i=\int_G D_i(g)D_*(g)^{-1}\,dg.
  \tag{8}
$$
Then $S_i\to1$ and $D_i(g)S_i=S_iD_*(g)$ by left
invariance. Include the four discrete charges in this
average by taking the product with $\mathbb Z/4$.
The charge action commutes with rotations by Ring §1
and the charge-neutral stress flux. Hence $S_i$ is a
bounded isomorphism with bounded inverse on a tail,
respecting the filtration when formed on the largest
space of either parity. It also intertwines the
complexified infinitesimal actions. In particular large
rapidity estimates on weight vectors use the fixed
characters in spin coordinates. They incur no factors
from exponentiating small errors in generators at
unbounded rapidity. This distinguishes the estimate
needed for boosts from convergence on each compact set.

The line of Curl, Theorem 1(a) now has a basis transported
by (8). The image of its basis vector under
$q=\bar{\mathsf Q}_-$ is nonzero at $*$ by part (b).
The equation $q B_*=p_1a_{2+}-p_2a_{1+}$ of Curl,
part (c), fixes the **field** denoted there by $B_*$
(the star in this symbol is part of its name). Its
coefficients are uniformly bounded by the same one-row
argument. Indeed the right side is bounded by (6),
(7) and Radial (1). Descent (2) then bounds all other
components of $b$ in the required frames.

## 3. Checking the operator estimates along this sequence

Here we justify which constants of the local theorems
are common. Mere convergence on fixed tests would give
no uniform estimate on shrinking supports.

**Claim.** Fix the products of Radial (7), one
$0<\eta<1$, finitely many derivatives or charge operations,
and the finite orders used in their expansion. For the
states on a tail the following choices work.

* The exponents and constants of Operators (5) on bounded
  sets in these finite-dimensional spaces are common, for
  each specified output graph power. This includes
  the polynomial estimates of Energy (6) on its short
  range. Use Descent §3 for the corresponding graph
  estimates on common time smears at fixed separated
  spatial points and on compact sets of these configurations
  above that range.
* The expansion of these products in the original states,
  including the scalar expectation, can be chosen
  equivariantly with the estimates of Expansion (2) and
  Energy (5) on one range $0<r\le r_0$. The constants
  are common for bounded configurations with scaled
  pairwise distances bounded below by a positive constant.
  Here each $r$ uses its own coefficients in each theory.

We give the dependence in the proofs, retaining their
orders of limits.

**Before taking the quotient.** The reference spacings
$a_s$ here are those of the second integration. In
Operators §2 the pre-ratio orders and constants, $M_{0,l}$,
the polynomials $p_l$, windows, slot weights, ratio steps
and threshold for choosing $l_0$ all belong to the common
schedule. The fixed references and the columns at bounded
initial levels have the bounds of §2 above. The variable
bare fit in the later steps stays in the same allowed
bands by Interval §3. Conversions from physical units
have the common upper and lower factors of Interval §5.
The final per-volume cost in the many-field estimate
uses the common denominator bound at level zero of the
second integration, Interval (9). Consequently the
$\exp(C d_{\rm box}^4)$ in that estimate uses one $C$
on the chosen periods. Here $d_{\rm box}$ is a side,
distinct from the threshold in (1).

The same observations apply to the cluster estimates.
In Expansion §§2–4 the interior levels, $q(r)$, neighboring
level ratios, the factors $\Xi_q$ and the absorptions
(5)–(7) use only this schedule. The bounds and onsets for
the arrays in Lemmas 1 and 2 use fixed orders, support
parameters and the step estimates. The inverse in Lemma 3
is at the level of labels, with
$|\ell(d')|\ge\Xi_q^{-1}|d'|$ on its coefficient vector
$d'$. The estimates in its proof use Generation, Lemma 1,
the free triangular moment map for a **fixed** unit-integral
profile $\psi$ and the short-distance errors on the
interior levels. The bound on that free inverse depends
only on the fixed moment data. Thus the loss at this
step is the same power of $\Xi_q$ before absorption.
In particular the use of a unit vector in the proof
does not require a lower bound on a physical two-point
function at scale $a_q$.

The many-cluster extension in Energy, Proposition 1
uses the same sums on covers and the same final density
bound. In (12) there the loss in the separation
$\varepsilon$ per cluster of $k$ letters is at most
$\varepsilon^{-30k-3(\varpi_1+1)}$ times the displayed
scale factors and a constant. The orders are fixed.
The single-label centering estimates use Short and the
same local test bounds. These arguments give common
constants for the label costs, Expansion (20) and the
reflection bounds for the cells without end vectors.
The estimates with fixed distant test words may depend
on those tests. We need only bounded classes with fixed
margins as in Expansion §1, including the finite lists
(4). A cutoff onset for a period, a word or a reflected
array can be arbitrarily late. Each finite inequality
is used after that onset before taking its limits.

**Point insertions and inverses.** Fix finite orders
including the larger ones in Expansion, Proposition 3 and
Energy, Lemmas 2 and 3. For (21) of Expansion apply
(3) to the output and (4) to the difference of the
projected map $T'_n$ and the identity. Integrating at a
fixed test replaces its profile by the test up to
$O(a_n)$ in any of the finitely many norms, with
common constants. Thus for a unit input of weight $u$
$$
   \big|(T'_n-1)V\big|
       \le C a_n^{1-2\epsilon}
                       \big(1+\big|(T'_n-1)V\big|\big).
 \tag{9}
$$
Here $\epsilon=1/100$ is fixed in Expansion §2 and
Energy §2. Absorb at one interior onset. Choose only
the adjustable losses $\epsilon'$ sufficiently small
for the fixed final $\eta$. In passing to the expansion
at order $\varpi$, first keep order $\varpi+1$ as in
the proof of Expansion, Theorem 1, and Energy, Lemma 3.
This buys a full power before the fixed $2\epsilon$
or $3\epsilon$ losses in the preliminary estimates.
Dropping the highest weight after inversion uses its
coefficient estimate with the adjustable loss. For a raising block with
output $u'>u$ also use the bound
$C a_n^{u'-u-\epsilon'}$ of (21). This gives (22)
there for the map and inverse, with the prescribed small
loss. Indeed a product of $m$ differences costs at most
$C^m a_n^{m(1-2\epsilon)}$ and also at most
$C^m a_n^{u'-u-m\epsilon'}$ up to the fixed dimension
factor absorbed in $C^m$. Sum the latter bound only for
$m$ at most twice the maximal order, choosing $\epsilon'$
small enough first. The rest is a geometric tail by the
first bound. The products over interior levels are
bounded since $\sum a_n^{1-2\epsilon}<\infty$.

Consequently the sums for fine labels, in particular
Expansion (25), have common bounds. Point limits can be
taken at fixed $r$. The canonical representative in
Expansion (26) uses precisely (4) and its bounded inverse.
If a vector from a different choice satisfies (2), their
difference in the quotient is bounded by the error in
that equation times a common constant by integrating
against the same finite list. These arguments work for
the larger orders needed when all the points are
smoothed before passing to the limit. For instance in
Energy, Lemma 3 the constants with a subscript $r$ on
the fine-label tail need only be finite at that $r$ in
the individual theory. The integer $m_0(r)$ is used
to put the error below $r^{\varpi+1-\bar\sigma-\epsilon'}$
before sending $m$ to infinity. The bound on the vector
$E$ there uses the common inverse at order $\varpi+1$.
No rate uniform in $r$ for passage to that limit has
been assumed.

**From cells to graph norms.** In Energy (13) the
volume cost disappears into a fixed cost per cell after
reflection and taking the root of order equal to the
number of cells. The bound for a translated product at
each location uses the same costs by the preceding
paragraph. There is no need for a common bound on
the cells containing a piece of an end vector $[F]$.
For example (17) there gives the estimate on the
$2n$-factor column by
$$
 C_{F,t,\mathcal Y,i}\ C^{8nt+2}\,
                   \kappa^{2n-n'},\qquad
             0\le n'\le C_{F,t}.
 \tag{10}
$$
Here $\kappa$ is the cost of one inserted expression
or its reflection. At each fixed $i,t$ first take the
root in (17) and let $n=2^j\to\infty$.
For $\kappa>0$ the factor in the operator norm is at
most $C^{4t}\kappa$, enlarging $C\ge1$. One can add
an arbitrary positive amount to a zero upper cost.
The dependence on the end vector has disappeared.
The same reasoning in Operators, Proposition 2 gives
the common single-field heat bound. The passage to
(5) of Operators uses only these powers, the spectral
calculus and test derivatives. Repeating it gives the
corresponding product and graph estimates. In particular
the exponent at a fixed field order does not increase
with the theory.

For the cluster remainder $\mathcal R_r$, use Energy
(3), (6), (18) and (19). With $\beta(t)$ its heat
sandwich norm we have
$$
 \begin{aligned}
  \beta(t)&\le C(rt)^{-K_1} &&(0<t\le1),\\
  \beta(t)&\le C t^{-K}r^{\varpi+1-\bar\sigma-\epsilon'}
                 &&(r^{1/6}\le t\le1).
 \end{aligned}
 \tag{11}
$$
The constants are common by (9)–(10) and the preceding
cell estimates, also for adjoints. For integer $l>K,K_1$,
integration at the smaller of the two heat times costs
at most
$$
 C_l\left(r^{\varpi+1-\bar\sigma-\epsilon'}
                      +r^{-K_1+(l-K_1)/6}\right).
$$
Take $l\ge7K_1+6(\varpi+1)$. This proves the claim for
powers of $1+H$. Averaging as in Energy (20) gives
equivariant local coefficients. The averaged vectors
satisfy Expansion (2) with a common constant by rotated
test bounds and (8). They differ from the first choice
by at most the size of the error, by (4). Energy (6)
on a single point and the same heat integration then
preserve the claim. One can also average under site
exchange with its parity sign and under the finite
charge group as in Radial §2.

## 4. A common choice of the descent estimates

We check the three conditions of Radial §5, in the
original spaces, on the tail obtained above.

* For the four rows $\Phi,U,T,Z$ of Radial (7) use the
  retained orders $6,13/2,5,6$, respectively. Including
  the explicit displacements, the power of the error
  is $1-\eta$ in each row by §3. The variation
  $V^{\rm loc}=q'T^{\rm loc}$ costs at most half an energy
  power on either side, since the charge norms on a
  band $[0,L]$ are at most $C\sqrt L$ by (6) and the
  sector algebra. A center derivative costs one power by
  the forward cone. Thus Radial (9) holds with a common
  exponent $l$, increased for all the fixed operations.
  In particular the integral errors from zero to $b$
  have norm at most
  $$
          C_\eta\int_0^b r^{1-\eta}\,\frac{dr}{r}
                 = C_\eta\,\frac{b^{1-\eta}}{1-\eta}.
    \tag{12}
  $$
  The estimates apply to all the finitely many frames
  chosen for transfer recovery and their adjoints. By
  (8), the same coefficients work under transport in
  the indicated spin representations.
* The detection in Radial, Lemma 1 uses (4). Choose
  $r_0$ within the finitely many test margins after
  allowance for the displacements. Use $b=r_0$ in this
  paragraph. The local subtractions vanish for $r>r_0$
  in the radial integrals. At $b$ the readings of the
  local coefficients are bounded by Expansion (2),
  (26) and §3. The scalar product terms at that $b$
  are bounded by the same separated estimates, or by
  Energy (6) on the vacuum for spatial products. Beside
  the distant tests, the errors have the common bound from
  Expansion (2), also for $q$ on a product by moving its
  shell to the other fixed fields in the Ward identity.
  Their variations have bounded coordinates by (5).
  Derivatives of the center can be moved to the test.
  This gives the fixed-$b$ estimates and the bounds on
  shrinking tails beside those tests. Radial (11)–(12)
  therefore give bounded centered local coefficients
  $H_w,G_{w,\mu}$ in the spaces at orders $6,13/2$.
* In the coordinates of (8), the left spin, right
  weight and discrete charge sectors are fixed. The
  complexes used to solve Radial (13) and (15) at
  those two middle orders have convergent matrices
  through order seven by (5). At the diagonal limit
  the middle kernel equals the preceding image. For
  the left scalar of $H_w$ the sector is $(0;0;0)$ at
  order six and this is Ring, Theorem 1(b). For the
  other summands and for $G_{w,n}-\partial_nY_w$ the
  left spin is nonzero and this is part (a). In each
  case project a primitive to the appropriate right
  weight and discrete charge using the shifts of $q$.
  These facts also hold in every row. In particular
  there is no extrapolation of exactness from a dense
  set of parameters. Write $D_i^-,D_i^+$ for the maps
  into and out of one such middle space, using fixed
  Hermitian norms in the transported coordinates.
  For a nonzero middle space
  $$
        D_i^-(D_i^-)^*+(D_i^+)^*D_i^+\ \ge\ c\,1
            \qquad(c>0)
    \tag{13}
  $$
  on a tail, by positive definiteness at $*$ and
  matrix convergence. As in Radial (18), left
  multiplication of the inverse by $(D_i^-)^*$ gives
  a bounded right inverse on the closed elements.
  This bound is on the solution map. It requires
  no prior convergence of the input $H_w$ or $G_{w,n}$.

These verifications give the uniform version of Radial
(3)–(4), including (14)–(17) there. We use the simultaneous
choice linear in the plus column on the low right-spin
copies. This is needed to cancel a gradient. Higher
components can vary with $w$ and can have **both**
spins nonzero. They will be estimated separately.

### Passage to the sectors

For each state, before testing its gap, fix a full
measure set by Application §2, Sectors, Theorems 3–4,
Uniform §1 and the countable limit in Radial §4.
Here are details about simultaneity. Start with bases
in the finite-dimensional filtered spaces at each of the
countably many orders. Impose the identities on compact
rational boxes, countable dense sets of smooth tests,
word lengths, positive rational margins and fixed compact
ranges of separated positions. Use the bounded operators
after energy powers, with a countable total family for
each decomposition. Extend to all compact tests and
strict margins by Operators (5). For separated point
products first keep both outer energies bounded, use
time smearing and the high-transfer tail estimate of
Descent §3, then remove the band restriction with extra
input powers. On closed subintervals of positive
separation the convergence is uniform in the positions.
The continuous coefficients in §3 and density therefore
pass the bound to the separated forms on one full set,
as in Uniform §1. Use an increasing exhaustion of these
subintervals. Integrals at zero then use (12).
Lorentz transformations on fixed bounded sets of
parameters use covariance, and all finite parameters
are covered by a countable exhaustion. All requirements
can be imposed separately in each original theory.
There is no intersection of uncountably many sets in
one probability space.

On these sets the local bounds are inherited with
the original constants. Sectors, Theorem 3 gives the
forward spectrum, the charge algebra, cyclicity of
the local polynomial domain and scalar commutant.
The energy-smooth graph cores follow also by time
convolution as in Descent §1. The constant in the
chiral relation satisfies
$$
       0<\gamma\le\xi_i\le C,\qquad
       v_{i,\lambda}^2=\xi_i .
 \tag{14}
$$
For the lower bound use Interval (2). For the upper
bound evaluate the separated two-point function
against two fixed profiles of integral one and
disjoint supports. Their pairing is $\xi_i$ and is
bounded by convergence in §2. The last equality
follows from (12) and the chiral identity by Radial §4.
Both signs have sector measure $1/2$ by Sectors,
Theorem 4(c). In the assertion about pure vacua,
purity is with respect to the physical field algebra
of that reconstruction. Explicitly, if a positive functional
$\rho$ on the sector polynomial algebra is dominated by
a multiple of the vacuum functional, the form
$\rho(B^*A)$ on $B\Omega_\lambda,A\Omega_\lambda$ is
well defined and bounded by Cauchy–Schwarz. Its bounded
positive representing operator satisfies the weak
commutation relation of Sectors, Theorem 2(c), since
$\rho(B^*XA)=\rho((X^*B)^*A)$. By its sector version
in the uniqueness proof of Theorem 3 this operator is
scalar. Hence every such $\rho$ is proportional to
the vacuum functional, proving purity.

We spell out a uniform approximation used below.
At fixed separated sites a compact common time smear
of a product, or a charge variation or adjoint of it,
can be approximated between graph powers by finite
sums of products of smooth local smears. The estimates
of Uniform §1 apply uniformly here. On bounded outer
bands, a sufficiently large intermediate transfer
forces a lowering factor. The time kernels beyond a
fixed spacelike margin have arbitrarily high decay
in that transfer. Moving the lowering factor through
the other insertions thus costs a summable tail by
the polynomial bounds of §3. On finitely many bands
mollification is uniform by the bounded energies and
translations. Extra graph powers control both outer
tails after time smearing. This approximation works
on a compact interval of positive separations.
For the radial segment first make (12) small.
A fixed cutoff then suffices in each of these
operations for a prescribed tolerance, for the whole
tail of states.

In particular the approximation may be taken with
common bounds for the norms of its test functions
and the number of terms, even when the scalar
coefficients vary. One way to see the last point
is to approximate the **fields** on the compact
interval on a finite grid. For band-limited factors
the position dependence is Lipschitz with bound
controlled by the retained energies, and the high
tails have already been removed. For the local
subtractions the basis fields stay fixed while
their coefficients are integrated exactly over the
grid cells. On the truncated interval the absolute
integrals are bounded by §3, (6) and (13). Thus no
uniform convergence of oscillating coefficient
functions on this interval is needed. A finite
smooth joint test can be approximated by tensor
tests on a slightly larger fixed box using Fourier
series with a cutoff. Uniform seminorm bounds follow
by taking enough derivatives first. All localizations
can be kept within the prescribed slight enlargement.
Together with (8) this gives for the compactly smeared
vacuum vectors $\psi_{i,\lambda}$ in use and for their
adjoint columns
$$
       \lim_{\alpha\downarrow0}
       \sup_{i,\lambda}\ \sup_{\angle g\le\alpha}
           \|(U_{i,\lambda}(g)-1)\psi_{i,\lambda}\|=0
 \tag{15}
$$
for spatial rotations near the identity. Indeed for
a finite approximant this follows from the smooth
test bounds and the spin matrices. For the error
use unitarity and twice the approximation tolerance.
The supremum is over the selected tail and its good
sectors at fixed smear parameters.

## 5. The threshold cannot shrink to zero on the selected family

For this section use $L$ for an energy-band multiplier.
The lattice step ratio has already been fixed. Write
$\sigma=\varphi-v$ in each sector. The real improved
tensor of Sector (3)–(4) will be denoted by $D$,
and $B(e)$ is the maximum of the norms of its point
components between projections $P_e=1_{[0,e]}(H_\lambda)$.
The odd curl components are denoted by $C_a$, including
a fixed finite spanning set of polarizations. Both
chiralities and adjoints are retained.

### Inputs on a tail of the sequence

The estimates of Separation §§1–2 apply with common
constants. On bounded bands (2) there uses only the
support radius and band norms of the smear and its
adjoint. For the subtraction of the scalar of an even
product in (3) the limit of spatial averages is taken
in each individual sector. The constant after this
step uses the quantitative estimate before taking
that limit, hence needs no common rate of spatial
averaging. The charge squares are translation
generators along a fixed spanning list of null
directions up to the common algebra convention
and the positive factor $a_i$. Normalize the
corresponding real charges by $a_i^{-1/2}$ when using
these squares. The constants in both directions of
this change are bounded by (6).

At low physical energy $x$ the estimates of Descent
§4 give the following powers in $\|P_x\,\cdot\,P_x\|$.
Here $x$ is a band edge, unrelated to the initial
reference.
$$
 \begin{array}{c|cccc}
   \text{field}&R&\sigma&a_\mu&b_{\nu\mu}\\ \hline
   \text{power of }x&2&2&5/2&3
 \end{array}
 \tag{16}
$$
Indeed (8) gives bounded coordinates for resolving the
fields into spin types. The orbit of the extreme
component over each of the open sets used in Separation
§2 spans in the fixed model for that type. Use a finite
basis from that orbit and transport it by (8). There
are only finitely many types at the orders used. This
gives the point-field estimates for $R$ and the
spin-two primitive. Nonscalar vacuum values vanish.
For $\sigma$ divide $q a_n=\partial_n\varphi$ on a
transfer patch as in Descent (8) and sum the bound
$Cx^2(t/x)^{1/2}$ over transfer scales $t\le Cx$.
The other terms use (6), (7), charges and derivatives.
All smooth shell inversions in this step use fixed
patches. In particular there is a common positive
physical radius in (16).

It follows that $r^\Delta$ times a field of the
corresponding exponent $\Delta$ has a common polynomial
bound in units $rH_\lambda$ for $r\ge1$. If $L/r$
is above the small radius $x_0$, use
$r^\Delta\le (L/x_0)^\Delta$ and the polynomial
bound in the original units. A scaled charge
$\sqrt r\,Q$ on the band has cost $C\sqrt L$.
Thus the time-smear estimates, fixed-separation
approximations and rotation continuity (15) hold
for the scaled products needed in Descent (9) too.
Here run the time-transfer argument of Descent §3
entirely in the scaled units, with fixed divided
shells, fixed time kernels and fixed spacelike margins
there. The required band bounds are precisely those
just obtained. This avoids estimating tests whose
physical supports grow like $r$ in a fixed box.

Use Radial (4), (16) at distance one, then Descent
§§4–5 on $[1,1/(EL)]$ for $EL$ small. The independent
gradients on the circles cancel by the finite transfer
recovery. The cosine inverse is used only on a small
shell and the multiplier cost of $1/v$ is bounded
by (14). In Separation (8) replace $Y_>$ by the high
term of Radial (14). For an odd irreducible component
of spins $(j_l,j_r)$ let $j=j_l+j_r$. The finitely
many extreme projections give the estimate
$C(EL)^{j+1}(s/L)^{3/2}$ on the shell $Es$ by
Radial §4 and (8) here. The two derivatives cost
$C(Es)^2$, so the smallest allowed $j=3/2$ suffices.
No statement about the absence of mixed components
is used.

More precisely the resulting estimates, with $0<s\le cL$,
are
$$
 \begin{aligned}
   \|P_{EL}(C_a)_{Es}P_{EL}\|
       &\le C E^{9/2} L^3s^{3/2},\\
   \limsup_{k\to\infty} E_k^{-9/2}
      \|P_{E_kL}(C_a)_{E_ks}P_{E_kL}\|
       &\le C(Ls^{7/2}+s^{9/2}) .
 \end{aligned}
 \tag{17}
$$
Here $E_k\to0$ is arbitrary and, in the second line,
the sector **and theory** can change with $k$.
To see this use Separation (4) with the common fixed
smears of §4 at each fixed $L,s$. After the boost
the transversely narrow input makes its error tend
to zero. The remaining vacuum term in that estimate
is independent of the outer energy. In the integral
the coarse bound for $E^{-3}(M_r)_{Es}$ is
$C r^{-1}L^{5/2}s^{1/2}$ and the upper limit for
fixed $r$ is $C r^{-1} L^{1/2}s^{5/2}$ by Separation
(6) in units $rH_\lambda$. Extend by zero beyond the
moving end. These bounds give the claimed integrated
upper limit against $dr/r$. Multiply by the charge
cost $C\sqrt{EL}$ and curl cost $C Es$. The term at
distance one uses the same bound without the integral.
The endpoint $W_{1/(EL)}$ gains the curl factor and
vanishes in the normalized limit. In the high term
the upper limit after normalization is at most
$C s^{9/2}$ for $j=3/2$ and zero for $j>3/2$ by
Separation (5). This proves (17). The common
constants precede the choices of $L,s$ in the
second line, although the onset can depend on them.

### The vacuum columns on disjoint windows

We recall explicitly the part of Cutoffs where keeping
a theory fixed could matter. Put $e_j=1/(j+1)!$, so
$e_{j+1}/e_j=1/(j+2)$. For $K$ a positive integer set
$$
  f_K(\lambda,j)=e_j^{-9/2}\sum_a
   \left(\|P_{Ke_j}C_a\Omega_\lambda\|
             +\|P_{Ke_j}C_a^*\Omega_\lambda\|\right).
$$
Include the theory in the label $\lambda$. We claim
that for **every** sequence $\lambda_n$ from the
good sectors on our tail
$$
       \frac1{n+1}\sum_{j=n}^{2n}f_K(\lambda_n,j)\longrightarrow0 .
 \tag{18}
$$
There is one theory and one sector in a block.
For fixed $N\ge1$, the windows
$((Ke_j/N^2)^2,(Ke_j)^2]$ of the invariant
mass squared are pairwise disjoint on late blocks.
For any one of the fixed time-smeared vacuum vectors
in the boost argument, the sum of its squared
projections is bounded by its squared norm. This is
a common bound by §§3–4. After the boost by transfer,
the projection is also in a cylinder of two widths
$O(Es)$ at $E=e_j$. Use Cutoffs (6). After division
of its square by $(Es)^2$ the part of spatial radius
at most $b$ costs $Cb$ by Separation (2). On the
complement, rotation averaging at width $\alpha$
costs at most $C_\alpha b^{-2}$ times the vector
measure of the window. The block mean of this
contribution is $O_{\alpha,b}(1/(n+1))$. The error
of the rotation average is controlled by (15) for
both columns, applying the local anticommutator to
the residual smear before mass projection. Take
the block limit first and then send $\alpha,b$ to
zero.

This proves the mean improvement on these windows
for each fixed odd shell term, including the extreme
components with $j=3/2$. The even terms use the
odd inner variation and the outer charge on the
restricted output. As in Cutoffs §§2–3, the
projection commutes with the translation and charge
operations on these columns. The upper bound
$Cr^{-1}$ at fixed $K,s$ from (17)'s proof suffices
for the integral of block means against $dr/r$.
For the sum at small shell radii use the first
line of (17). Thus we get (18) on the windows.
The complementary part has squared divided norm
at most $C K^9 N^{-3}$ by Cutoffs (3), since
$p=9$ from (17) and $q=3$ from the cubic spinor
boost matrix, with (8) for the fixed coordinates.
This includes the null boundary. Take $N\to\infty$
after the block limit. This gives (18) on the
whole band. In particular no uniform limit has
been asserted for a family of measures of
neighborhoods of the null cone.

### From a block to the whole sector

We detail the last application of Cutoffs §§4–7. Its two
implications on this tail are
$$
 \begin{aligned}
   E_k&=e_{j_k}\to0,\quad
       f_K(\lambda_k,j_k)\to0\quad(K=1,2,\ldots)
       &&\Longrightarrow\quad
              E_k^{-5}B_{\lambda_k}(E_k)\to0,\\
   0<e&\le r_*,\qquad B_\lambda(e)\le\tau e^5
       &&\Longrightarrow\quad B_\lambda(e/2)=0 ,
 \end{aligned}
 \tag{19}
$$
for some common $r_*,\tau>0$. There is no need to fix
the underlying theory in either line.

For the first, work with
$X_k(x)=E_k^{-9/2}C_a(x/E_k)$ in the unit system with
Hamiltonian $H_{\lambda_k}/E_k$ and the normalized
real charges above divided by $\sqrt{E_k}$. The first
line of Cutoffs (10) follows from (17) and the uniform
polynomial bounds at higher physical energies. The
second, a linear energy bound in the upper limit at
each pair of fixed bands, uses the second line of
(17), with the small transfer tail controlled by its
first line. Thus for each fixed Schwartz test the
seminorms and powers needed there are common. The
hypothesis on $f_K$ controls the scaled vacuum
columns on every fixed band. These facts supply
the inputs of Cutoffs §§4–6.

In particular the choice of slowly growing energy
cutoffs in Cutoffs (11) uses finitely many upper
limits at a time. On the two copies of each individual
space the discarded tails converge to zero between
graph powers. Locality is used there for the original
operators, and the errors for the compressed ones
are estimated by those same tails. The resulting
constant in Cutoffs (17) uses only the fixed
translation kernel and the normalized charge
algebra. For fixed smoothing parameters one first
takes the sequence limit on finitely many shells,
then removes the lowest transfer cutoff as in §6
there. The one-sided Fourier approximation uses
one continuous Schwartz seminorm and the same
shifted cone for every $k$. Thus the upper bound
at the end of that section tends to zero also in
this application. It follows that the norm of the
odd curl at the origin between the two scaled
unit projections tends to zero. Use Sector (3)–(4)
to obtain the first line of (19). Its finite map
involves only the spin bridges, the orientation,
adjoints and coefficients bounded by (6). The final
charge supplies the extra half power of $E_k$.

For the second line, the coarse shell bound for $D$
is $Cx^{7/2}t^{3/2}$ by the first line of (17) and
the charge. Here $x$ is the outer band and $t$ the
transfer radius. Sector §2 gives the same test of
translations for every state. It keeps the coefficient
$-3\varsigma/8$ of the Euclidean axial improvement.
The spatial boundary has zero commutator for each
fixed product at sufficient radius. The charge identity
with the point mollifiers has a common margin since
their supports and the test in physical units can be
fixed. Thus in Sector (8)–(9) one can use a common
polynomial exponent at large energy, and the common
small radius of the coarse estimate. Cutoffs (19)
and the interpolation inequality give, for
$b_n=e^{-5}B(e(1+2^{-n})/2)$,
$$
 b_{n+1}\le C'2^{(12l+24n)/5}b_n^{6/5}
                  +T'2^{-(132l+120n)/5}.
$$
Here the high-transfer decay order can be fixed after
the common polynomial exponent. In particular $C',T'$
do not depend on the sector or the theory in the tail.
Choose $h>0$ and then $l\ge2$ with
$C'2^{24}h^{1/5}\le1/2$ and
$T'2^{24}h^{-1}2^{-72l/5}\le1/2$. The target
$h2^{-12l-24n}$ propagates by induction. This is the
second line of (19) with $\tau=h2^{-12l}$.

**Contradiction.** For each $\delta$ take $S_\delta$
as in §4, imposing the structural and domain identities
before any low-band test. Suppose no common $d>0$
makes $B_\lambda(2d)=0$ on all these sets. Choose a
theory and a good sector for each $n$ such that
$B_{\lambda_n}(e_{2n}/2)>0$. Apply §§2–4 to their
original states and retain a subsequence, keeping
the original indices $n$. Equation (18) holds along
this subsequence, since the estimates on each block
only require its index to tend to infinity. For each
$m$ choose a retained $n_m$ larger than $2n_{m-1}$
when $m>1$ such that the mean for $\sum_{K=1}^m f_K$
is below $1/m$. Take $j_m\in[n_m,2n_m]$ where the
sum is below $1/m$. Both implications in (19)
give, for all sufficiently large $m$,
$$
      0<B_{\lambda_{n_m}}(e_{2n_m}/2)
             \le B_{\lambda_{n_m}}(e_{j_m}/2)=0 ,
$$
a contradiction. The extracted constants were only
used after selecting bad sectors. This proves the
existence of one $d$ for the entire original family.

Finally apply Sector §§2–3 and the end of Cutoffs
§7 in each such sector at this $d$. The translation
test vanishes between energies at most $2d$. On
input at most $d$ both it and its adjoint can only
have output above $2d$, and the tails tend to zero
at that fixed transfer margin as the charge radius
increases. The local translation commutator against
the full polynomial domain gives $H_\lambda P_d=0$
by cyclicity. By the spectrum condition and Sectors,
Theorem 3(c) this proves (1). Covariance of joint
support gives (2) by boosting a timelike point to
rest or reducing the energy of a nonzero null point.
Disintegrating at each displacement gives the
assertion for its invariant projection and its
joint spectrum. The forbidden open set is the same
in every good fiber. This completes the implication.

This proof uses the estimated construction throughout.
It neither establishes those underlying estimates
from the finite action nor supplies a formalized
application of the conditional Xu theorem.

## 6. Formal components and checks

There is another proof of the required uniform primitive
estimate, independent of the choice of Hermitian form.
It only uses exactness at the limit. For the fixed
three spaces in §4 write $d,e$ for the maps at the
limit and $d',e'$ for the maps in a row. In these
paragraphs $d$ denotes a linear map, not the cutoff.

Choose $R$ by extending a linear section of $d$ on
its image to the middle space. Choose $S_0$ for $e$
in the same way. The vector $x-S_0ex$ is in $\ker e$,
hence in $\operatorname{im}d$. With $S=(1-dR)S_0$
we obtain $dR+Se=1$. Suppose
$
       \|d-d'\|\,\|R\|+\|S\|\,\|e-e'\|\le1/2,\qquad
       e'd'=0 .
 \tag{20}
$
The first inequality holds on a tail by convergence
after (8). On $Z=\ker e'$ the map $T=d'R$ takes
values in $Z$ and satisfies
$
           \|x-Tx\|\le\|x\|/2 .
$
Thus $T$ is injective on $Z$, hence surjective there,
and $\|T^{-1}\|\le2$. The map $RT^{-1}$ solves the
equation on all of $Z$ with norm at most $2\|R\|$.
In particular this works even when the kernel and
image subspaces vary. No condition on the size of a
rank minor was added to the hypotheses.

[UniformPrimitives](../mass_gap_formal_20261227/XuGap/UniformPrimitives.lean)
proves the splitting, (20)'s consequence and the
eventual bound for maps converging along a filter.
Its Git blob is 9f869dcbde202099df3240d8e8a361922473399b.
[CompactThreshold](../mass_gap_formal_20261227/XuGap/CompactThreshold.lean),
blob a66963042749fde40b1d289856e5b70213f36921,
proves the subsequence-to-family implication. In
`ExtractedTrials` take the labels to be pairs of a
theory and a good sector. The trial inputs are the
unnormalized gradient and interpolation bounds of
Sector (8)–(9) and Cutoffs §7, the means (18) and
the limit in (19) for arbitrary sample indices
tending to infinity. Use $K+1$ for the positive
integer tests. All these inputs can be chosen
after extraction, as in §§2–5. The second theorem
keeps separate disintegration measures for the
different theories. It uses the Ward and spectrum
hypotheses on these sectors, including the
high-transfer tails at each fixed cut. If the
common empty band ends at $b$, it applies the Ward
implication at $b/4$ and $b/2$ to obtain equality
of the full low projection and the invariant atom
through the closed endpoint $b/4$.

The six Lean theorems cover these two mathematical
steps only. The construction, the estimates giving
the trial inputs, purity and their simultaneous
physical interpretation are outside these modules.
No grade is assigned to these results.

Run `python3 -I -B -W error check_gap_compact_family_dec28.py`
for [12,838 finite checks](check_gap_compact_family_dec28.py)
in 21 groups on the change of spin coordinates, the
primitive bounds and the energy exponents. They include
a degeneration with no exact limit and a perturbation
violating the complex identity. These are finite
examples independent of the Lean proofs.

## Input revisions

Git blobs at the input commit. The dependencies and
conditions in these sources are retained, subject to
the explicit replacements above.

| Source | Use | Blob |
|---|---|---|
| [Interval](gap_common_interval_dec28.md) | §§1–5 | a73e2167a5f2314c686e7b254b7a4d4c16a353d0 |
| [Radial](gap_radial_subtraction_dec28.md) | §§1–5 | 7b09b8dcadf9988dbcaa1fb77e772b759b33d373 |
| [Cutoffs](gap_common_cutoffs_dec27.md) | §§1–7 | 0025c1815d71630ecba938f02d25c208ba1d3056 |
| [Sector](gap_sector_dec27.md) | §§1–3 | 83446d92ef8b538238f644477c7d1870041ae275 |
| [Separation](gap_curl_locality_dec27.md) | §§1–3 | 245ece04edc5cc37323482d22c8e54d2e7b28239 |
| [Descent](gap_separated_descent_dec27.md) | (2), §§3–5 | a046b43518cbd0b8e5e67475ab84aad0e2a076db |
| [Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md) | §§1–3 | 73c0755ff6ccb44c5aed0196ce2dcff814558b8f |
| [Columns](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) | §4, (7) | 0af3494e8e99bbc22130965f8848da43fbe0af50 |
| [Short](../overlap_adjoint_20261205/overlap_schedule_short_distance_dec26.md) | §§1–3, 7 | 405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2 |
| [Current](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md) | §5, (16)–(18) | c7243f773b7215c5e43a3654569860108ad099b8 |
| [Witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md) | (15)–(16) | fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 |
| [Vacuum](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) | proof of Lemma 7 | d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a |
| [Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) | §§3–4, (17), Theorem 3 | 5d6e73239bb2937d3225e85794f27910c7446791 |
| [Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) | §1, Theorems 1–3 | 3d37f7dc1b91786a7556e9a66f32785911267f97 |
| [Generation](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md) | Lemma 1 and Corollary 1 | 702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1 |
| [Operators](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md) | (5)–(9), §§2–7 | 5fdc4007b02847b5bae766d53876d553a19fee4e |
| [Expansion](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md) | Theorem 1, §§2–6 | d30933e9051322c756825cefb24e514532ac7276 |
| [Energy](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md) | §§2–6, (3)–(6), (20) | f372b94642123f4cdaf66743b9c0386515359e29 |
| [Ring](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md) | Theorem 1 | 4629843c811d36c8e112872260f01e1b62331204 |
| [Curl](../overlap_adjoint_20261205/overlap_curl_identity_dec27.md) | Theorem 1 | f37f07a161c5b09b9a96e44e9a544a7c2a681d17 |
| [Sectors](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md) | Theorems 2–4, §§3–5 | 6796a9758621aeedf3eb7ae0f3dc992f681d19de |
| [Uniform](../overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md) | §1 | a2a80e3ffc7dbffc004a23dcb4d8cdf2b03a9052 |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
