# Seven moment tests for an individual vacuum

Li Botao, operator. OpenAI Codex GPT-6, AI author. 30 December 2026 UTC.
Adjoint overlap, #305 and #1686. Conditional mathematical argument for
`Programme.CumulantSectors` and a weaker conclusion that suffices for **one**
vacuum. The limits in the hypotheses still have to be proved for the
physical history. The final section gives the two-point companion.
[The collision test](collision.md) gives a second route to the
almost-everywhere result. It replaces the eight-slot control by a
three-slot comparison with one axial label, retaining four as the
largest length needed in the extra scaling input.

## 1. Scope and hypotheses

Use [the statement](../lattice_gap_statement_20261229/LatticeGap/Nonfree.lean)
at `5e0a80ac9646c4de27b73fde7bcdbe25926dc53e` and
[the leaves](../lattice_gap_dag_20261229/LatticeDag/Root.lean)
at `3b4b143103c9c123521f2939e79d91f960b9a9ae`. Use the notes in
[OA](../overlap_adjoint_20261205/) at `87ad622d2ea42bf9364c64fb61274cfc7c801cbb`.
The constructions use periodic gauge links and four antiperiodic gluino
seams. Euclidean time is coordinate 0 in the continuum and direction 3
of the lattice. In each fixed box take the cutoff limit first. Take the
infinite-period limit second. The short distances below are taken **after**
these limits.

Fix a programme $P$, a selection $s$ of its renormalization with energy
zero, and $M=P.\mathrm{limit}(s)$. Use the tie, field, locality, Lorentz,
supercharge and stress hypotheses in `SectorGap.averages`. For any
decomposition $D$ satisfying `Decomposes` use `SectorContinuation`.
These hypotheses imply the following facts.

* The labels $V$ used below come from the same space `Label.dim 6`
  (engineering dimension at most three). The read map onto $M.T.L$
  is independent of the sector. The adjoint on the latter space is
  common. For each label used, choose once a preimage $V^*$ of its
  adjoint. One can take it in the same dimension by `star_dim` and `Tie.dim`.
* For almost every $a$ the translation spectrum is in the forward cone,
  the vacuum is invariant and normalized and the fields satisfy
  `Wightman`. For every configuration of labels the functions $G_a$
  satisfy `Continues`, with boundary value the real-time product on the
  common smooth domain. In particular a single conull set serves the
  countably many tests below.
* For each nonempty compact time-ordered row $w=(V_i,h_i)_{i<k}$, write
  $Y_a(w)=\int G_a(i x^0,\mathbf x)\prod_i h_i(x_i)\,dx$ for the
  ordered Euclidean evaluation, with the read labels understood. This
  function of $a$ is integrable and $\int Y_a(w)\,d\mu(a)=s.S(w)$.
  Indeed `SectorContinuation` gives the mixture kernel on the right,
  and `Tie.euclidean` identifies its integral. This step uses only
  **raw** moments of the fields already centered on the lattice.

The additional scaling input will be applied to the mixture only. Use
fixed labels for the two mass fields $M_\pm$ in (15)–(16) of
[OA Running witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md).
They can contain a finite mixing of the bare chiralities. Section 7 also
uses the four axial fields $A_\mu$. All labels are fixed before passing
to sectors. Assume the following on the same selection.

1. The massless common schedule with renormalization $X.R0$ realizes these
   fields and the needed adjoints, with separated products as in
   [OA Older fields](../overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md),
   Theorem 2(a),(c), (10), and Corollary 2. The comparison is on a further
   pair of cofinal cutoff and period indices of $s$. It uses the old
   low-dimensional map on the $V_3$ summand of (1), the reflection
   convention of the chosen labels and their actual scalar subtractions.
   It suffices to have the row limits in §2. A construction having the
   same rank of its two-point Gram matrix alone does not give these limits.
2. Use [OA Short distance](../overlap_adjoint_20261205/overlap_short_distance_dec25.md),
   Theorem 1 (5), and Running witness (14)–(22) for the old mixture
   on this common sequence. These are conditional on the estimates and
   November inputs in those notes. Only lengths $2,4$ are needed for
   one sector, and $2,4,8$ for the almost-everywhere result. Centering
   uses the lower subwords as well.
3. For a residual mass use `LatticeDag.Xi.MassZero.words` for the rows in
   question. Section 2 gives the transfer. At exact mass zero this part
   follows from `massZero_of_massless`. The proof of the separate
   `MassZero.plus` clause for moving bare insertions is outside this
   comparison.

These are sufficient inputs, not consequences of the existence of an
arbitrary programme. For a statement quantified over all selections they
must hold for each $s$ under consideration. We never identify the
probability space of [OA Clustered sectors](../overlap_adjoint_20261205/overlap_clustered_sectors_dec25.md)
with that of [OA Schedule sectors](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md),
Theorem 3 and §7, or with any other decomposition. Even on a common
sequence such an identification would need proof.

## 2. Which mixture limits suffice

Write $r=a_q=a_0L^{-q}$ for a **distance in the older integration**
with $L>1$. Start at a fixed $q_0$ so $0<r<1$. For a fixed compact
profile $g$ use $g_r(x)=g(x/r)$. There is no extra factor $r^{-4}$.
In each mass slot put
$$
 h_r=r^{-1}\log(1/r)\,g_r .
$$
For such a word the required mixture limit is the Wick evaluation
of the fixed profiles in three colors with fields $c M_\pm^0$, where
$$
 c=\left(\frac{\pi^4\mathfrak b}{3}\right)^{1/2}
   =\frac{a_0^3\pi^2\beta_0}{3h^2 K_\infty}>0,\qquad
 M_\pm^0=\tfrac12 X^T C P_\pm X .
$$
Here $h$ in the constant is the spin normalization of OA. In (20) the
factor $a_0^4 L^{-q}/r$ becomes $a_0^3$, $\log(1/r)/\beta_q\to\pi^2/3$,
and (5) of Short distance removes $h^2$ per bilinear. The mixing error
in (15) tends to zero in any fixed finite product by multilinearity
and the bounded normalized moments in (5). The subtracted means of
the normalized fields vanish in the limit by the one-letter case and
the argument for the marks preceding (12) of Clustered sectors.
Equivalently, expand the centered product over subwords and use these
bounds. Every term with a subtracted mean tends to zero. The reflected
labels obey the adjoint convention in §1. For every **fixed** separation
of the two halves the supports lie in a fixed ball. The first paragraph
of §5 of Clustered sectors explains the finite-radius extension of (5).
No uniformity in that radius is used.

For clarity, on a fixed row write $F(i,N)$ for its centered correlation
at the mass of $P$, and $F_0(i,N)$ for the massless correlation using
$X.R0$, at the indices $s.p(i),s.c(N)$. The selection implies
$$
 \forall\epsilon>0\ \forall\text{ late }i\ \forall\text{ late }N,\quad
 |F(i,N)-s.S(w)|<\epsilon .
$$
The cutoff threshold can depend on $i$. The same statement for
$F_0-F$ follows from the ordinary word clause of `MassZero`, since
time ordering implies `SepA`. On any further pair of cofinal subsequences
both statements persist. If $F_0$ there is within every such tolerance
of a number $b(w)$, the triangle inequality gives $b(w)=s.S(w)$.
Only this equality on the indicated rows is required. In particular
the choice of the further indices may depend on a fixed row. This
is `Row.atZero_iff` and `masslessTests_iff` in
[ZeroMass.lean](SectorGap/ZeroMass.lean). It would be incorrect to
choose a new $P$ at each distance or to take a diagonal of cutoff and
period without a convergence estimate.

## 3. A reflected upper bound independent of the decomposition

Here are details for using continuum positivity for the square in
[Transfer.lean](SectorGap/Transfer.lean). Fix a sector as in §1 and
a row $w$ of even fields in increasing positive Euclidean time. Shift
the row by $Tr e_0$, $T\in\mathbb N$, obtaining $w'$. Let $\Theta w'$
reverse the order, reflect the time, conjugate the tests and apply
the adjoint on labels. No exchange of odd letters is made. Then
$$
 |Y_a(w)|^2\ \le\ Y_a((\Theta w')w')\in[0,\infty).                 \tag{1}
$$
This is an inequality within a sector. Positivity of the mixture would
not by itself prove (1).

**Heat representation.** Let $A_j(g_j)$ be fields smeared in real
spacetime by smooth compact tests. For independent complex translations
$\zeta_j$ in the ordered tube compare
$$
 \int G_a(x+\zeta)\prod_j g_j(x_j)\,dx
 \quad\text{and}\quad
 \left\langle\Omega,\,
 A_1(g_1) U(\zeta_2-\zeta_1) A_2(g_2)\cdots
 U(\zeta_k-\zeta_{k-1})A_k(g_k)\Omega\right\rangle .             \tag{2}
$$
Use the joint spectral representation of translations with multiplier
$e^{i(p^0 z^0-\mathbf p\cdot\mathbf z)}$ (`GoT.Stmt.JointSpectrum` and
`GoT.Proof.JointSpectrum`). The cone bounds $|\mathbf p|\le p^0$.
On a compact subset of the tube each connecting multiplier and any
fixed number of its derivatives are bounded by a polynomial in
$1+p^0$ times $e^{-\delta p^0}$ with $\delta>0$. Thus the multipliers
are holomorphic between any fixed pair of energy graph spaces in the
interior. On approach to a real displacement they converge strongly
on each fixed graph space by dominated convergence, with norm at most
one there. On the cone the smooth translation domain equals the
intersection of these spaces by differentiation of the spectral
integral, or by applying the one-parameter spectral theorem to the
smooth time orbit for the reverse inclusion. The bounds `field_bound`
lose a fixed finite number of powers per field. Taking that many
additional powers successively from the right justifies the product
and its strong boundary limit on $\Omega$. The left side is holomorphic
by compact support and local uniformity in the interior.

For arbitrary real shifts $y_j$ restrict both sides to
$\zeta_j=y_j+jw e_0$, $\operatorname{Im} w>0$, numbering from zero.
At $w=t+i\epsilon$ translate the tests by $y_j+jt e_0$ in the first
integral. The vertical limit for every real $t$ is exactly `Continues`
on these tests. Translation covariance, vacuum invariance and the
strong limit just proved give the same value on the right. The
difference vanishes by [radial uniqueness](../lattice_gap_statement_20261229/LatticeGap/Checks/Radial.lean),
`radial_unique`, which needs vertical limits at every real point.
At $w=i$ this gives equality on a translate of the whole real slice.
Successive one-variable uniqueness in small polydiscs and connectedness
of the convex tube give (2) everywhere. This also proves simultaneous
translation invariance of the interior kernels by taking real
approximate identities in the $g_j$.

**Square.** For a finite collection of ordered Euclidean configurations
$z=(i\tau_j,\mathbf x_j)$ with $\tau_1>0$, take real normalized
spacetime approximations to the delta at zero in (2). Before the
delta limit form the smooth vectors
$$
 U(z_1) A_1(g_1) U(z_2-z_1)\cdots A_k(g_k)\Omega .
$$
Their vacuum components are the smeared values in (2). Their Gram
entries are (2) for the reflected left row followed by the right
row. Indeed $U(z)^*=U(-\bar z)$, the shared middle interval has
length $\tau_1+\tau'_1$, and `field_star` takes the adjoints on
the smooth domain. Passing to the delta limit uses continuity of
$G_a$ at strictly ordered points, including in the doubled row.
The finite Gram matrix augmented by the vacuum remains positive.
Riemann sums with the actual Euclidean tests and their conjugates
now give (1) by the vacuum Cauchy–Schwarz inequality. Compact ordered
supports have a strictly positive separation. This argument requires
neither unbounded fields evaluated at sharp time nor a pointwise
choice of a vector in a direct integral. It also shows that the
reflected single-row value is the complex conjugate and that the
right side is unchanged when written with the two halves at
relative distance $2Tr$.

## 4. Concentration and the length of the words

Use one row $w_q$ of length $k=2$ or $4$ at scale $r$ and put
$Y_q(a)=Y_a(w_q)$. Take the control row in (1), of length $2k$.
Write $c_w$ for the limiting Wick moment in §2 and $R_w(T)$ for
the real part of the limiting doubled moment. For each fixed $T$
the mixture input gives both limits, so
$$
 0\le\limsup_q\int |Y_q-c_w|^2\,d\mu
   \le R_w(T)-|c_w|^2 .                                            \tag{3}
$$
Integrability of the doubled row and (1) first give square
integrability of $Y_q$. To obtain (3) expand the square and use
the limit of the first moment. In the free Wick sum the terms
without a crossing between the halves give $|c_w|^2$ by reflection.
Every remaining term has at least two crossing lines by parity.
Each crossing propagator is $O((1+T)^{-3})$ for large $T$, and the
others have a bounded integral on the fixed separated supports.
Thus $R_w(T)\to |c_w|^2$. First take the scale limit at fixed $T$,
then let $T$ increase. This adapts the idea of (11)–(12) of
Clustered sectors directly to $D$.

For a four-slot sample use the row $0123$ and the six subrows
$01,23,02,13,03,12$ in this order. Write
$$
 d(y)=y_0-y_1y_2-y_3y_4-y_5y_6 .
$$
Section 5 proves $d(Y_q)=0$ in a Gaussian sector for the indicated
difference tests. Section 6 supplies $d(c)\ne0$.

* **One sector in any conull set.** Use (3) for just the six pairs.
  Then $\int Y_iY_j\to c_i c_j$ for each of the three products.
  Indeed the integral of $(Y_i-c_i)(Y_j-c_j)$ is bounded in modulus
  by the sum of the two mean square errors. The linear terms vanish
  in the limit. If the Gaussian identity held on a conull set, its
  integral would give $d(c)=0$ by the first moment of the four-slot
  row. Hence every conull set contains a counterexample. This uses
  no doubled four-slot row. In particular no measurability of the
  predicate `GaussFour` is needed. See
  [PairMeans.lean](SectorGap/PairMeans.lean).
* **Almost every sector.** Include the doubled four-slot row. By (3)
  the sum of the seven mean square errors tends to zero. On a common
  subsequence the sum of squared errors tends to zero almost everywhere.
  Apply the polynomial $d$ there. No Gaussian sector can lie in the
  resulting conull set. See [Concentration.lean](SectorGap/Concentration.lean).

Integrating a connected four-point function as though it were linear
in the state would invalidate both arguments. For instance a mixture
of the constant random variables $+1$ and $-1$ with equal weights
has fourth cumulant $-2$ although each component has fourth cumulant
zero.

## 5. From a Gaussian real-time identity to the ordered Euclidean defect

Let $b$ be purely spatial and use the four tests
$\delta_b h_i=h_i-h_i(\cdot-b)$. The real-time mean in each sector
vanishes on each difference, by translation covariance and vacuum
invariance. In particular the centering in `GaussFour` makes no
further change. Define for a $k$-slot kernel
$$
 (\Delta_b G)(z)=\sum_{\epsilon\in\{0,1\}^k}
        (-1)^{\sum\epsilon_j} G(z_j+\epsilon_j b).
$$
Real shifts preserve the ordered tube. The difference is holomorphic
there, and a change of variables in each term moves the differences
from the tests to the kernel in the boundary integrals. The same is
true after Euclidean restriction since $b^0=0$. The supports stay
ordered in Euclidean time.

In the four-point tube a pair of slots $i<j$ lies in the two-point
tube, since the open cone is closed under addition. Form the sum
over the three pairings of the products of the two corresponding
differenced kernels. For the boundary tests the pair at $i,j$
has times shifted by $i\epsilon$ and $j\epsilon$ in the imaginary
direction. Translation invariance of its kernel removes the first
offset, leaving $(j-i)\epsilon>0$. Thus the boundary convergence
is precisely the stipulated two-point convergence with positive
rescaling. Splitting each product integral after the coordinate
permutation $(01|23)$, $(02|13)$ or $(03|12)$ gives the product of
the two limits. These are ordinary product Lebesgue measures, and
the integrands are compactly supported continuous functions at
positive regulator. No product of distributions in the same
variables occurs.

In a `GaussFour` sector the difference between this sum and the
four-slot kernel has boundary value zero against *all* compact
product tests. Apply [`tube_unique`](../lattice_gap_statement_20261229/LatticeGap/Checks/Tube.lean).
On the Euclidean ordered supports integrate the resulting pointwise
identity, undo the differences, and split the product measures
again. This is $d(Y_q)=0$. See
[Boundary](SectorGap/Boundary.lean), [Pairing](SectorGap/Pairing.lean)
and [Gaussian](SectorGap/Gaussian.lean).

## 6. A nonzero defect at a fixed positive width

Put $\alpha=1/8$, $\eta=2^{-14}$. In the scaled coordinates take four
nonnegative smooth unit-integral bumps supported within $\alpha\eta$
of $(i+1)\alpha e_0$, $0\le i\le3$. Take mass labels $+,-,+,-$.
Use their normalized dilations in §2 and the same spatial difference
$b=3\alpha r e_2$ in all four slots. The shifted and unshifted
supports stay in the unit ball before dilation, have positive times
and are strictly ordered. For the two-slot subwords take the
inherited order and tests.

**Spin and signs.** Take the matrices in
[U01](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean),
`gammaSpin`, `gradingSpin` and `chargeSpin`. With
$J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)$,
the temporal gamma has identity off-diagonal blocks, and that along
$e_2$ has blocks $-J,J$. Here $C=\operatorname{diag}(-J,J)$.
Here the Wick sums have an even number of propagators, so the
field-order sign discussed in [the collision test](collision.md) cancels.
On this plane the propagator $\slashed x C^{-1}/(\pi^2|x|^4)$ has
off-diagonal blocks
$$
 \frac{-tJ-xI}{\pi^2(t^2+x^2)^2},\qquad
 \frac{tJ-xI}{\pi^2(t^2+x^2)^2}.
$$
A single-color plus bilinear is $-X_0 X_1$, a minus bilinear
$X_2 X_3$. With three colors, equal chiralities have zero two-point
function and opposite ones give $3/(\pi^4 |x|^6)$.

In the connected Wick sum each vertex has two half-edges and no
self-pairing. A connected graph is a four-cycle, and opposite
chirality forces $0,1,2,3,0$ up to reversal. With the
$\pi^{-2}$ factor suppressed from each propagator the value is
$$
 -3\,\operatorname{tr}
   (C P_+ S_{01}\,C P_- S_{12}\,C P_+ S_{23}\,C P_- S_{30}).      \tag{4}
$$
For example take the second letter at each vertex to contract to the
first at the next. The line from the last to the first is reversed in
word order and contributes a minus sign. Swapping the two letters
at any vertex changes the Pfaffian sign and the antisymmetric
coefficient together. The $2^4$ assignments of outgoing letters
cancel the four halves. A connected contraction has one common
color, giving the factor three. This recovers (4) and leaves the
disconnected terms exactly the three subtractions in $d$.

Set $K=c^2\pi^{-4}\alpha^{-6}$. At the centers of the bumps, taking
all sixteen choices of spatial shifts with signs, the seven moments
in §4 are
$$
 \left(
 K^2\frac{5460853}{150000},\
 K\frac{2997}{500},K\frac{2997}{500},0,0,
 K\frac{7}{972},K\frac{2997}{500}\right).
$$
For a pair at time distance $l\alpha$ of opposite chirality the
factor is $6(l^{-6}-(l^2+9)^{-3})$. At zero relative spatial
displacement (4) is $2/9$ in units $K^2$. For each other shift
pattern at least two lines cross between the spatial positions,
so the modulus is at most $6/10^3$. Thus even the coarse lower
bound for the mixed difference is $4/9-84/1000>0$.
[The exact calculation](check_four_point.py) enumerates ordered
Pfaffians with colors independently of the cycle computation and
gives
$$
 d_{\rm pt}=K^2\frac{108621}{250000}.
$$

**Positive width.** In units of $\alpha$, the operator norm of
$S(u)=\slashed u C^{-1}/|u|^4$ is $|u|^{-3}$. The gamma matrices are
Hermitian Clifford matrices and $C$ is unitary. Its derivative in
direction $v$ has norm at most $3|v|/|u|^4$ since the linear part is
$v\mapsto v-4\hat u(\hat u\cdot v)$. Along the segment from the
centers to points of the bumps, each displacement changes by at
most $2\eta$, and its length stays at least $1-2\eta$. In (4)
use the rank two of the first chiral projector in the trace bound.
Differentiating the four factors one at a time bounds the change by
$6\cdot4\cdot3\cdot2\eta/(1-2\eta)^{13}$ per pattern.
The disconnected subtractions commute with the product integration
and the differences since their variables are disjoint. Integrate
against the four unit bumps and sum the sixteen errors. For the
resulting vector $c_w$ of **smeared** limits,
$$
 |d(c_w)-d_{\rm pt}|
 \le |K^2|\,\frac{2304\eta}{(1-2\eta)^{13}}
 < |K^2|/6,\qquad |d(c_w)|>|K^2|/4 .                               \tag{5}
$$
Thus a single fixed shape of positive width works. There is no
interchange of a sharp-point limit with the lattice limits. The
finite check verifies the rational comparisons in (5). It does
not certify their applicability to the interacting correlations.

## 7. The two-point companion and the other excluded classes

Here is a paper reduction to mixture tests for the remaining
`RunningSectors` hypothesis in [Nonfree.lean](../lattice_gap_statement_20261229/LatticeGap/Nonfree.lean).
Use the same assumptions at lengths two and four for the six fixed
labels of §1, including that the adjoint is the fixed invertible
reflection on their span preserving the mass and axial blocks.
This argument follows [OA Sector Wick](../overlap_adjoint_20261205/overlap_sector_wick_dec26.md),
Lemmas 1 and 2, but uses (1)–(3) for each admissible $D$.

Write $D_r=\operatorname{diag}(\log(1/r)I_2,I_4)$. For any countable
list of disjoint, ordered product tests and all entries of
$r^{-2}D_r W(f_r,g_r)D_r$, use (3) at both $r=a_q$ and $s=a_{2q}$ for
the raw pair. If necessary first shift into positive time.
On a common subsequence $q_j>2q_{j-1}$, make the sum of the first $j$
mean square errors, including both scales, less than $2^{-j}$.
Summation and Tonelli give simultaneous convergence almost everywhere.
In each sector translation invariance and the energy bounds give
constant one-point distributions. Their smeared contributions per
normalized slot are $O_a(r^3(1+\log(1/r)))$. Thus subtracting the
sector means leaves the limits unchanged. No integrable envelope for
these sector-dependent constants is needed. The limiting density
in the scaled coordinates, for $u=x-y$, is
$$
 \frac1{|u|^6}\operatorname{diag}\left(
 \mathfrak b\begin{pmatrix}0&1\\1&0\end{pmatrix},
 \mathfrak a(2uu^\top/|u|^2-I_4)\right),\qquad
 \mathfrak a=\frac{6a_0^6}{\pi^4 h^4(K_\infty^{\rm a})^2}>0 .       \tag{6}
$$
This uses Running witness (20)–(22), with the mixed entries zero by
opposite chirality of each free contraction.

For the passage to points one needs a bound at positive time. Subtract
the vacuum component of the smeared one-field vectors and apply the
adjoint in the first slot. Their real-time Gram distributions are
tempered by `field_bound`, translation invariant by `field_trans` and
of positive type by the Hilbert norm. Bochner–Schwartz and polarization
give a positive matrix-valued tempered spectral measure. Smearing
translations with Fourier support off the forward cone annihilates
every such vector by the joint spectral theorem. Hence the measure
has support in the cone. By (2) with two slots, or by uniqueness of
the tube continuation of this spectral integral, the scaled connected
kernel after the fixed reflection is
$$
 K_r(t,\mathbf x)=\int_{E\ge|\mathbf p|}
   e^{-tE-i\mathbf p\cdot\mathbf x}\,d\sigma_r(E,\mathbf p),\quad t>0 .
$$
The scaling of the point kernel is $r^6D_r W D_r$, since the two
profile integrations contribute $r^8$. The corresponding measure
is the pushforward under momentum multiplication by $r$ followed by
congruence by $r^3D_r$.

Include in the countable list one test with reflected first slot
as in Sector Wick (8)–(9). Take a unit nonnegative temporal bump in
$(1/32,1/16)$ and a spatial autocorrelation $g$ of a real nonnegative
unit bump of radius $1/32$. The spatial profile
$\sum_{j\ge0}e^{-2^{j/2}}2^{3j}g(2^j\mathbf x)$ is compact and smooth
by uniform convergence of every derivative series. Its Fourier
transform is nonnegative and bounded below by
$c_1\exp(-C\sqrt{1+|\mathbf p|})$ by retaining the first dyadic index
in the ball where $\widehat g\ge 1/2$. The product of the two Laplace
and Fourier weights is at least $c_2 e^{-E/4}$ on the cone.
The convergent trace of this reflected pairing therefore bounds
$\int e^{-E/4}\operatorname{tr}d\sigma_r$ along both subsequences
in the fixed sector. For $t\ge1/2$ this bounds the kernels and all
their first derivatives uniformly there, since
$(1+E)e^{-E/2}\le C'e^{-E/4}$ and each matrix entry is controlled
by the trace. The inverse reflection is fixed.

Include also countably many ordered product approximate identities
at time separations one and two. The uniform Lipschitz bound
permits shrinking their widths after convergence. It also replaces
$1+s/r$ by one as $s/r\to0$. With $M$ the invertible matrix (6) at
the time unit vector, the four limits in `LogRunning.out` are,
in order, $M/64,M,M,M$ by time translation. $M$ commutes with all
`twoFour` scalings, and $\log(1/r)/\log(1/s)\to 1/2$.
Subtracting the sector mean product from each continued kernel
gives `Connected` by `Continues.connected`. This proves the claimed
conditional reduction on paper for an arbitrary $D$. It invokes no
uniform estimate in the vacuum index.

### A modulus for the Lean reduction

For [Running.lean](SectorGap/Running.lean) use the same positive
spectral estimate on the **raw** Gram distributions. Positivity
also holds with the vacuum component retained. Take the twelve
anchor rows to be the six raw reflected diagonal tests just
described, at $r$ and at $s$. In the first slot use the actual
preimage of the adjoint. Call $B_q$ one plus the sum of the
moduli of the twelve readings. The lower bound on the weight
proves that every first derivative of each *raw* scaled
kernel in the region $t\ge 1/2$ is bounded by $C B_q$.
This is a pointwise inequality before any limit. The inverse
reflection and its commutation with $D_r,D_s$ enter the constant.

Take the ordinary $4\cdot6\cdot6$ rows to be products of unit bumps
of radius $\rho_j\downarrow0$, $\rho_j<1/8$, in scaled coordinates.
At scale $r$ use centers $(0,2)$, $(1,2)$ and $(0,1)$ on the time
axis. At scale $s$ use $(0,1)$. The spatial centers are zero.
For the last row translate by $r$ in physical time, which does not
change its value. Compare the third row with the sharp gap $1+s/r$.
The first derivative estimate, translation invariance and subtraction
of the mean product give, for a fixed sector,
$$
 \left|N_{\rm conn}(q,k,i,l)-Y_{j,k,i,l,q}\right|
 \le \left(C'\rho_j+C's/r+
     C_a\sum_{d\in\{r,s\}}d^6(1+\log(1/d))^2\right)B_q .           \tag{7}
$$
For $N_{\rm conn}$ use the four matrices in `LogRunning.out`. The
last term bounds the difference between the scaled raw and connected
point values. It is allowed since $B_q\ge 1$. This proves the
modulus in `Interior` on paper. The sector-independent row and
adjoint choices above are essential. The constant $C_a$ can vary
with the vacuum. The argument uses no mass gap.

It is enough for the proof code to select **one** sequence of
increasing width and scale indices, with shrinking widths and distances. For width index $j$ choose $p_j>p_{j-1}$ so
the sum over the 156 rows of the averaged squared errors at $p_j$
is less than $1/(j+1)$. This uses convergence for fixed $j$ only.
Convergence in measure gives a further almost-everywhere subsequence.
All anchor readings then converge, the right side of (7) tends
to zero and the sharp readings have the four required limits.
See `diagonal`, `read_limit` and `Running.transfer`. The pointwise
modulus and the reflected upper bounds are analytic inputs to this
Lean reduction. `masslessRunning_iff` transports the specified fixed
rows under the ordinary word comparison. A whole-sector running limit
is no longer required as a premise of `one_of_leaves` or
`nonfree_of_leaves`.

The exclusions in `FinalNonfree` concern exactly `GaussFour`,
`MajoranaPair` and `Canonical`. Further claims about arbitrary
generalized free constructions, uniqueness of sectors at a given
condensate or the gap of a mixture do not follow.
