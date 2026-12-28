# A finite family of magnetic pairs and the chiral coefficient in a physical sector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Research after D08, D09
and F05. Main input 3854b445723dc42df7d2602ccdbc5ff6c3feaca7.
[Lean additions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/65ee1d44f011863864c9d9ca2ba37bb7c4a86e5b).
The first question here is how to extract a nonzero coefficient using
only separated readings at finite cutoffs of the auxiliary theory.

## Result and scope

For the physical theory A use periodic gauge links, four antiperiodic
spin axes, the original massless adjoint Majorana half-overlap with its
source normalization, zero angle and trivial imposed center. Use the
fixed magnetic period P only to evaluate local coefficients. No masses
or states are continued from P to A. Retain the original order of
cutoff removal, period selection, zero-energy choice and the
almost-every-coupling qualifications.

We prove three results.

1. For any contracted four-column frame satisfying the explicit
   column and site bounds below, the **sum** over separated profiles
   is at least $7/8$ in the half-trace units of Pair (3). This
   estimate holds on a finite grid. The profiles can be fixed before
   choosing the frame. A total error of $1/8$ leaves $3/4$.
2. A fixed positive weighted sum of regulated pairs determines the
   same coefficient as the shrinking, rotated product. This only
   uses scalar observations of P, the specified short-distance
   comparisons and Ward limits. There is no need to construct a
   limiting state on the full algebra in P.
3. The coefficient gives a sector-independent bound on the inverse
   **linear coefficient** in Xu §5. The sector calculation is allowed
   its own expansion representatives. Other estimates needed for a
   common mass threshold are separate.

The first result is a finite theorem. The second and third are
mathematical implications. Sections 2 and 5 identify the construction
estimates needed to apply them. In particular the November integration
inputs, the chiral cohomology calculation in A, the ordered continuum
construction and the physical sector hypotheses remain inputs. The
proof does not earn unconditional mass-gap credit.

### Sources at the main input

| Short name | Result | Git blob |
|---|---|---|
| [Band](gap_twisted_band_dec27.md) | §§2–5, occupied projection and missing columns |  e176c6c964288af87196c09aca8254ffd5346b38 |
| [Pair](gap_twisted_pair_dec27.md) | (1)–(10), uniform depth estimates and original units | 0f4334c04f2629329b591f6da73ff810f4751549 |
| [Functional](gap_periodic_functional_dec27.md) | §§2–5, separated estimates, null space and common subtraction | 5b97cfa598c48f5c59d61b9f3732494cbe89a2e7 |
| [Nonvanishing](gap_nonvanishing_dec27.md) | (2)–(10), current shell, scalar projection | db9b5c803b8e8a260c570a14ef044d43b34a7564 |
| [Separation](../overlap_adjoint_20261205/chiral_bilinear_separation_law.md) | (1), original ordered source | 8293366e08570ef85a84c8eb35f9a8f85281594c |
| [Ring](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md) | Theorems 1(b) and 2 | 4629843c811d36c8e112872260f01e1b62331204 |
| [Symmetry](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md) | Lemma 1 and Theorems 1–2 | 3d37f7dc1b91786a7556e9a66f32785911267f97 |
| [Sectors](../overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md) | Theorems 3–4 | 6796a9758621aeedf3eb7ae0f3dc992f681d19de |
| [Descent](gap_separated_descent_dec27.md) | (2), §2 on sector means | a046b43518cbd0b8e5e67475ab84aad0e2a076db |

An independent [observation in #1070](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9cbc023ea1082aee3fbfac7e35ebedffc3b5b03b/n1/research/overlap_adjoint_20261205/map134_scoped_research_snapshot_dec27/XuGap-1075-magnetic-pair-positive-separated-profiles-without-UCP-947local-dec28.md)
uses the total integral of the continuum kernel to select one pair.
Here the retained finite sum is uniform over changing, possibly
nonsmooth frames. We only use the actual column and site estimates
when passing to that sum.

## 1. A separation bound on a finite grid

Let $T:\mathbb C^4\to\ell^2(X)$ be a contraction, where a row label in
$X$ includes the site and the internal index. Assume that in one
orthonormal basis each column of $T$ has norm at least $15/16$.
For the coordinate vectors $e_x$ put
$$
 a_x=T^*e_x,\qquad w_x=\tfrac12\|a_x\|^2,\qquad
 b_{xy}=\tfrac12|\langle a_y,a_x\rangle|^2.
$$
The two uses of Parseval give
$$
 \sum_x w_x=\tfrac12\sum_{k=1}^4\|T e'_k\|^2
       \ge 2(15/16)^2\ge7/4,\qquad
 \sum_y b_{xy}=\tfrac12\|T a_x\|^2\le w_x.                 \tag{1}
$$

Take a finite nonnegative partition of unity $f_i$ on the sites,
constant across the internal labels. Define
$$
 H_i=T^* f_i T,\quad t_i=\tfrac12\operatorname{Tr}H_i=\sum_x f_i(x)w_x,\quad
 u_{ij}=\tfrac12\operatorname{Tr}(H_iH_j)=\sum_{x,y} f_i(x) f_j(y)b_{xy}.
$$
The trace identity follows by expanding the rank-one summands
$a_x a_x^*$. In particular $u_{ij}\ge0$ and $\sum_j u_{ij}\le t_i$.
For each $i$ discard a set $B_i$ of partners, including all whose
supports meet that of $f_i$. Suppose that
$\sum_{j\in B_i} t_j\le1/4$. Then
$$
 \begin{aligned}
 \sum_{j\notin B_i}(t_i t_j-u_{ij})
 &\ge t_i(7/4-1/4)-t_i=t_i/2,\\
 \sum_i\sum_{j\notin B_i}(t_i t_j-u_{ij})&\ge7/8.          \tag{2}
 \end{aligned}
$$
No sign for the individual minors was needed to prove (2).
For any family of real readings $A_{ij}$, it suffices that each
retained minor exceeds $A_{ij}$ by at most $\epsilon$ and that the
number of retained ordered pairs times $\epsilon$ is at most $1/8$.
Their sum is then at least $3/4$.

### Picking profiles before the frame

Suppose there are $s$ internal rows at each site of the unit four-torus
grid of side $n$ and $w_x\le C_{\rm row}n^{-4}$. Take a smooth nonnegative
bump on $(-1,1)^4$, positive on $[-1/2,1/2]^4$. Center copies at
the grid of side $m$, rescale by $m$, periodize and divide by their
strictly positive sum. Each support is in a coordinate cube of
sup radius $1/m$. Discard partners whose centers have torus sup
distance at most $3/m$. Every retained pair has separation at
least $1/m$, and every discarded partner is supported in the
cube of sup radius $4/m$ about the first center. Fix $m>10$.
For $n\ge m$ the latter cube contains at most
$s(8n/m+2)^4$ rows, also when crossing a seam. Thus
$$
 \sum_{j\in B_i}t_j\le \sum_{x\text{ in cube}}w_x
 \le s C_{\rm row}(10/m)^4 .
$$
Choose $m$ large enough to put the last number below $1/4$ and
each support inside a short chart. The same list now works for
every $n\ge m$ and every frame with the stated bound.

## 2. From the terminal estimate to the normalized pair

Use the terminal period $d$ of Pair (1) with the plane-12 flux and
periodic spin. The links, bare mass and coupling are paired with
A as in Functional §1. Fix the reserves, the ratio $L$ and the
slot weight $h$ first. The large weak-coupling parameter is denoted
by $x_{\rm w}$ here to distinguish it from a row index. In this
section retain the following inputs from Band and Pair.

* Band (1), (5), (7), (9) and (10) supply the paired four-column
  isometry $E_n$ in the plus space, its approximation by four
  sampled smooth sections in $\ell^2$ to order $1/n$, the site
  bound $C_L n^{-2}$, and the reduced determinant and exterior
  estimates. These bounds hold on the patch of radius $n^{-4}$
  about the reference links, uniformly in depth.
* Use the comparison, weak chart, stationary weight and marked
  error estimates of Pair §§2–4 through the reduction to (8).
  Use the nonnegative original marginal of Pair §1 and its
  compensated partition function bound. Only the unmarked
  upper bound and positivity of the denominator are needed.

For clarity, take $T=E_n$ in (1). The column norms are one and
$\|T^*e_x\|\le C'_L n^{-2}$, with the fixed dimension absorbed
in $C'_L$. The projected creation actually reads $E_n^*(1-H)$
for the occupied projection $H$. With $F E_n=0$, Band (1) gives
$\|H E_n\|\le\|H-F\|\le C_L n^{-2}$. Replacing the projected
columns by $E_n$ costs a vanishing error even after summation.
Here are the bounds in detail.

For a fixed short displacement of a slot, compare its actual
projected column to the plus column at the root, in the same
local frame. Insert the smooth samples at the two ends. Each
sampling error has $\ell^2$ norm at most $C_L/n$. The change
of the smooth sample along the short path costs at most
$C_L(1+b_0)n^{-3}$ per root in the sampled units of Pair §4.
The projected-column error contributes at most $C_L n^{-2}$
in $\ell^2$. The four terms in the resulting telescoping product
each have three factors bounded by $C_L n^{-2}$. The remaining
factor has absolute sum at most $C_L n(1+b_0)$ by Cauchy–Schwarz
over $n^4$ roots. The other root has $n^4$ choices. Thus the
error for fixed offsets is at most $C_L(1+b_0)/n$ after removing
the common factors. For the varied slot there are at most
$C_L(1+b_0)^4$ possible offsets. Use the absolute sum of the
remaining list coefficients at each root as in Pair §4.
The total $C_L(1+b_0)^5/n$ tends to zero with the schedule of
Pair. This argument uses regularity in the replacement step only.

At the root the constant plus reading in (8) is the identity on
the prescribed source column. Polarization in the paired basis
therefore gives the finite sums $H_i$ of §1 directly. The two
profile supports have positive torus separation for every retained
pair. The individual chart estimates apply separately to each
mark. A list meeting both supports has the long-cover bound of
Pair §3 with the torus distance. Across seams the lift changes only
by the color isometry of Functional §§2–3. More explicitly,
the periodic extension of each one-label input in Pair §2, lines
181–190, works for a single chart at a time. The lower bound
on the cover for a joint term in Pair §3, lines 207–218, uses
the shortest distance on the torus. A change of lift can only
increase that distance on the cover. This gives the extension of
the reduction to (8) needed here beyond the common-chart case of
Pair §1.

Precisely, let $\mathcal J=\{(i,j): j\notin B_i\}$. In the
compensated terminal marginal the contribution at a patch link
configuration $U$ for $(i,j)\in\mathcal J$ has the form
$$
   W_N(U)\,A(U)\,a_0^8 h^{-4}
        \big[t_i t_j-u_{ij}+e_{ij,N,U}\big].             \tag{3}
$$
Here $W_N$ contains the compensated gauge and stationary weight.
The factor $A(U)$ occurs **once**, since all four creations use
one exterior product in Band (9). Pair (8) supplies $a_0^4$
per insertion and its constant reading removes $h^2$ per insertion.
The short-list errors above and the errors before the replacement
give $\sup_{N,U}|e_{ij,N,U}|=o(1)$ as $x_{\rm w}\to\infty$.
The ratio $L$ and the column constants are fixed before choosing
$m$. There are only finitely many profiles at that $m$. Now fix
$x_{\rm w}$ large enough that $n\ge m$ and the **sum** of these
suprema is at most $1/8$. Keep $x_{\rm w},d,n$ fixed from now on.

### The sign and the denominator

For the original microscopic numerator use the rank selection
and Pfaffian identity in Separation (1) and Pair §1. Off the
four-dimensional pure kernel its value is zero. On that kernel
write $a_y$ for its evaluation rows. A paired basis gives a
permutation $s$ of the row labels, a unit phase $\eta_y$ and an
antiunitary $J$ with $J^2=-1$ such that
$a_{s y}=\eta_y J a_y$. Applying antiunitarity to $Ja_y,a_y$
proves $\langle a_y,Ja_y\rangle=0$. The two rows have equal norm.
For $g\ge0$ constant on each pair, Bessel on those two rows gives
$$
 \begin{aligned}
 \sum_y g(y)\tfrac12|\langle a_y,a_x\rangle|^2
 &=\tfrac14\sum_y g(y)
  \left(|\langle a_y,a_x\rangle|^2+|\langle a_{s y},a_x\rangle|^2\right)\\
 &\le \tfrac12\|a_x\|^2 \sum_y g(y)\tfrac12\|a_y\|^2 .
 \end{aligned}
$$
Multiply by the other nonnegative profile and sum over $x$ to
get $t_i t_j-u_{ij}\ge0$. The nonnegative reduced Pfaffian and
the squared source weight preserve the sign. The marginal statement
uses the actual tag integration of Pair §1. Individual terms in
an auxiliary series need no sign.

Let $\mathcal B$ be the patch and $\mu$ probability Haar measure
on all held terminal links. In the units of Pair (10) choose positive
constants $b_j$ independent of depth such that
$$
 \mu(\mathcal B)\ge (b_1 n^{-12})^{4n^4},\qquad
 W_N(U)A(U)a_0^8h^{-4}
 \ge \sigma_0:=e^{-b_2(1+x_{\rm w})n^4}(b_3/n)^{6n^4-4} a_0^8 h^{-4}.
$$
Write $I_i=d^4\int_{\mathbb T^4_1} f_i$ and
$D=\sum_{\mathcal J} I_i I_j>0$. Use one denominator
$Z_N=e^{-u_0^P}\mathcal Z_P$, with $0<Z_N\le C_P$. If $F_N$ is the
sum of the compensated pair marginals on $\mathcal J$, then
$$
 P_N=\frac{\int F_N\,d\mu}{Z_N D}
 \ge \gamma:=\frac{\mu(\mathcal B)\,\sigma_0(3/4)}{C_P D}>0.       \tag{4}
$$
Indeed (2)–(3) give the integrand bound on the patch and the
microscopic argument gives nonnegativity elsewhere. The constants
may be small. No uniform lower bound as $x_{\rm w}\to\infty$ is used.
The same $P_N$ is the weighted sum of **unit-integral** separated
readings with weights $I_i I_j/D$. This normalization will be used
in the comparison with A.

## 3. Eliminate the primitive using finitely many observations

Use $q=\bar{\mathsf Q}_-$ in the convention of Descent (2).
Set $E=\mathcal Q_6$, $V=E^{\mathrm{Spin}(4)\times\mathbb Z/4}$ the neutral scalar subspace,
$W=\mathcal Q_{13/2}$ and $Y=\mathcal Q_{11/2}$. Denote the
inclusion by $i:V\to E$, the restriction of the charge by
$Q:V\to W$ and its action on $Y$ by $d_Y:Y\to E$. In Ring §1
the larger sector $\mathcal R$ fixes left spin zero, right **weight**
zero and charge zero. Full rotation invariance implies those spin
conditions. We use the restriction of Ring, Theorem 1(b), to
$V\subseteq\mathcal R$,
$$
                     i(\ker Q)\subseteq d_Y(Y).                     \tag{5}
$$
The image of all of $Y$ need not be contained in $i(V)$.

Let $\ell_j$ be any separating collection of complex linear
observations of $W$. There is a finite list for which
$a=(\ell_j)_j:W\to\mathbb C^k$ is injective. Indeed the open
sets where each reading is nonzero cover the compact unit sphere.
This also works when $W=0$. Suppose $b_r$ is the same list with
smoothed tests, converging on each vector to $a$. Evaluation at
a basis identifies this convergence with operator-norm convergence.
Choose $K>0$ with $\|w\|\le K\|aw\|$. For small $r$,
$K\|a-b_r\|\le1/2$, whence $\|w\|\le2K\|b_rw\|$ for **all** $w$.

Choose a linear section $s$ of $Q$ on its image. For $x\in V$
the difference $x-sQx$ belongs to $\ker Q$. By (5) there is a $y$
with $d_Yy=i(x-sQx)$. Thus
$$
 \|ix-d_Yy\|\le 2K\|i s\|\,\|b_rQx\| .                              \tag{6}
$$
This only bounds a difference. Neither $\|x\|$ nor $\|y\|$ must stay
bounded as $r$ decreases.

Let $N$ now stand for the ordered regulator indices, first the
microscopic cutoff at a fixed A period, then the A periods on the
chosen trajectory. An eventual bound holds for all sufficiently
late periods and then all sufficiently late cutoffs of each such
period. For clarity the letter $N$ in (3) also suppresses the A
period. Let $r$ shrink along the interior collision levels. The
following four tests suffice for (4) to pass to the chiral constant.

* There are $x_r\in V$ with $b_r Q x_r\to0$.
* For all small fixed $r$ the complex linear readings
  $m_{r,N}:E\to\mathbb C$ satisfy
  $|m_{r,N}(z)|\le C\|z\|$ eventually for each fixed $z$, with the
  same $C$ for all $r$. The onset may depend on both $r$ and $z$.
* At each such $r$, $m_{r,N}(d_Yy)\to0$ for each fixed $y$.
* For every $\delta>0$, for all sufficiently small fixed $r$,
  eventually in $N$ one has
  $|P_N-\xi-m_{r,N}(ix_r)|<\delta$.

In fact choose $r$ so the last test holds with $\delta/3$ and
$2CK\|i s\|\,\|b_r Q x_r\|<\delta/3$. Choose a corresponding $y_r$
in (6) and **freeze both**. For all sufficiently late $N$,
$$
 \begin{aligned}
 |P_N-\xi|
 &\le |P_N-\xi-m_{r,N}(ix_r)|\\
 &\quad+ |m_{r,N}(ix_r-d_Yy_r)|+|m_{r,N}(d_Yy_r)|<\delta .
 \end{aligned}                                                        \tag{7}
$$
Consequently $P_N\to\xi$, $\operatorname{Im}\xi=0$ and
$\operatorname{Re}\xi\ge\gamma$. Even if $y_r$ grows rapidly this
argument never needs a rate for $m_{r,N}(d_Y y_r)$ uniform in $r$.
A bound for a fixed basis of $E$ and Ward convergence on a fixed
basis of $Y$ suffice by linearity and equivalence of norms.

## 4. Moving the regulated profiles

We explain why the large separated pairs in (4) can be compared
to **any fixed** sufficiently small rotated test pair. Denote the
regulated P reading of unit-integral test functions by $S_N(f,g)$.
For fixed profiles with disjoint supports it suffices to know
$$
 S_N(\partial_\mu h,g)\to0,\qquad S_N(f,\partial_\mu h)\to0           \tag{8}
$$
when the support of $h$ is separated from the unchanged test.
Here $S_N$ denotes the bilinear extension in (8).

If two alternatives for the first profile have the same integral
and are supported inside a common coordinate rectangle away from
the second, their difference is a sum of four compactly supported
derivatives in that rectangle. To see this, subtract from the
difference the product of a unit-integral bump in the first
coordinate and the integral in that coordinate. The resulting
function has zero integral on every first-coordinate line, so its
antiderivative starting at the lower endpoint is compactly supported.
Repeat with the remaining marginal in each successive coordinate.
The final constant is the total integral of the difference, zero.
The second profile admits the identical construction. Thus each
such move has error tending to zero by (8).

For the cubes of §1 shrink the profiles to balls inside those
cubes. Fix the reference shapes in disjoint small balls with
disjoint enclosing rectangles. For any two ordered configurations
of distinct centers, one can move one center at a time avoiding
the other. For example choose two distinct waypoints away from
all endpoints. Move to these and then to the new configuration,
using paths in the torus minus one point, which is path connected.
Each path image is compact and has positive distance to the
fixed point. Subdivide so each consecutive pair fits inside a
coordinate rectangle avoiding that point. After the finite paths
have been chosen, first shrink both endpoint bumps to fit all
these margins. The necessary shrinking and restoration steps
stay in their original rectangles. All comparisons are therefore
finite sums at fixed $r$. The number and size of rectangles can
depend on $r$. Neither a derivative bound uniform in the separation
nor a limiting distribution on the full punctured torus is used.

For a finite family of rotations with weights adding to one, write
$Q_{r,N}$ for the weighted mean of the small pair readings.
Subtract the same reference pair from every term in $P_N$ and
$Q_{r,N}$. This proves $P_N-Q_{r,N}\to0$ at each fixed $r$.
For the last test of §3 it thus suffices to use $Q_{r,N}$ in
place of $P_N$, with half the desired tolerance.

## 5. Which regulated readings have to be controlled

This section gives the reduction at the level of regulated
observations. The word “finite” concerns the number of probes
at **fixed** scales and accuracy. The estimates as the scales
vary are indispensable. We neither posit a uniform cutoff
threshold for all scales nor infer a uniform estimate from a
finite computation.

### 5.1. Precise use of the inputs

Fix one zero-energy A selection with the common schedule and the
delays of Functional §1. Use the comparison of the two older fields
in Functional §4 to identify the raw Pair insertions with
$\varphi=\mathsf M_+$ on fixed separated tests up to errors tending
to zero. This identification includes their normalization. Use
the same lifts and the same subtraction of the A expectation in P.
At a finite cutoff use fixed linear representatives of a quotient
basis, extended by linearity. The maps below are exactly linear
even before the quotient relations have become exact.

Here are the needed estimates in terms of the originals.

* Use the uniform finite-order test bounds from Functional §3 for
  one local field, for a separated pair and for a current with
  at most two other separated insertions. For a fixed support margin,
  require the bounds on the corresponding compact families of tests.
  Use microscopic translation covariance on a chart as in the last
  paragraph of that section.
* For those spectators require decay of the A null representatives
  used below, as proved under the comparison assumptions in Functional
  §4, (7). In particular this is required for the current divergence,
  the two descent relations and the relevant components of the
  charge. The A null relations are statements in the quotient. Their
  transfer to P needs the actual estimates on the lifted remainders.
* Use the common short-distance comparison in Functional §5, (9).
  For P it is needed only for two chiral tests with no spectator
  and for a current shell with one field with at most one spectator.
  For A we use the estimates also on finite lists of separating
  words and their signed variations. For P one may formulate each
  estimate as an eventual bound at fixed radius, allowing an
  arbitrarily small additional error after the two regulated limits.
  Its leading constant must be independent of the small radius.
  At the current shell the field weight is at most $11/2$.
* Use the A Ward identities, rotational and charge covariance, the
  terminal positivity inputs of §2 and (5). For the sector statement
  additionally use the local sector and energy estimates in §6.

For example, if using the limiting version of Functional (9), use
the further sequence selected there. For each fixed radius a bound
on the limiting number gives the eventual bound just stated, with
any positive slack. An integral over a compact set of centers can
be taken first in the tests. Approximate it by finite quadratures
on subcharts with a common separation margin. The finite-order
bounds control the quadrature error by the smooth-test seminorms
of the translated factors, uniformly in the regulators at that
fixed radius. Taking increasingly fine quadratures gives the
claim with arbitrary slack. A countable list of levels, basis
fields, profiles, quadratures and error tolerances suffices.
Equivalently use the eventual estimates directly. Arbitrary
continuum limits of P and arbitrary choices of bare couplings
are outside the claim.

### 5.2. A bound independent of the profile radius for one-point terms

Write $\psi_{r,z}(u)=r^{-4}\psi((u-z)/r)$ for a radial test of
integral one, supported inside a short chart. Let
$m_{r,N}(V)$ denote the normalized P expectation of
$\overline O_N(V;\psi_{r,0})$ centered with the A prescription.
Choose a nonnegative smooth test $g$ of integral one supported
in a smaller fixed chart, with room for all these small translates.
For a microscopic mesh of size $\eta$ put
$$
 G_{\eta,r}=
 \frac{\sum_{z\in\eta\mathbb Z^4}\eta^4 g(z)\psi_{r,z}}
      {\sum_{z\in\eta\mathbb Z^4}\eta^4 g(z)} .
$$
For small enough $\eta$ the denominator is positive. Mesh translation
covariance makes the reading of $G_{\eta,r}$ equal to $m_{r,N}(V)$.
One can choose all lifts in the same chart. For fixed $r$ these
tests tend to $g*\psi_{r,0}$ in every fixed smooth seminorm by
ordinary Riemann sums. For every multi-index $\nu$,
$$
 \|\partial^\nu(g*\psi_{r,0})\|_\infty
 \le\|\partial^\nu g\|_\infty\|\psi\|_1 .
$$
The derivative falls on the fixed test. Thus the one-field bound
of §5.1, applied to a fixed basis, gives the second test of §3.
At no stage is an $r$-independent rate for the Riemann sums required.

### 5.3. Recovering just the Ward readings used here

For a fixed insertion of a field $V$ of weight $w$ and a fixed
separated spectator $W$ (possibly the empty word), choose $F$
equal to one near the insertion and zero near the spectator.
The desired difference for the normalized P readings is
$$
 P_N\big(J_\mu(\partial_\mu F)\overline O_N(V;g)W\big)
       -P_N\big(\overline O_N(qV;g)W\big).                           \tag{9}
$$
Here $P_N(\cdot)$ denotes the regulated normalized functional.
In (4) $P_N$ without an argument denoted the fixed sum.
For a spectator originally to the left, the current has to pass
that spectator with the graded sign. We use the order in (9) first.

Take a further interior radius $s$. Form a shell around
$\chi_{s,z}$ with $\int\chi=1$, by rescaling a fixed cutoff equal
to one near its support. As a normalized four-dimensional test
the derivative of the cutoff contributes $s^3$. The output order
$w+1/2$ in Functional (9) gives the error power
$$
        3+(w+1/2)+1-(7/2+w)-1/10=9/10.
$$
The A scalar for this pair is zero by the A Ward identity at
zero vacuum energy. Write $L_s$ for the common coefficient after
multiplication by $s^3$. Smear the center with $g(z)\,dz$.
Replacing the small cutoff by $F$ costs a term tending to zero
in the regulated readings at fixed $s$. Indeed their difference
vanishes near both the current's partner and the other insertions,
so the current divergence is an A null field on those separated
tests. Use a partition of unity if the difference crosses a seam.
Thus in A, and in P with the slack of §5.1, the difference
$$
 \nu\big(J_\mu(\partial_\mu F)
       \overline O(V;g*\chi_{s,0})W\big)
  -\nu\big(\overline O(L_s;g*\psi_{s,0})W\big)
$$
is bounded by $C_{g,W}s^{9/10}$. In this display the regulated
symbols denote the corresponding representatives if $\nu=P_N$.

Choose finitely many A readings of the second term separating
$\mathcal Q_{w+1/2}$ at $s=0$. They do so uniformly at small $s$
by the argument preceding (6). In A, the first term is the
corresponding reading of $qV$ against $g*\chi_{s,0}$.
The difference between the two smoothed tests on this **fixed**
$qV$ tends to zero. It follows that $L_s\to qV$. In the P readings
the smoothed tests have bounded seminorms for fixed $g$ and all small
$s$. The one-field and separated bounds therefore control replacing
$L_s$ by $qV$. The two smoothed $g$ tests tend back to $g$.
For each accuracy first choose $s$ making these errors small, then
take late regulators at that $s$. This proves that (9) tends to zero.

With $W=1$, current conservation applied to $1-F$ shows that the
first term tends to zero. The spinor current is periodic on P.
This gives the third test of §3 on the fixed primitive basis, with
$g=\psi_{r,0}$ for each fixed $r$. With two separated insertions
use $F$ at the first and $1-F$ at the second. The two derivatives
sum to zero. Commuting the current past the first odd insertion
gives the minus sign in
$$
 P_N\big((q a_\mu)(h)\varphi(g)\big)
       -P_N\big(a_\mu(h)(q\varphi)(g)\big)\longrightarrow0 .
$$
Now $q\varphi=0$ and $q a_\mu=\partial_\mu\varphi$ by Descent (2)
in A. Transfer the null differences on these particular P tests.
Integration by parts proves (8). Interchanging the two even chiral
insertions gives the other slot. This procedure does not assume a
finite-spacing conserved supercharge.

### 5.4. What is averaged and why

Take a fixed ordered pair of smooth unit-integral profiles in
separated balls. Scale it by $r$ about zero. For A its expectation
is $\xi$ by Ring, Theorem 2 and the separated Ward identity.
Write $D_r\in\mathcal Q_6$ for the coefficient in Functional (9)
with the same $\psi$ as above. The error is $O(r^{9/10})$.

The projection onto $V$ for the compact rotation and charge group
on $E$ is a convex combination $\sum_l p_l U_l$ of finitely many
group matrices. Indeed the Haar average belongs to the closed
convex hull. The hull is already compact since by affine dependence
a finite convex combination in real dimension $b$ reduces to at
most $b+1$ terms. Fix these matrices before the collision. Put
$i x_r=\sum_l p_l U_l D_r$.

For each rotation take its rotated pair and the common coefficient
$D_{r,l}$ in Functional (9). In A the same expansion holds with
$U_l D_r$ by covariance. The charge-modulo-four operation leaves
the product of the two chiral insertions unchanged. The radial
output test is rotation invariant. Subtract the two estimates
in A and smear the center with the fixed finite separating tests
of $E$. The smoothed observation matrices are uniformly injective
as in §3. Thus $\|D_{r,l}-U_lD_r\|\le C r^{9/10}$. By §5.2 at
each fixed $r$ the corresponding replacement in P costs at most
$C' r^{9/10}$ eventually. No rotation symmetry of P is needed.
Taking the finite convex combination proves
$$
          |Q_{r,N}-\xi-m_{r,N}(i x_r)|\le C''r^{9/10}+o_N(1)
                                                                    \tag{10}
$$
in the eventual sense of §5.1. By §4 this gives the fourth test
of §3.

Finally use a finite set of A words detecting $\mathcal Q_{13/2}$.
With the signed variation $qW$ of such a word, the original
product and the scalar give zero against $qW$. This uses the
A Ward identity and $q\varphi=0$ on separated supports. Apply the
expanded identity with $U_l D_r$ against $qW$, then move the charge
onto the even coefficient. After smearing the center we obtain
$\|b_r Q x_r\|\le C r^{9/10}$ exactly as in Nonvanishing (10).
Here $b_r$ uses the smoothed test on the charge output. This proves
the first test of §3. In particular (7) applies without estimating
$\|D_r\|$ by a constant.

## 6. Sector application and limits of the result

For a sector with the hypotheses in Descent §2 let $v$ be the
sector mean of $\varphi$. Write $M:E\to\mathbb C$ for the mean
on centered local fields in this sector. In finite dimension $M$
is continuous. It vanishes on $d_Y(Y)$ by the sector Ward identity.
Suppose the scalar-sector expansion gives coefficients $y_r\in V$
and readings $b'_r\to a$ such that
$$
       v^2-\xi-M(i y_r)\to0,\qquad b'_r Qy_r\to0 .                    \tag{11}
$$
These are separate from the regulated P data. In the point
expansion of Ring, Theorem 2 the averaged coefficient is within
$O(r^{1-\varepsilon'})$ of an exact field and the scalar is
$\xi$. Specifically, in Ring §6, lines 400–426, the neutral
rotation average before replacement by an exact vector is in $V$.
Its charge has norm $O(r^{1-\varepsilon'})$ so one can use that
average for $y_r$ and $b'_r=a$. The sector use of this assertion needs the energy remainder
and the fixed spatial direction argument in Descent §2, lines
156–168. In particular one first takes the expansion in the common
theory. One cannot infer fiberwise norm convergence just from
convergence after integrating sectors.

Apply (6) to $y_r$ with $b'_r$ to get $M(i y_r)\to0$. This proves
$v^2=\xi$. A direct sector proof of that equality suffices too.
Therefore in every sector to which the preceding estimates apply,
$$
 |v|\ge\sqrt\gamma,\qquad
 \left|\frac{1}{2v\cos(t/2)}\right|
       \le \left(\tfrac74\sqrt\gamma\right)^{-1}\quad (|t|\le1).
$$
We used $\cos(t/2)\ge1-t^2/8$. The bound is independent of the
sector norm of $M$. In particular it survives the simultaneous
almost-everywhere choice of the countably many test identities.
It does not give a common bound on the remaining constants in
the [mass threshold argument](gap_common_cutoffs_dec27.md).

### Formal scope

The [twenty Lean modules](../mass_gap_formal_20261227/XuGap/CommonChiral.lean)
audit 41 results. The final theorem **common_chiral** combines the
transfer, the normalized lower bound and (11). The inputs are
explicit. The following table identifies where each implication
is proved.

| Modules | Statements |
|---|---|
| MagneticRows, MagneticPartition, MagneticFrame, MagneticBoxes, MagneticErrors | (1)–(2), the box count implication and the error budget |
| PairBessel, PairSign, MagneticSign | Positivity under the row pairing and its derivation from the antiunitary symmetry |
| MagneticIntegral, MagneticMargins | The patch and denominator implication (4), assuming the original marginal sign and the terminal representation |
| WardQuotient, WardDetectors, WardStability, WardSmoothing, WardTransfer | Finite observations, stability, (6) and (7) |
| WardPaths, WardHandoff | Finite chains and the comparison of the weighted sums from the edge limits |
| MagneticRoot, SectorCoefficient, CommonChiral | Reality, positive lower bound, the sector implication and the inverse estimate |

The physical identification, the construction of the test profiles,
the regulator estimates, the specific Ward and collision comparisons
and the disintegration are mathematical inputs or written arguments
as detailed above. The Lean checks of their consequences do not
discharge those physical inputs.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
