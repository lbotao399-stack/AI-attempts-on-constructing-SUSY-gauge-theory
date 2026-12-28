# A uniform lower bound on the physical denominator throughout the coupling interval

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Adjoint overlap C18, D08, D09 and the vacuum selection used in F05.
Input main **018e16956773b08c88b7b3ab39ffb72d97f7f1ec**.

## 1. Statement

Use the original fixed-ratio integration, before any change of schedule.
There is one adjoint Majorana field with the massless half-overlap,
periodic gauge links, spin antiperiodic in all four directions, the
fixed smooth gauge collar, zero angle and trivial imposed center.
Use the original positive exponent, orientation, saturated insertions
and one physical partition function. Call the physical ensemble A.
The comparison below introduces no change of its bare parameters.

Use the estimates of the cited adjoint construction, with their
hypotheses, including their [November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
In particular the analysis uses the one-box trace identity, local
current conservation, reflection estimates in small cells and bounds
on the actual lifted integration. We specify the citations below.
No mass gap, vanishing of the energy, four-space limit, choice of a
pure vacuum or positivity conjecture for a periodic supertrace is
used in this proof.

Keep the choices of Pair through the cover reserves, ratio $L=3^k$,
letter weight $h$, large reference $x$ and $n_0$. In this note

$$
 d_i=3^i,\quad v_i=d_i^4,\quad a_s=(n_0L^s)^{-1},\quad
 V_s(i)=v_i a_s^{-4},\quad I=[0,R_x/8],\quad x_*=x+\delta .
$$

Here $R_x=r_0/8$ as in Vacuum. Use A at depth $N$ with the fitted
couplings of Trajectory and Hierarchy. All arguments $\delta$ of
compensated partition functions are **displacements**, so the disk
coordinate of Small boxes is $z=\delta/R_x$. Put

$$
 D_{i,N}(\delta)=e^{-u_{0,i,N}(\delta)}
              \mathcal Z_{A,i,N}(\delta),\qquad
 H_{i,N}(\delta)= M-\frac{\log D_{i,N}(\delta)}{V_0(i)} .
$$

The total constant $u_{0,i,N}$ and the bound $M$ are those of Small
boxes (1), including the bare constant. The pressure is in terminal
site units. Choose **one** fixed auxiliary side $b$ as in Pair (1),
the least power of three with $n_0 b\ge x^{1/4}S_x^{-3/8}$ for
$S_x=\exp((\log\log x)^2)$. Write $v_b=b^4$. We work with
$d_i\ge b$. This includes every sufficiently large period.

**Theorem 1.** There is $H_*<\infty$ such that for every such $i$
and **every** locally uniform cutoff limit $D_i$ one has

$$
 \min_I D_i\ \ge\ \exp\{(M-H_*)V_0(i)\},\qquad
 0\le H_i=M-V_0(i)^{-1}\log D_i\le H_*.
 \tag{1}
$$

For the same period there is $N(i)$ such that for **all**
$N\ge N(i)$ and $\delta\in I$,

$$
 D_{i,N}(\delta)\ge \tfrac12\exp\{(M-H_*)V_0(i)\}.
 \tag{2}
$$

The constant $H_*$ is independent of the period, displacement and
sequence, and may depend on the fixed construction parameters.
The onset may depend on the period. In particular no bound uniform
in a simultaneous large-volume and small-spacing limit is asserted.
At a fixed period (2) also applies along any sequence of real
displacements in $I$.

Here is a more precise identity. Put P of Vacuum §1 on the side $b$,
with **the A bare parameters from $(i,N,\delta)$** and the very same
spacing. Thus spin is periodic, with the magnetic seam in plane 12
and no second flux. Set

$$
 B_{i,N}=e^{-(v_b/v_i)u_{0,i,N}}\mathcal Z_{P,b,N},
 \qquad F_i=v_i^{-1}\log D_i-v_b^{-1}\log B_i .
 \tag{3}
$$

Take common locally uniform limits, writing $B_i$ for the limit of
$B_{i,N}$. With $e_i=-m_i/a_i$ and
$\varkappa_i=(\pi^2/3)\beta'_\infty$ of Vacuum (8), (13), we prove

$$
                     F_i'=4\varkappa_i e_i .
 \tag{4}
$$

Here $a_i$ in the energy fraction denotes the positive algebra
coefficient, distinct from a mesh spacing. Any further choice of
functional and charge data in the one box gives (4). We first prove
it only where $D_i>0$, which suffices to exclude every zero.

The comparison of two sides is useful because the **smaller**
integral has a fixed upper bound on a complex neighborhood and a
fixed positive lower bound on the real interval. Its derivative
costs a constant. A bound on a ratio with both numerator and
denominator in the large volume would allow common zeros.

## 2. Bounds before taking the cutoff limit

### The small torus

On a fixed complex neighborhood $\mathcal U$ of $I$, and for real
$\delta\in I$, respectively, we have

$$
 \sup_{\mathcal U}|B_{i,N}|\le C_x,\qquad
 \inf_I B_{i,N}\ge c_x>0 .
 \tag{5}
$$

Both estimates hold for every $d_i\ge b$ and $N\ge1$. We give details
because Pair states (4) on retained periods and for real fits. Only
its vacuum estimate is needed. Neither conditioning on a favorable
A vacuum nor convergence of the A columns enters the argument.

Keep the original centers, coefficients and deterministic tests on
both sides. Use for example $|\delta|<R_x/2$ for $\mathcal U$.
Trajectory (4)–(6) gives the complex disks for the numerical inputs
and holomorphy. Use the estimates **before fitting** in Fixed
comparison §2, (3). We recall why the absolute bounds in this use
apply on these disks. Write $n^b_s=b/a_s$, $T_s=n^b_s/b_s$ with
$b_s=\lceil(\log x_s)^2\rceil$. At the initial level
$n_0 b/b_0^2\to\infty$ with $x$, and at each step
$T_{s+1}\ge(L/2)T_s$. The stronger requirement
$n^b_s\ge B b_s^2$ of Fixed comparison therefore holds throughout.

Lift common short lists on the smaller side, using the decisions,
exclusion lists, kernel paths and guards of Fixed comparison. This
works at any root since $d_i/b$ is integral. On a lift undo the
spin signs and the seam conjugations by the local trivialization.
They give isometries also on complex entries. For a kernel presented
by endpoints keep its different translates separately. In a trace,
the free or curved term that changes under this identification has
a winding path. On all other lists the fixed numerical parameters
are exactly the same. This includes every branch test, which uses
the original real scales, independent of the displacement.

For the cost of the deletions one uses the spare exponential on
long covers or paths and the extra row exponent on either input,
as in the proof of Fixed comparison (3). In particular this bounds
the changed stationary increments and constant **per site**.
All such estimates are sums of absolute bounds in the trial
disks. The complex bond normalization in Reset (7) uses the same
branch. Its site count and the chart constants there scale exactly
with volume. The log determinant and Gram terms use the kernel
estimates of the same comparison, with the identity term kept
on both sides. No lower bound on a complex integral occurs in
these deletions. On a changed seam inside a fixed period one uses
the same lifts as in Vacuum, Lemma 1(b), which includes the complex
disk. Thus before refitting the one-step error is bounded by
$C x_s^C e^{-cT_s}$. In this proof there is **no** refit on P.

To iterate the bound, leave the small residual readings as entries in
the regular and exceptional arrays. Subtract precisely the A numbers,
including the common scalar per site. As in Pair §2 the principal
term with one difference may lose all $L^4$ children. In the other
terms distinguish a differing occurrence before applying the hit
bounds. Use the value estimate with its flags on a failed branch.
These absolute estimates cost at most $C x_s^C$ times the input
difference, on a small enlargement of the original bounds, also for
a missed short constant. In particular this use of a nonzero
constant does not require an improved estimate for a row with
short zeros. At entry the bare scalar agrees per site. Since
$\log(C x_s^C)\le cT_s/8$ after the fixed delay, decreasing $c$ first
if needed, downward iteration gives

$$
 \sum_{t\ge s}\left(\prod_{s\le j\le t} C x_j^C\right)e^{-cT_t}
       \le C'e^{-c'T_s}.
 \tag{6}
$$

Indeed $\sum_{j=s}^t T_j\le 2T_t$. This closes the enlargement since
$T_s$ dominates every fixed multiple of $\log x_s$ for sufficiently
large reference. A change of any fixed power in the product costs at
most a further delay. The total change of emitted constants is bounded
by $C\sum_{s\ge0} n^b_s^4 e^{-c'T_s}$. One can either keep a residual
inside the arrays or extract it and count it once in this sum.

Pair the terminal density as in Small boxes (1), using the P site
count $(b/a_0)^4$ and its arrays just bounded. This proves the first
estimate in (5), since that count is fixed. Holomorphy of $B_{i,N}$
also follows directly from the finite integral and the A scalars.
For the lower bound now restrict to real displacements. The same
estimates give the residual size required by the vacuum part of
Pair (4). Its proof uses the weak neighborhood, the nonzero free
overlap (each color has an antiperiodic component in its momentum),
and the nonnegative physical marginal on its complement. The needed
fit bounds and delay hold on the entire interval. The selection of
a limit for a bilinear in Pair (2) is unnecessary for the empty
word. These arguments give (5) uniformly as claimed.

Consequently the limits $B_i$ in (3) exist after further extraction
by normal families. They satisfy (5) and

$$
               \sup_I |(\log B_i)'|\le C_x'
 \tag{7}
$$

by Cauchy's inequality on a smaller neighborhood and real division.
In particular there is no use of a logarithm of the periodic
partition function on the entire complex disk.

### The large torus

Small boxes (1), Periods (3), Target §1 and Hierarchy §3 apply to
any prescribed cutoff sequence. At every fixed $i$ each limit
$D_i$ is analytic near $I$, real nonnegative there on the real
axis, and not identically zero. For the last assertion use the
real maximum in Periods (3) and convergence on a compact disk
containing its interval. Thus it has only finitely many zeros
on $I$. By Vacuum, Lemma 6(a),

$$
   \int_I e^{\theta_0 H_i}\,d\delta\le C,\qquad \theta_0>0 ,
 \tag{8}
$$

with $C,\theta_0$ independent of $i$ and of the sequence. The proof
uses only the common upper bound and the real maximum, with the
Jensen count in Target §1. In particular it allows $H_i=+\infty$ at
the zeros. The estimates in Lemma 6(b) give, away from those zeros,
for every fixed $\eta>0$,

$$
                    |e_i|\le C_\eta e^{\eta H_i}.
 \tag{9}
$$

We use the pointwise estimate there, before (22)–(25) of Vacuum.
It uses reflection on the A torus and (19)–(21) with $D_i>0$
at the given point. In the bound on $m_i$ the coefficient of $H_i$
in the exponent is $(\ell/a_0)^4$ for the chosen physical cell side
$\ell$. The inverse of the positive current coefficient costs an
arbitrarily small additional multiple by Powers (3) at the level
used in (21). This is why it suffices to take a fixed small cell
before varying the period or the coupling. Neither (8) nor (9)
uses the desired uniform bound (1). A given sequence can always be
refined for the other countably many boxes and shifts of Vacuum §5
without changing $D_i$ or $B_i$.

## 3. Subtractions on two different tori

We give the transfer used in differentiating (3). In this and the
next two sections fix $i$ and $\delta$ with $D_i(\delta)>0$.
The cutoff goes to infinity first at these two fixed physical sides.
For any translational sum $Z$ write

$$
 {\cal L}_N(Z)=
          v_b^{-1}\omega_{P,b,N}(Z^b)
              -v_i^{-1}\omega_{A,i,N}(Z^i).
 \tag{10}
$$

The two expectations in (10) are normalized. Only for this comparison
do we divide the P integral by its own vacuum, which (5) permits.
An insertion in A always has the original A denominator.
A mark without a superscript in (10) stands for a **rule**, used
once on each lattice. For an integrated field this means the same raw
coefficients and the same subtractions **per cell** at each level, all
taken from A. For a pair summed over positions on the grid $a_q$ it
means the same two profiles in the chart at every grid point. Use the
same lifts for the two odd factors of a pair. Products on translated
charts use the spin signs in A. A change of lift for the pair gives
the product of two signs. All integrated combinations in (10) are
neutral and even. In particular a bare plaquette is counted once,
and

$$
             v_b^{-1}(b/a_s)^4=v_i^{-1}V_s(i)=a_s^{-4}.
 \tag{11}
$$

All the constants subtracted in common per site therefore cancel
in (10), even for large constants. One cannot subtract the **total**
A constant on P.

### Control of a marked error

Here are details of the estimate for errors after this cancellation.
They adapt Vacuum (4) to the two sides, using the comparison in
Pair §2 and the marked argument of Functional §§2–3. We use the
original constant ratio and no increasing schedule.

At level $s$ record the remaining regular and exceptional arrays and
the scalar emitted in the step to this level at one root, keeping
the support on that scalar for the estimate. Bound a single marked
direction in A by $k_s$. For a difference involving an integrated
pair include the joint array **after** subtraction of the one local
field. Also include the product of the two single-label bounds with
the sum over their possible common anchors as in Action (8).
For a one-label error the linear input is the error itself.
A scalar already removed is outside the next step. In these
paragraphs use the absolute coefficient norms of the input proofs,
with their derivative and support reserves.

For precision, suppose the size bounds on the A lists including
the scalar increments are $\le C L^{Cs}$, tend to zero at each fixed
$s$ as the error parameter goes to its limit, and the same holds for
the product bounds when a pair is present. Factors polynomial in
$x_s$ or $L^s$ are allowed. The top lists agree on short lifts, or
differ there by a tail with the same estimates as the deleted lists.
In each of the applications below we claim

$$
                     {\cal L}_N(\text{error})\longrightarrow0 ,
 \tag{12}
$$

in the order of limits of that application. Here and below the scalar
subtractions in the two terms of (10) are identical in the sense
of (11). We justify the claim on the actual one- and two-label
recursions.

* **One step.** Cut both geometries to short lists at the smaller
  width as in §2. By the spare cover on the actual array an omitted
  list of a marked input or output costs a factor $C e^{-cT_s}$,
  with polynomial losses allowed. For an input kept on the lift
  one can lose the same factor through a long path, a changed
  kernel or the changed unmarked input in (6). Otherwise the only
  source of a difference is an incoming marked difference. A
  distinguished linear occurrence costs at most $C x_s^C$ times
  its size. Use Connected (2)–(3), and for dimension four the
  absolute estimate of Step before imposing vanishing readings,
  with all $L^4$ preimages. In a difference the short tests
  need not vanish. A second distinguished input is bounded
  by the absolute two-occurrence estimate, as in Action §2.
  The factors polynomial in $1+b_s+S_{x_{s+1}}$ are bounded by
  $C x_s^C$ after delay. If a root scalar is extracted, apply this
  bound before deleting its arguments. The comparison uses the
  same trial numbers, so it never differentiates a decision or a
  projection onto a changing mesh.
* **One occurrence.** For a single mark let $\epsilon_s$ denote the
  discrepancy of the remaining arrays on common lists. It satisfies
  an estimate of the form
  $$
      \epsilon_s\le B_s\{\epsilon_{s+1}
                    +e^{-cT_s}(k_s+k_{s+1})\},\qquad B_s=C x_s^C,
      \tag{13}
  $$
  also bounding the discrepancy of that step's scalar on the right.
  One may increase the exponent of $B_s$ and decrease $c$ throughout.
  Long P inputs can be estimated by the A input tail plus the
  difference on the zero-extended lists. Equivalently, retain the
  full difference from the short lifting operation in $\epsilon_s$,
  including the part on lists that fail the cut. For the operator
  applied to the lifted A input one then uses the two deletion
  estimates of Fixed comparison §2. This latter convention avoids
  assuming an improved bound on the P solution. The whole estimate
  starts at the common bare expression. A wrapped tail at birth is
  included on its own level.
* **Two occurrences.** Use separate single-label majorants before
  multiplying. For the pair in §4 below the incoming single bounds
  from Action §2 above and below $q$ can each grow by at most a
  fixed power of $L$ and $x_s$ in passing from $s$ to $s+1$.
  One can use their displayed power upper bounds, with the same
  polynomial in $q$ at successive levels below $q$. Above $q$
  increase the power of $L^{s-q}$ to absorb the scale polynomials.
  For a summation over anchor points use the bounds on each
  translated single column first and then the same incidence count
  as in Action (8). In particular below $q$ each input retains its
  factor $L^{-29(q-s)/10}$ before summing the anchor count of
  order $L^{4(q-s)}$. On the lifts the counts for the single
  columns use the same total norms over the reached roots.
  Formula (13) divided by these **majorants**, followed by (6),
  bounds each single discrepancy by its own majorant times
  $C e^{-c'T_s}$. In a product difference expand one differing
  factor at a time. This costs the product bound times the same
  exponential, allowing a further fixed power at a step.
  The remaining linear term is applied to the **joint difference
  from the local field**, since it is the same linear map on the
  joint label and on the one-label subtraction. Thus (13) applies
  to that difference with the enlarged $k_s$ above. No small
  bound on a product follows merely from smallness of its joint
  column.

On iteration, the sum of the scalar discrepancies per physical
volume is bounded by a constant times

$$
 \sum_{t=0}^N
  \left(\sum_{s=0}^t a_s^{-4}\right)
     e^{-c'T_t}\prod_{j=0}^t(1+B_j)^2\,(k_t+k_{t+1}),
 \qquad k_{N+1}=0.
 \tag{14}
$$

The same sum, with a fixed factor, bounds the discrepancy at level
zero. Finitely many levels with a different start or end convention
just add their birth terms. Since $T_t\ge T_0(L/2)^t$, the sum has a
summable majorant independent of the error parameter. For any fixed
$t$ its summand tends to zero. The order can also be a cutoff limit
followed by a second limit, using the upper limits at each fixed
$t$. Thus (14) tends to zero. The remaining arrays in A at level
zero tend to zero, and hence so do those in P and any terminal
products of the two singleton arrays. At the two fixed volumes the
absolute pairing costs a finite constant by Small boxes (1), (5)
and $D_i>0$. This proves (12).

For separated words on the P side one also has the boundedness and
subsequential convergence used below. For a fixed normalized label,
(13) with a polynomial $k_s$ bounds its terminal arrays and the
sum of emitted differences in its one-label scalars. For a subset
meeting two different fixed supports, the distance cover of
Products (13) grows at least as $c_{\rm sep} L^{19s/20}$ at high
levels. With an extra output exponent this pays the one-step
polynomials and the products of single bounds. Starting with no
joint mark at the top, induct on the subsets and down the levels
as in Functional (5). The resulting joint coefficients and emitted
scalars are summable after the root counts. One may use a smaller
separation on the torus, still positive. Pairing and (5) give the
finite distribution bounds. The one-label centering can be kept
common via (11). For the neutral fields with profile one used
below, the same one-label estimate applies on the whole torus.
Passing to further subsequences on countably many profiles and a
basis of each finite-dimensional space suffices. All limiting
expectations on these spaces are continuous in the reference
vectors. We do not need reflection positivity or a sector
decomposition of P.

## 4. The normalized trace on two sizes

At fixed $i,\delta$ with $D_i>0$ use a common further selection for
the fields and currents, denoting the limit of (10) on integrated
neutral even fields by $\mathcal L$. We claim

$$
       {\cal L}(\Theta_{\mu\nu}(1))=e_i\,\delta_{\mu\nu}.
 \tag{15}
$$

This is a version of Vacuum (9) with a per-volume subtraction and a
**different** magnetic volume. We check the use of the quotient,
the normalization of the flux and the terms that could distinguish
the two scalar subtractions.

### Relations and odd currents

The rank and charge rule holds also on the torus of side $b$.
The adjoint seams are commuting real rotations. Vacuum §1 uses
the center index with just $b_{12}=1$ and flat changes of spin
signs preserving the gap of the Wilson kernel. This gives zero
index modulo four. Equations in the separate charges can thus be
used, including the one-site bracket of Algebra (10). A second
complementary flux would invalidate this argument.

Use the null-space description of Algebra, Lemma 1 in the one-box
version of Trace §1. The needed neutral relations are spanned by
limits of the lattice relations there and in Action (21). The exact
equation, including the term $\tau_o$ in Algebra (10), applies on
each torus by the same bra and ket contractions. One keeps the
color trace of the onsite bracket on **that** torus.
In copying a local expression treat terms of the kernel crossing
the short-lift cut with their paths. The exponentially decreasing
tails in the equation-of-motion calculation, Current §4, are
summable with their derivatives on the common cover. For fixed
nonzero physical separation the error has an $e^{-c/a_N}$ factor
even after the polynomial costs in $a_N^{-1}$ of that calculation.
The insertion, including its long part, is paired by the marked
bounds. A microscopic supremum bound times the absolute microscopic
integral would not suffice.

Use precisely the **A expansion** of each relation as in Vacuum
§4. A scalar placed outside it is copied with the count (11).
The residual has size at most $C 2^N (C/L)^{N-s}$ at level $s$.
This tends to zero at each fixed $s$ and is bounded by $C 2^s$
for $L$ as chosen there. Linearity and (12) give zero on each
limiting relation in (10), including a relation written with the
bracket on the other torus by the preceding tail argument.
A total derivative gives zero on profile one in either box.
Thus $\mathcal L$ on the fields needed here descends to the
neutral A quotient. We have used no identification of the full
null spaces of the two theories.

The A current is also conserved at separated points when inserted
with the A raw coefficients on the smaller P torus. Keep the finite
coefficients $k,w,\hat u$ and the factor $a_N\Lambda_N$ of Current
(13)–(16) for A. The two bare equations with test $f$ remain valid
by Current (10) in a short lift. The gauge integration by parts
uses Haar measure at the varied link, with translated endpoints
transformed together. The exterior bracket with its contact is
unchanged locally by the same site trivialization. For a spectator
at positive distance use the exponentially small kernel tail just
described. In the equation minus the A current the error in
Current (17) has bound

$$
                C(2C/L)^N L^{3s/2}.
$$

The odd singleton emits no scalar. Estimate (13) above propagates
the error to the terminal level with limit zero. For joint terms
with a fixed separated spectator use the distance cover in the last
paragraph of §3. Giving the distinguished label the factor
$(2C/L)^N$ first leaves a fixed power of $L^s$ in the induction
there, uniformly in $N$. The $a_N^2$ correction to the current in
(14) of Current also vanishes by the bounded separated estimates.
This proves the conservation law with the original choice of
current. For a test supported away from the spectator but not inside
one lift, partition it into short charts before differentiating
and sum. This gives the law on the whole allowed support.

### Test of the stress tensor

At fixed large $q$ use the profiles $f_x,\chi_x$ of Vacuum (10)
on scale $a_q$, with $f_x=1$ near the support of $\chi_x$.
The $\chi_x$ sum to one on each torus. The index $x$ here is a grid
point, unrelated to the fixed reference. Choose identical local
profiles at corresponding grid points, lifting the chart also for
points that straddle a seam. Take the cutoff limit at this fixed
$q$ and put

$$
 {\cal J}_q=\sum_x
    \bar J_{\nu\dot\alpha}(\partial_\nu f_x)J_{\mu\alpha}(\chi_x).
$$

Here $\nu$ is summed. In A each term has expectation
$m_i t^\mu_{\alpha\dot\alpha}\int\chi_x$, by Algebra (23) and the
one-box identities of Trace §1. In P the current is a color singlet
with periodic spin, so $1-f_x$ is a valid test supported away
from the spectator. Its derivative has the opposite sign. The
conservation law makes each P term zero. Therefore

$$
                  {\cal L}({\cal J}_q)=-m_i t^\mu_{\alpha\dot\alpha}.
 \tag{16}
$$

No factor $v_i$, $v_b$ or ratio of vacua occurs in (16). On A the
constant spin test would have failed the seam rule.

To compute the same quantity from local fields use the A expansion
of Action §2 as in Vacuum (10)–(12). It gives the vector $V(q)$ of
the local field on profile one, the numerical subtraction and a
remainder. For $s\le q$ the joint difference and the corresponding
one-step scalar are bounded by

$$
    C p_q P_q L^{-(q-s)/3},\qquad P_q=L^{q/50},
$$

and the product of the two singleton inputs in the forcing by
$C p_q P_q L^{-9(q-s)/5}$ in this range, allowing fixed end
constants. Here $p_q$ is a scale polynomial. For the scalar
use the linear step on the already subtracted input and the same
two inputs in the nonlinear term. This bounds the emitted
**difference**. The unsubtracted numerical term is allowed to be
large and cancels by (11). Above $q$ use $C L^{Cs}$, by the
single bounds and the separated cover for the two inputs. For
example the scaling of the profiles and the anchor count give
only powers of $L^q$, and for $s\ge q$ these are powers of $L^s$.
Below $q$ the two displayed bounds tend to zero at each fixed
$s$, with an envelope $C L^{Cs}$ for all $q$. Thus (14) applies.
We pass first to the cutoff limit at fixed $q$ on both tori,
then to $q\to\infty$, with zero remainder in (10).

In the A quotient $V(q)$ tends to the class of
$\bar{\mathsf q}_{\dot\alpha}J_{\mu\alpha}$. The quotient is
finite dimensional and the functional is continuous on it. By
Algebra (17) the derivatives of $R$ drop out, leaving

$$
   a_i\sum_\nu t^\nu_{\alpha\dot\alpha}
           {\cal L}(\Theta_{\mu\nu}(1))=-m_i t^\mu_{\alpha\dot\alpha}.
$$

Independence of the four spin matrices gives (15). In particular
for $\theta=\sum_\mu\Theta_{\mu\mu}$ one has
$\mathcal L(\theta(1))=4e_i$.

## 5. The derivative and the lower bound

At finite cutoff use $F_{i,N}$ defined as in (3). The two constants
$u_{0,i,N}/v_i$ cancel **identically**. In the logarithmic
derivative, the coupling-independent collar and the massless
overlap contribute no derivative. The bare coupling is $\beta_N$
minus a fixed constant. In each box the action derivative counts
$6a_N^{-4}$ per unit physical volume minus the expectation per
volume of the plaquette sum $\mathsf P_N(1)$ of Trace (1).
The first count cancels too. With the order P minus A in (10),

$$
             -F_{i,N}'={\cal L}_N(-\beta_N'\mathsf P_N(1)).
 \tag{17}
$$

At this point the functional is evaluated on the *one* set of
coefficients fitted in A. Apply the decomposition of Trace (11)

$$
    -\beta_N'\mathsf P_N(1)=
       x_N^{\rm tr} O_N(\theta;1)+ y_N^{\rm tr}\mathsf Y_N(1)
                             +\mathsf Q_N(1)+\text{number}.
$$

The superscripts distinguish the coefficients in that decomposition
from the reference sequence. Copy the bare expression per site
into P. This is legitimate because the subtraction is defined in
A, with the local stencils at each root. When a kernel is evaluated
on the other torus, use the tails in §4. The number cancels by
(11), and the equation-of-motion expectation in each box is
exponentially small as in Trace, Lemma 3, including the same-site
bracket. The bound $|y_N^{\rm tr}|\le C_\epsilon L^{\epsilon N}$
is harmless for this term. The difference of the two remainder
expectations tends to zero by (12), since the one-label estimate is
$C_\epsilon L^{\epsilon N-(N-s)/3}$ with $\epsilon<1/3$. This
also bounds the input to the scalar extraction, up to the fixed
step losses. It would not be legitimate to drop the scalar of
$\mathsf Q_N$ independently on either side.

On the common selection $x_N^{\rm tr}\to-\varkappa_i$ by Trace,
Theorem 2 and its proof. This identification uses the A box
alone. The left side of (17) converges by holomorphy, locally
uniform convergence and the positive denominators at the given
point. By (15),

$$
             -F_i'=-\varkappa_i{\cal L}(\theta(1))
                     =-4\varkappa_i e_i ,
$$

as asserted in (4). If only $D_i,B_i$ were initially selected,
make further selections at the given $\delta$ to obtain the
identities of the one box. The derivative on the left is
unchanged. In particular the estimates on it below hold at
**each** point where $D_i>0$. One need not choose a measurable
family of representatives of the stress tensor.

### Excluding zeros with a uniform constant

From (3), (4) and (7), outside the finite zero set of $D_i$,

$$
 \begin{aligned}
 H_i'&=-a_0^4\left(4\varkappa_i e_i+
                              v_b^{-1}(\log B_i)'\right),\\
 |H_i'|&\le C_\eta(1+e^{\eta H_i}).
 \end{aligned}                                                     \tag{18}
$$

We used (9) and
$\frac{398}{399}\frac{\pi^2}3\le\varkappa_i\le
 \frac{400}{399}\frac{\pi^2}3$. Take $0<\eta\le\theta_0$.
By (8) the integral of $|H_i'|$ on the complement of the zeros
is at most a constant $C_1$ independent of $i$ and of all
selections. If there were a zero, approach it within an adjacent
interval of positivity. The fundamental theorem of calculus on
compact subintervals bounds the increase of $H_i$ by $C_1$ from
any fixed interior point. This contradicts divergence of
$-V_0(i)^{-1}\log D_i$ at the zero, including one at an endpoint.
Hence $D_i>0$ throughout $I$. By (8) there is a point with
$H_i\le\theta_0^{-1}\log(C/|I|)$. The same variation bound now
holds on the entire interval. We can take

$$
                     H_*=\theta_0^{-1}\log(C/|I|)+C_1 .
$$

This proves (1) and also bounds $H_i'$ and $e_i$ uniformly by
(18), (9). To prove (2), suppose for one fixed $i$ that it fails
at infinitely many depths and choose one violating displacement
at each. Pass to a common convergent subsequence of the
displacements and of the holomorphic functions above, with
uniform convergence on $I$. The limit at the resulting point
contradicts (1). This proves Theorem 1.

## 6. Consequences and scope

1. For $N\ge N(i)$ and every $\delta\in I$ one can use
   $w_* = |M-H_*|+\log 2$ in Target (3)–(4), uniformly over
   these periods. In particular at **every** intermediate
   resolution $s\le N$,
   $$
       -V_s(i)^{-1}\log (e^{-u_s}\mathcal Z_A)
          \le w_* L^{-4s}
               +\frac{C_{L,h}}{L^4-1}(1+\log x_s).
   $$
   This is the same physical vacuum at all resolutions. The
   factors $L^{-4s}$ follow by dividing the level-zero cost by
   the site count of the observing level. The absolute estimates
   for marked densities still require their own hypotheses.
2. In Vacuum §5 write $D_i^P$ for the compensated P integral
   at the **large** side $d_i$ with the A constants. Wherever
   that section's positivity of $r_i=D_i^P/D_i$ holds, (4) and
   Vacuum (13) give
   $$
       \frac1{v_i}\log D_i^P-\frac1{v_b}\log B_i
          = \text{a constant on } I
   $$
   if positivity holds throughout $I$. Indeed the two derivatives
   agree. This corollary uses that additional same-volume result.
   The proof of (1) did not assume it.
3. The bounded-deficit selection via Fatou in Target §2 is
   unnecessary for the large boxes. This clears the exception
   from the denominator on $I$. There are still separate zero
   sets for the finite separated Ward reading in Ward §4.
   This proof does not give a uniform lower bound for that
   determinant. It does not give $e_i=0$ in a finite box,
   $e_i\to0$ at every coupling, or a mass gap. In particular
   (18) bounds a first derivative. It supplies no uniform
   modulus of continuity of the derivative itself.

## Inputs

At the input revision of this paper the following are Git blobs.
The references to other proofs include their hypotheses. The
result concerns a bound in the adjoint construction. It does not
certify those proofs or a change of scientific grade.

| Source | Use | Blob |
|---|---|---|
| [Vacuum](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) | §§1, 3, 4, Lemma 6 | d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a |
| [Trace](../overlap_adjoint_20261205/overlap_trace_action_dec26.md) | §1, (11)–(12), Theorem 2 | 284a9a4bed0cebab61dec2d7a4937ac08386d964 |
| [Pair](gap_twisted_pair_dec27.md) | §§1–3, vacuum part of (4) | 0f4334c04f2629329b591f6da73ff810f4751549 |
| [Functional](gap_periodic_functional_dec27.md) | §§2–3, marked comparison method | 5b97cfa598c48f5c59d61b9f3732494cbe89a2e7 |
| [Fixed comparison](../overlap_adjoint_20261205/overlap_order_common_dec26.md) | §2 through (3) | c52916b3d8e57018f014a0f874db2deba93bd059 |
| [Small boxes](../overlap_adjoint_20261205/overlap_division_small_dec24.md) | (1) and §3 | f96d956f87a57a263ab083e8f49b8460e0f8896c |
| [Periods](../overlap_adjoint_20261205/overlap_division_periods_dec24.md) | (3) | 7cbd6f78332c2ed5471bdcd5f65be475bc184f77 |
| [Target](../overlap_adjoint_20261205/overlap_division_target_dec24.md) | §§1, 3 | 6936a3f4221a396b3ca9ba879d862c113940fb99 |
| [Hierarchy](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) | §§2–4 | d952bce1348f10fc89a440d6ccea41c82a26e0b8 |
| [Trajectory](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md) | §§1–2, (6) | 861e6c03a5bd8857304e336f339076d1115f7b58 |
| [Reset](../overlap_adjoint_20261205/overlap_occupied_reset_dec24.md) | (1), (7) and §4 | 24c9d1a2838b102f244d857bf10b0a29ab61f043 |
| [Connected](../overlap_adjoint_20261205/overlap_division_connected_dec24.md) | §§2–3 | 410a60374454c009fc491f795d845805283f7f17 |
| [Step](../overlap_adjoint_20261205/overlap_composite_step_dec25.md) | (10)–(12) | 00e1f47fca40616f1b903db9a731aa1e24dd7e00 |
| [Products](../overlap_adjoint_20261205/overlap_composite_products_dec25.md) | Theorems 1, 2, (13) | cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6 |
| [Current](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md) | (10)–(17) | c7243f773b7215c5e43a3654569860108ad099b8 |
| [Action](../overlap_adjoint_20261205/overlap_supercharge_action_dec25.md) | §2, (8)–(12), (21) | 407b0cef3ceed85256150d3a01715276e270ec4a |
| [Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) | Lemma 1, (17), (23) | 5d6e73239bb2937d3225e85794f27910c7446791 |
| [Powers](../overlap_adjoint_20261205/overlap_charged_powers_dec25.md) | (3) | 0becea78f48aaa7516c8513f9be4e1d338b00cfa |
| [Ward](../overlap_adjoint_20261205/overlap_antiperiodic_ward_dec25.md) | §4 | 6ef50c5fd45efc5c925354a156d48a4df93dede7 |
| [Common](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | §1 | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
