# The energy cannot concentrate at a real coupling

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · overlap-adjoint-20261205 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Input cba6c91ae2caf5a138cc372cfd1fa607ff3ef294.
Adjoint overlap D08, D09 and the vacuum premise for F05.

## 1. Result and the two comparisons

Use the hypotheses of Denominator and Rate, in particular the
estimates of the adjoint construction with their
[November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
We give the input pins below. Work in the original fixed-ratio
scheme. At depth $N$ use the physical side $d=3^i$, volume
$v=d^4$, spacings $a_s=(n_0L^s)^{-1}$, $0\le s\le N$, spin
antiperiodic on all axes, periodic links, zero angle and trivial
imposed center. Keep the smooth collar, the original positive gauge
exponent, one massless adjoint Majorana half-overlap with its full
orientation and saturated sources and the original single
denominator. Denote this ensemble by A.

Write $I'=[C_1,R_x/8]$ as in Rate and let $J$ be a compact subinterval
of its interior. All constants may depend on $J$ and on the fixed
construction parameters. Take the depth limit at each period first.
Use a common selection as in Vacuum §5, with any of the shifts
there. The algebra coefficient is denoted by $a$ and the energy
density by $e_i=-m_i/a$.

**Theorem.** Under these hypotheses, for each $\epsilon>0$,

$$
                   \sup_{\delta\in J}|e_i(\delta)|
                      \le C_{J,\epsilon}\,d^{-1/2+\epsilon}.
 \tag{1}
$$

The estimate is for all sufficiently large periods. It permits
varying the displacement inside $J$ and is independent of the
allowed selections. It does not concern the convergence of the
fields without further selection. In particular it does not
remove the possibility of zeros in a finite Ward determinant.
It is a statement before using a mass gap.

Here are the comparisons. For fixed $x$, fix the side $b$ of
Denominator once and for all. Take $d\ge b$ and put $v_b=b^4$.
In P use the one magnetic flux of Denominator with periodic spin
at side $b$. In B use the ordinary A boundary conditions at a fixed
side $b_B\ge b$, a power of three chosen below with $d\ge b_B$.
Use the bare parameters of the **large** A in both, with
the very same lattice spacing. Observables with the same name
use the same bare coefficients. Let $J_1$ be a slightly larger
compact interval in the interior of $I'$, with $J$ in its interior.
The numerical matching to B will be used only at displacements
where its own fit has the denominator bound of Denominator.

* P supplies the pressure subtraction. Its volume stays fixed.
  We use the two fixed-volume pressures in Denominator (3), so
  the constants $u_{0,i,N}$ cancel. Denote their difference by
  $F_{i,N}$ and its limit by $F_i$. In particular
  $F_i'=4\varkappa_i e_i$, with two strictly positive common bounds
  on $\varkappa_i$.
* B supplies a normalization by **separated** plaquette covariances.
  It will remove the coefficient of the contact of two action
  densities. It is important that this coefficient be the same
  in A, P and B. The coefficient itself need not have a finite
  limit in the argument.

Write $\beta=\beta_N(\delta)$, with the fixed collar shift omitted
from the argument because it is constant. Put
$X(f)=-\mathsf P_N(f)$ for the negative plaquette price of Trace
(1), including the average of the profile at the four corners.
Here $X$ denotes a gauge observable, not a fermion letter.
Cumulants in the three finite boxes are written with a semicolon.
Set
$$
 \begin{aligned}
 T&=v^{-1}\omega_A(X(1))-v_b^{-1}\omega_P(X(1)),\\
 V&=v^{-1}\omega_A(X(1);X(1))
                  -v_b^{-1}\omega_P(X(1);X(1)).
 \end{aligned}
 \tag{2}
$$
These quantities and all finite tests below depend on $i,N,\delta$.
At each finite cutoff the dependence of the gauge measure on $\beta$
gives the **exact** equations
$$
           F_{i,N}'=\beta' T,\qquad
           \partial_\beta T=V,\qquad
   \partial_\beta \omega_B(X(f);X(g))
                =\omega_B(X(1);X(f);X(g)).
 \tag{3}
$$

The derivatives in $\beta$ use the fixed lattice raw fields,
not the fitted representatives used later to evaluate their
coefficients. The constants $6a_N^{-4}$ from differentiating the
logarithms cancel in the first equation. These identities use the
finite integrals with no deletion of configurations.

### Removal of one scalar coefficient

We will prove the following estimates. They are uniform for
$\delta\in J_1$ and for $N$ sufficiently large at the given $i$.
There are a finite list of fixed smooth real profile pairs
$(f_j,g_j)$ on B with disjoint supports within each pair, constants
$c,C>0$ independent of $i$, and a real number $\lambda$ at each
set of regulators and parameters, such that, writing
$Q_j=\omega_B(X(f_j);X(g_j))$,

$$
 \begin{aligned}
    |T|&\le C,\qquad c\le \left(\sum_j Q_j^2\right)^{1/2}\le C,\\
    V-\lambda T&\ge-C(1+d),\\
   |\omega_B(X(1);X(f_j);X(g_j))-2\lambda Q_j|&\le C .
 \end{aligned}
 \tag{4}
$$

In the middle inequality there is **one** coincident pair. In the
last one there are two alternatives for a single coincidence with
the integrated label. The function $\lambda$ need not be
differentiable. Define $Z=(\sum_j Q_j^2)^{1/4}$. The last line gives

$$
 \left|\partial_\beta\log Z-\lambda\right|=
 \left|\frac{\sum_j Q_j(\partial_\beta Q_j-2\lambda Q_j)}
                    {2\sum_j Q_j^2}\right|\le C'.
$$

Equations (3)–(4) imply
$$
                  \frac{d}{d\delta}\frac{T}{Z}
                        \ge -C''(1+d),
 \tag{5}
$$

since $\beta'$ is positive and bounded on this interval by
Trajectory (6). We have differentiated **before** taking any
continuum limits. A subtraction of a leading positive ultraviolet
variance from another such variance with no control of its local
terms would not yield (5).

To see why this suffices, use $\tau\in J$ with $F_i'(\tau)=p>0$.
By Denominator and local uniform holomorphic convergence,
$F_{i,N}'$ tends uniformly to $F_i'$ on $J_1$ for the fixed $i$.
For large $N$ we have $T/Z\ge c_1 p$ at $\tau$. Equation (5)
gives $F_{i,N}'\ge c_2 p$ on the interval from $\tau$ to
$\tau+c_3 p/(1+d)$. Take $c_3>0$ small independently of $i$.
This interval lies in $J_1$ for all large $d$ by the bound on $p$.
The inequality passes to the limit at fixed $i$. By Rate (1),
for every $0<\eta<2$,

$$
      c_2c_3 p^2/(1+d)\le\int_{J_1}|F_i'(\delta)|\,d\delta
                                 \le C_\eta d^{-2+\eta}.
 \tag{6}
$$

This gives (1) for the positive part after taking
$\eta\le 2\epsilon$. The negative part is already covered by Rate.
We prove (4) in the remainder of the paper.

## 2. Using a fixed ordinary torus to read the local coefficients

### Numerical parameters and estimates under changes of period

Use Fixed comparison §2 at $s=0$ between A and B at the same
bare parameter. The centers on both tori start at $x$. The
hypothesis $|\beta_0-x|\le r_0/2$ holds. Choose $b_B\ge b$
large enough that the allowed error in $\beta_0$ is less than
half the distance of $J_1$ to the boundary of $I$. In fact at
level $s$ the error in the couplings and the cost of the changed
unmarked lists in (4) of that comparison are at most
$C e^{-c b_B/(a_s b_s)}$, where
$b_s=\lceil(\log x_s)^2\rceil$ is the window, unrelated to either
physical side. The side hypothesis of the comparison follows from
$b/a_0\ge B_0 b_0^2$ with the fixed $B_0$ there. All ratios of
sides are powers of three. The uniqueness in Trajectory identifies
the B integral with its own fit at the displacement
$\delta_B=\beta_0^B-x$ in $I$. This uses the common microscopic
startup, including the collar shift.

Denominator gives the terminal density and real lower bounds on
both ordinary tori, uniform in the respective displacements once
the depth is sufficiently large for each fixed side. P uses (5)
of Denominator. The A and B scalar increments can differ. Use
the total scalar of each ordinary fit in its unmarked density.
For the P density use the A scalar per site. In comparing **source
subtractions**, however, always copy the same local bare expressions
including any numerical terms, with the same coefficients per root.
We take connected expectations or subtract the means per unit
physical volume, so these numerical terms cancel.

Here is the version of the transfer of Denominator §3 needed below.
It works in either direction between A and B, as well as from A to P.
At common bare inputs denote the smaller side by $b'$ and put
$T_s^*=b'/(a_s b_s)$. For B to P one can go through A. On any
of the comparisons, a single-label bound $k_s$ at one root
in the original geometry, including the scalar emitted at this
step, gives for the discrepancy of the remaining arrays and of
the emitted scalars a bound of the form

$$
    C\sum_{t\ge s}\exp(-cT_t^*)
        \prod_{j=s}^t(1+C x_j^C)^p\,(k_t+k_{t+1}) .
 \tag{7}
$$

The sum stops at $N$, with $k_{N+1}=0$. The fixed $p$ may change
between estimates. Here a scalar refers to a single increment
before its support is deleted. A different scalar that one chooses
to place outside an expression is accounted for separately.
For a joint label include the bounds of the incoming products of
proper labels as in Denominator (13)–(14). For a sum of scalar
discrepancies per volume insert a factor $a_s^{-4}$ and sum over
$s$. All fixed powers of $L^t$ are summable against the tail weight,
since $T_{t+1}^*\ge (L/2)T_t^*$.

For the two ordinary fits the extra terms in the derivation of (7)
come from changing the unmarked arguments. In Fixed comparison (4)
one keeps the same decisions and zero-extended arrays, and bounds
also the wave changes by the estimates preceding that formula. For
a marked step distinguish the changed argument in the expansion
of Products (2). A numerical input on a trial disk uses Cauchy's
bound with polynomial disk costs. An array input uses the hit
estimate before the improvement for short zeros, keeping the flags
on exceptional terms. An unchanged marked factor is multiplied by
at most the fixed step polynomial, also for the linear output on
the dimension-four space by Step §4, proof of (3), and §5,
Lemma 4, with Connected (2)–(3) as in Products §1. This gives
the additional
error $C x_s^C e^{-cT_{s+1}^*}k_{s+1}$, allowing the same bound
with $T_s^*$ for the changes at the output. Deleting long lists
on either side costs $C x_s^C e^{-cT_s^*}$ times the indicated
size by Fixed comparison (3) and the extra exponent on the
marked lists. Thus the recursion is (13) of Denominator, with
the same estimate when the original and target geometries are
interchanged. A localized raw stencil with infinite paths at entry
uses the tail estimate at $s=N$ also. The fixed-parameter version
for A to P is already in Denominator. In the two-occurrence
use of (7) below the single sizes may be bounded by
$C_\sigma L^{\sigma s}$ for arbitrarily small $\sigma>0$. Their
discrepancies are then at most $C_\sigma L^{\sigma s} e^{-c'T_s^*}$.
Expanding a product difference one input at a time proves the
joint estimate.

Two implications will be used repeatedly.

* A bound $C_\sigma L^{\sigma s}$ for every $\sigma>0$ transfers
  with this same property. After a common scalar subtraction the
  extra scalar sum per volume is bounded. Terms with separate
  fixed supports are treated by the distance cover as in
  Denominator §3.
* An error bounded by $C_\sigma L^{\sigma N-\zeta(N-s)}$,
  $\zeta>0$ fixed and $\sigma>0$ arbitrarily small, still tends
  to zero at fixed levels, with a summable scalar discrepancy
  tending to zero. Indeed choose $\sigma<\zeta$. In (7) the
  additional factor at level $t$ can be written
  $L^{-(\zeta-\sigma)N+\zeta t}$. This works also after multiplying
  by any fixed finite number of factors each bounded by every
  positive power of $L^N$. At fixed volume one can pair the
  terminal arrays by the absolute density bound. With a separated
  spectator, the distance cover in Products (13) pays for the
  factor $L^{\zeta t}$ at a joint step. A singleton scalar in a
  connected expectation cancels.

These estimates concern arrays for an actual bare expression,
including any chosen bare counterterms. There is no need to compare
the infinite-depth products of fitted matrices from different tori.

### Two readings at the reference period

Use the complex invariant scalar subspace $\mathcal S$ of Trace,
Lemma 2. Its two directions are
the clover square and the kinetic bilinear. A single profile has
no lower-dimensional invariant and no allowed first derivative
of a bilinear, by that lemma. Keep the one-site bracket in the
neutral fermion equation of motion $Y(f)=\mathsf Y_N(f)$ of
Trace (7). It has zero expectation against pure gauge spectators.
The exact contraction giving this assertion is recalled in §3.

Use the **B** expansion of a single insertion $G$ with this
symmetry, as in Trace (11)–(12), writing $w(G)\in\mathcal S$
for its terminal vector. Numerical terms in this discussion are
understood separately. For $G=X,Y$ or a unit invariant local
stencil the expansion has

$$
 \begin{gathered}
       G(f)= O_N^B(w(G);f)+R_G(f)+\text{number},\\
 |w(G)|\le C_\sigma L^{\sigma N},\qquad
 |R_{G,s}|\le C_\sigma L^{\sigma N-(N-s)/3},\qquad
 |w(Y)|\ge C_\sigma^{-1}L^{-\sigma N}.
 \tag{8}
 \end{gathered}
$$

Use the same normalization of $O_N$ as Products (3), absorbing
fixed powers of $a_0$ in the reference vectors. The estimate
on the remainder includes its output to the scalar extraction
with the losses of a fixed step. The bound on $Y$ from below
uses the kinetic reading in Trace, Lemma 4. In the case of a unit
stencil already in the bare column the inverse matrix bound of
Step (9)–(12) suffices. Here and below, a bare stencil of size one
refers to the norm at the bare end of Step on its assigned
profiles.

Choose an invariant Hermitian inner product on $\mathcal S$. Write
$$
 w(X)=u+y w(Y),\qquad u\perp w(Y),\qquad
                 R(f)=X(f)-yY(f).
 \tag{9}
$$

We claim, for all sufficiently large depths,
$$
    c\le |u|\le C,\qquad
    c\le\left(\sum_j Q_j^2\right)^{1/2}\le C
 \tag{10}
$$
for a finite list of profile pairs. All constants here are
uniform at the fixed reference side. We justify the required
nondegeneracy, including the variation of $\delta_B$.

### Nonzero separated response on B

Take any sequence of the reference displacements in the stated
compact range and depths tending to infinity. Extract a limit of
the displacements, then limits of the data of Trace §1 at the
fixed side. This includes the unit vectors $\widehat w(Y)$ in
the direction of $w(Y)$, taking further subsequences as necessary.
We detail why the trace coefficient calculation applies with
varying points.

The Taylor stencils and the fixed tests are unchanged. The
unmarked trajectory has the same disks and estimates. By
Denominator, $D_{B,N}$ has a strictly positive lower bound on
the real interval for large $N$, since B is fixed. Cauchy's bound
from Small boxes gives a common complex neighborhood of that
interval on which division by $D_{B,N}$ is bounded. Its width
can depend on $b_B$. Use complex estimates for the unmarked
data, trial step bounds before fitting, and the two-bilinear
probe calculation in Trace. The fitted higher columns in this
paper are only used at real couplings. The one-box field
bounds and all the
vanishing bounds in Trace §1 and §§2–3 therefore have a common
onset along the sequence, with constants for this fixed box.
The local equations and the free limits used in the one-box
algebra pass unchanged, since they are identities at the
current parameters and bounds uniform on their disks. At the
top of the extraction one uses $N\to\infty$ before taking any
large but fixed short-distance level to infinity.

More explicitly, in the derivative calculation of Trace keep
the raw probe of the calculation at the current **real** point
fixed during differentiation. By Trace (18) the derivatives of
the finitely many level couplings converge on a further
subsequence, and the error to the last one above level $q$ is
bounded by $1/(399(1+\log x_q))$. The derivative estimates
(20)–(25) there use the same radii after restarting at a finer
scale. The scalar terms above the chosen scale use the uniform
real comparison with the free values and the absolute complex
bounds on the disks. The coarsest remainder uses the fixed-box
complex lower bound just obtained. No derivative of an
extracted subsequence of observables in a varying space is taken.
The witness in (16) and the dilation equation (26) there concern
the one limiting functional on B and the limiting readings, which
have all the hypotheses of those equations. Thus one can apply
the contradiction (29) and the integrations (32)–(33) of Trace
on this subsequence. In particular, if $\theta_B$ is the chosen
representative of its limiting trace, and
$$
              w(X)=x_N^*\,\theta_B+y_N^*\, w(Y),
$$
then
$$
                        x_N^*\longrightarrow-\pi^2/3 .
 \tag{11}
$$
Here the extra factor $\beta_N'$ of Trace (11) has been divided
out, with its positive lower bound. The basis is valid eventually
since the limit of $\widehat w(Y)$ is null by (8) and the
equation of motion, while the trace is nonnull by Trace, Lemma 2.
Consequently the projected vector $u$ in (9) converges to a
nonzero finite vector on this subsequence. Applying this to any
sequence proves both bounds on $|u|$ in (10).

For fixed smooth disjoint $f,g$, the limiting covariance of
$X(f),X(g)$ on this subsequence is
$$
             \frac{\pi^4}{9}\,
                   \omega_B^{\rm c}(\theta_B(f);\theta_B(g)).
 \tag{12}
$$
To see this for two bare insertions use (8) on both labels.
A separated occurrence of $Y$ gives zero in the limit by Trace,
Lemma 3 and the exponential tail estimate in Current §4, which
pays the subpower coefficients of (8). This also holds for a
second $Y$ at positive distance, by the explicit contraction in
§3 below. A remainder tends to zero by the distance cover even
with the other label present. Thus (11) gives (12).

We need a separated **two-point** test of the trace, which would
not follow just by invoking nonvanishing in an arbitrary space of
fields. The invariant scalar quotient in this box is one
dimensional. The two-dimensional space $\mathcal S$ contains both
the limiting null direction above and the nonnull trace. Consider
in it, at a finer level $q$, the scalar
$\sum_p F_p\cdot F_p$ with the normalization of Short (2)–(5).
It belongs to this reference space by the scalar invariance of
the column maps and Trace, Lemma 2(b). Use real nonnegative
smooth profiles on two small separated balls in the unit chart,
one near zero and the other on the fourth axis. Their Wick
ordered free connected pairing is strictly positive. Indeed it
is twice the sum of squares of the real curvature propagators
over the two plaquette and color indices, smeared by these
profiles. Already the $12,12$ entry for one color on that axis
is
$$
        -(\partial_1^2+\partial_2^2)\frac1{\pi^2|z|^2}
                           =\frac4{\pi^2 |z|^4}.
$$
The free means vanish. By Short, Theorem 1 with Trace §1, after
multiplication by $\widehat S_q^4$ the connected pairing tends
to this nonzero value. One can use a single sufficiently large
$q$ for all B limits. The uniform free error in Short and the
fixed-box error from Trace §1, bounded by a scale polynomial
times $L^{-29q/10}$ with the fixed division constant, tend to
zero also for the one-point estimates with their corresponding
powers. Thus at this fixed $q$ the scalar is a nonzero multiple
of $\theta_B$ modulo the null direction in every such limit.
The two rescaled profiles give a nonzero value in (12). Their
separation is small but fixed once B has been chosen. Taking a
contradicting sequence if necessary proves the remaining bounds
in (10), even with this one pair. We keep the sum notation in
(4) to exhibit the normalization.

### What the choice of B buys on A and P

One now has the following uniform estimates without any lower
bound on $|w(X)|$ in a bare norm.

1. For $R$ of (9), after removing numerical terms its arrays on
   B satisfy $C_\sigma L^{\sigma s}$ for every $\sigma>0$ by
   (8)–(10) and Products (4). Formula (7) gives the same bounds
   on A and P. In particular the **A** expansion of $R$ is a
   field with bounded vector and an error of the second kind
   following (7). Indeed the reading at level zero is bounded
   by the array there, and the expansion of the initial
   one-label residual has the same contraction as in Trace (12).
   This is used only up to a number and allows all one-label
   scalars to be kept separately.
2. Suppose $W_N(f)$ is an invariant scalar bare stencil at one
   site summed with profile $f$, with coefficient bounded by
   $C_\sigma L^{\sigma N}$ for every $\sigma>0$. Solve
   $w(W_N)=\lambda u+\mu w(Y)$ in the B coordinates. By (8) and
   (10) the coefficients have the same subpower property.
   On B we have
   $$
           W_N(f)=\lambda X(f)+\nu Y(f)+\Delta_N(f)
                                  +\text{number},\qquad \nu=\mu-\lambda y.
   \tag{13}
   $$
   The remainder has the second bound of (8) after an arbitrarily
   small increase in $\sigma$. Use the **same** bare expression
   for this difference on A and P. Its one-label scalar mismatch
   per volume tends to zero and its terminal arrays tend to zero
   by (7). It therefore disappears from the difference of means
   per volume on A and P at each fixed $d$. It also disappears
   from a connected expectation with a separated $X$ on B.
   The $Y$ term gives zero in these uses. Thus only the same
   $\lambda$ survives, multiplying the actual finite-cutoff
   quantity. Replacing that quantity by its limit before this
   cancellation could cost an unbounded factor.

## 3. The joint bare contact and its propagation

### A bilinear in place of a product of two equations of motion

It would be incorrect to discard products of two equations of
motion on the ground that each has zero expectation. We compute
their contact in the physical exterior integral. Denote the
centered operator column of Words (1) by $\psi$, reserving $X$
for the negative plaquette price. In this calculation the letters
are the exterior operators of Trace (9). The conversion factor
$\mathrm i$ per letter in Words (3) for a Berezin integral has
not been inserted a second time. The CAR give
$\{\psi_j,\psi_k^\dagger\}=\delta_{jk}$,
$\{\psi_j,\psi_k\}=0$, and
$\langle\Omega_+|\psi_j^\dagger=0$. Indeed $\psi_j\Omega_+=0$ by
the filled plus and empty minus slots in Words (1). This uses
the corrected ket identity in the Bra erratum. On the occupied
ket use
Current (9b)
$$
                  D\psi\,\Psi=(D-1)C^{-1}\psi^\dagger\,\Psi .
$$
Here $C$ is the spin charge matrix. Let $D$ be the original
half-overlap at the given links. Write $f$ also for diagonal
multiplication by its site values. Define the even derivation
$\mathcal D_f$ on the letters, leaving all link functions fixed, by
$$
             \mathcal D_f\psi=(1-D)f\psi .
 \tag{14}
$$
Use the field order of Trace (7)–(9).

For an even neutral word $W$ we may use the full bilinear
$\psi^T fCD\psi$ in the expectation of $Y(f) W$, retaining the
bracket subtraction. Its charge-two terms give zero by the charge
rule. Put the full last row next to the ket and move
$\psi^\dagger$ to the left. The bracket with its own
$\psi^T f C$ is the subtracted $\tau$. A bracket with a letter
of $W$ replaces that letter by
$-(\psi^T f C(D-1)C^{-1})^T=(1-D)f\psi$ using
$C(D-1)C^{-1}=(D-1)^T$. The sign includes moving the remaining
letter to the vacated slot. Thus the result is
$h^{-2}\omega(\mathcal D_f W)$. Link coefficients need not be
moved through a gauge derivative in this calculation. For a pure
gauge spectator $G$ this proves
$$
 \begin{aligned}
   \omega(Y(f)G)&=0,\\
   \omega(Y(f)Y(g)G)&=\omega(K(f,g)G),\\
 K(f,g)&=\frac1{2h^2}
       [\mathcal D_f Y(g)+\mathcal D_g Y(f)]_0 .
 \end{aligned}
 \tag{15}
$$
The scalar part of $Y$ is killed by the derivation. In the last
line project after the replacement and average the two valid
orders. These are identities with the physical ket at each link
configuration, including saturated contributions. No inverse of
$D$ occurs.

The new joint entry $K$ is a bilinear with a fixed number of
kernel factors. It is localized at the two sites of the profiles
with exponentially summable path extensions and is equivariant
under the symmetries of the insertion. For example a term in
$\mathcal D_f(\psi^T g C D\psi)$ differentiates the left or the
right letter by (14). The factors of $D$ then connect the two
marked sites by at most two kernels. A split along the two path
lengths bounds the tail from a separation $r$ by
$C e^{-c r/a_N}$ with the spare exponent of Current §4.
The finite number of derivatives on good charts distributes
over these two kernels by the product rule. A polynomial in the
path lengths is paid by decreasing the exponential rate. On a
failed branch use the bounded extension and assigned flags of
Current §4. The spin projections and the endpoint masks have
bounded norm. Thus $K$ is a joint input of bounded bare size up
to a fixed polynomial in $x_N$. This suffices for every subpower
estimate below. No joint estimate about a massless propagator is
used. Across periods the same lists are used with their own
translated kernel paths as in §2.

By (9) and (15), the physical pair of plaquettes in any pure
gauge expectation is represented by the **singletons** $R(f),R(g)$
with the additional joint entry
$$
                            -y^2 K(f,g).
 \tag{16}
$$
That is, the pair is $R(f)R(g)-y^2 K(f,g)$, with the square of
the coefficient and no complex conjugation. Its one-label means
are unchanged. Formula (16) holds with any pure gauge spectator.
It is not asserted as an identity of field polynomials against
arbitrary fermionic spectators.

### Local field and numerical subtractions for this pair

Form the two-label recursion on A of Products (5)–(11) with
these singletons, starting with the joint input (16).
We write down the estimates to specify precisely which local
operator will occur. At level $N$ split (16) into its projected
reading $\mathcal D_N[w_{\rm init}]$ and a part $Q_N$ with
zero readings. In this paragraph $\mathcal D_s$ with a level
index denotes the column of Step, distinct from (14).
Run the first recursion (5) of Products down for $Q_s,z_s$
starting at this $Q_N$. Run (6) there up from $v_0=0$ and use
$$
                     W_N=\mathcal D_N[v_N-w_{\rm init}]
 \tag{17}
$$
as a bare counterterm in the exponent, summed over roots.
This changes the joint initial entry to
$Q_N+\mathcal D_N[v_N]$, as required by that recursion.
The symbols $v_s$ here denote vectors in the recursion.
The scalar subtractions of Products (9), summed over steps
with the positions of A, are kept separately. In the covariance
of singletons no individual one-label numerical subtraction
affects the answer.

The total two-label input is neutral, invariant under the linear
group $\Gamma$ of Trace §2 and symmetric under interchange.
These statements also hold for complex $y$. This remains
true through the first recursion. Use the placement convention
of Products §1 and the common averages of Trace §2. For
constant data the per-root columns are translates at every
level. The root translations permute the children and preserve
the averaged placements on the common lists. In particular
$z_s$ is the same at each root at level $s$, and so is $v_s$
by the upward recursion. The projections for the joint profile
are those on its diagonal. The only allowed local fields are
the two members of $\mathcal S$. Indeed in dimension three there
is no neutral scalar, and contracting a derivative index with
the neutral bilinear gives a pseudoscalar, excluded by $\varpi$
of Trace (5). This argument applies to a derivative on either
test as well. There is no room for a second derivative in a
field reading. Thus for the profiles $f,g$ the field in (17)
has the single profile $fg$. For a joint test $\Phi(x,z)$ it
has $\Phi(x,x)$. Numerical terms may involve more derivatives
and will be treated with their actual tests. The covariance of
(16) under $\varpi$ follows also directly from (14), since
$D$ transforms with the spin change of coordinates and the
two chiral projections are exchanged.

Here are bounds for the joint operation. Equation (8) and
(9) give $|y|\le C_\sigma L^{\sigma N}$ for arbitrarily small
$\sigma>0$. So $|Q_N|+|w_{\rm init}|$ has the same subpower
property. The two singleton bounds from §2 give a forcing
term of size at most $C_\rho L^{\rho s}$ for each small
$\rho>0$ by Products (2). The factor on the incoming part with
zero readings is $C L^{-2/5}$ after counting the children.
As in Products (7)–(8), first use this contraction, then the
bound on the upward products in Step (12). This gives
$$
 |Q_s|+|z_s|+|v_s|+|G_s|
         \le C_\sigma L^{\sigma s}
 \tag{18}
$$
for every small $\sigma>0$, omitting undefined end terms.
For example the initial contribution before the upward step is
at most $C_\rho L^{\rho N-(N-s)/3}$ with a smaller fixed gain
in place of $1/3$ if necessary. In the term from the singleton
forcing take $\rho<\sigma/3$ and the upward loss less than
$\sigma/3$. The geometric sum or an extra factor $1+s$ then
fits (18). These arguments include a scalar emitted in a step,
prior to subtracting its Taylor polynomial. They show that (17)
is precisely a stencil of the size required in (13).

## 4. A single subtraction in the pressure and two in the reference response

Use a fixed smooth real cutoff $\chi$ on displacement space, one
on a neighborhood of zero and supported in $|z|\le r_0$ for a
small fixed $r_0<1/8$. Use its periodization, which on the
support near zero has a unique lifted value. Here $r_0$ denotes
only a distance. Split the covariance in each term of $V$ by
multiplying the joint test by $\chi(x-z)$ or $1-\chi(x-z)$.
On the lattice the corner averaging of each plaquette is applied
to the **joint** test, once for each input. This definition gives
an exact split by linearity and recovers $X(1)$ in (2).
Denote the resulting difference of near contributions by
$V_{\rm near}$. Write $\lambda_*$ for the coefficient in (13)
of the actual counterterm (17), and put
$$
                         \lambda=-\operatorname{Re}\lambda_* .
$$
All cumulants made from the pure gauge observables in (2)–(4)
are real. We claim
$$
              |V_{\rm near}-\lambda T|\le C,\qquad
       |\partial_\beta Q_j-2\lambda Q_j|\le C .
 \tag{19}
$$

### Bounds for renormalized insertions

We give first the boundedness argument needed to evaluate the
terms that remain after adding the counterterm. For two labels,
renormalized **connected** expectation means their covariance
plus the expectation of the joint entry, including the
counterterms. This follows by taking the coefficient of the
two commuting square-zero variables in the logarithm of the
normalized source integral. Taking a further connected derivative
with a separated ordinary label gives the third cumulant plus
the covariance of the joint entry with that label. In particular
any purely numerical two-label term disappears from this latter
operation.

On A the renormalized two-label expression with (16)–(17)
and scalar subtractions is bounded on fixed compact profiles
in the cutoff limit, uniformly in large $i$. To justify this
at the actual varying parameters, write each $R$ in A as its
bounded dimension-four column plus the remainder in §2, item 1.
Pass to a subsequence at fixed $i$ for the terminal vectors
and the fields. The limiting joint expression equals the one
in Products for these columns. The following details establish
this identification.

* At each fixed level a term having a singleton remainder tends
  to zero in the forcing for the first recursion. The same is
  true after summing down from higher levels by the contraction
  and the arbitrarily small exponential loss in (18).
  The initial $Q_N$ from (16) dies by that contraction too.
  This step concerns the subtracted output. The stencil (17)
  has already taken account of the projected part of (16).
  The second recursion at a fixed level involves only finitely
  many preceding levels. It therefore has the same limits with
  and without these errors.
* The tails in the numerical terms **after** subtraction are
  uniformly summable. For profiles in a fixed ball the bound at
  a step is $C L^{(4-5\cdot9/10+\sigma)s}$ by the proof of
  Products (10). The Taylor error gains five powers of the
  profile scale and the fourth power counts the roots. Choose
  $\sigma<1/10$. The cutoff limits at fixed steps give convergence
  of the scalar differences. Pair the terminal arrays first at
  fixed volume, where the absolute bound suffices. This proves
  the identification in a connected expectation, irrespective
  of the subtracted one-point numbers.
* For the remaining dimension-four columns use Products,
  Theorems 3–5, in particular the filled-cell estimate and
  reflection for the **prescribed** products. They give uniform
  bounds on the local distributions of fixed degree in the
  cutoff limits. Denominator supplies the common $w_*$.
  The estimates apply also at a limiting displacement of a
  sequence of real displacements at this fixed period. Indeed
  at every depth the coefficient bounds are the same, the
  division error in Theorem 5 is controlled by the positive
  terminal lower bound, and the inequalities in the cutoff
  limit hold on every convergent subsequence. One may extract
  also the finitely many reflected and repeated tests for the
  given torus before the chessboard estimate. Thus no positivity
  of the physical finite-cutoff functional has been used.

For a test of the form $\eta(x)\chi(x-z)$ with smooth $\eta$
of fixed compact support the same conclusions hold by the smooth
test extension in Products §5. One can insert smooth cutoffs on a
fixed larger ball and use the Fourier series of the joint test, with
its coefficients summable against the product of the required test
norms. Use a smooth partition of one by translates on the unit grid
in A. Its terms and the pairs of near positions fit at positive
margin into cells of a fixed sufficiently large side after a choice
of offset as in Rate §2. The number of terms is $O(v)$. Equivalently
one may first translate a profile by an integral number of terminal
steps. The placements and scalar subtractions are covariant under
those translations. This gives the desired bound per physical
volume in A.

On P and B the volumes are fixed. Use (18) transferred by (7)
for the **already subtracted** joint input. The same bare stencil
(17) is inserted before the two comparisons. Thus its possibly
large individual coefficient occurs only at birth, where the
lists agree on lifts. An extra tail there is paid by the
exponential at that level. On the following steps apply the
bound to the combined joint array, and to the unchanged product
of the two single bounds. Numerical differences of the lifted
step scalars are summable by (7) with the root count. The
unsubtracted Taylor remainders are bounded with the same
exponent as on A. For short lists the same Taylor operation is
used in corresponding lifted coordinates. For long lists
the entire difference, including any evaluation with a Taylor
jet at a root, is paid by the cover tail. Thus in the small
boxes one can subtract the A numbers locally instead of their
own, at a bounded cost. Absolute pairing at the fixed sides
and the two lower bounds suffice here.

In B these arguments also give uniform bounds with one further
separated spectator $R(g)$. To see this, take the spectator
at positive distance from both supports. A connected coefficient
involving it and one of the other labels has the distance cover
of Products (13). Bound the two-label input already combined by
(18), distinguish the third label in Products (2), and keep the
exponential from the separated cover until the last root sum.
As in Denominator §3 this bounds the mixed coefficient and its
emitted scalars. At birth the joint entry in (16) can reach a
remote support only by the kernel tails just estimated. Ordinary
disconnected products entering the cumulant now use bounded
terminal quantities after the one-label constants are stripped.
One can replace $R(g)$ in this use by $X(g)$. The $yY(g)$
term against the other fields is exponentially small by the
bracket computation in (14)–(15) at positive separation. A
bracket with a remote letter has the factor of $(1-D)$ joining
the separated supports. A remote letter due instead to a long
tail of a kernel of the other mark pays that tail. Use the
separated error bound of Current §4, which permits the fixed
polynomial costs of the bare sums. No estimate on a purely
numerical subtraction times a divergent uncentered expectation
is needed.

### Cancellation

In the near part of (2) the diagonal test of (17) is one.
Numerical counterterms computed on the A grid and repeated
locally in P have the same value per physical volume because
the joint test agrees in every neighborhood of the diagonal
used for its derivatives, and each level has $a_s^{-4}$ roots
per volume. By (15)–(17) and the connected bounds just proved,
$$
 \left|V_{\rm near}
       +v^{-1}\omega_A(W_N(1))-v_b^{-1}\omega_P(W_N(1))\right|
                         \le C .
 \tag{20}
$$
Insert (13) here. The $Y$ term is zero and the difference of
the $\Delta_N$ terms tends to zero. The scalar cancels. Taking
real parts proves the first assertion in (19).

In B fix one of the separated pairs $f,g$ of (10). Split the
integrated insertion in (3) with $1=h_f+h_g+h_0$. Use smooth
cutoffs $h_f,h_g$ with disjoint supports equal to one near their
respective tests. Then $h_0$ is separated from both. For the
part with $h_f$, take the two-label insertion at $(f,h_f)$
against $X(g)$. The connected formula and the preceding bounds
give
$$
 \left|\omega_B(X(h_f);X(f);X(g))
                +\omega_B(W_N(f);X(g))\right|\le C,
 \tag{21}
$$
since $f h_f=f$. Apply (13) in the second term. The $Y$ term
is zero against a pure gauge spectator and the error tends to
zero by separation. The result is $\lambda_* Q_j$ up to that
error. The same reasoning for $h_g$ gives the same coefficient.
The $h_0$ part is bounded by separation. In detail, replace its
three $X$ labels by $R$ in turn. A $Y$ contribution with a
pure gauge spectator is zero. With earlier $R$ labels every
nonzero bracket joins separated supports and hence is
exponentially small, with at most fixed polynomial costs.
Separated $R$ labels have the bounds following (7). This proves
the second assertion of (19) after taking real parts.

All uses of bounds established through cutoff limits in this
section give eventual finite-cutoff bounds with fixed slack at
each fixed period. If one failed at arbitrarily large depths for
that period, choose a sequence of violating displacements in
$J_1$, then a convergent subsequence of them and of all the data
and tests used at that period. The limiting estimate just proved
contradicts the violation. In particular the estimates concern
the combinations in (20)–(21) and (19), with the finite-cutoff
coefficient inside the combination.

## 5. A lower bound on the contribution of separated positions

The P part of the far covariance is bounded absolutely at the
fixed side by (7), (9), the separated cover and (15). The
singles are uniform after numerical subtraction and every
mixed scalar at high levels pays the distance factor. For A
we need a lower bound substantially better than the absolute
bound times the physical volume. We give the argument since
reflection positivity in one direction alone would leave the
part of a large slab with small separation along that axis.

### The limiting kernel

First hold $d$ fixed and go to a cutoff limit, also allowing
a convergent sequence of the displacements in $J_1$. At this
period use the same one-box compactness argument as for (11).
For a test supported away from coincidence the limiting
connected covariance of $X$ is the periodic distribution
$$
      G(x-z)=\left(\frac{\pi^2}{3}\right)^2
                \omega_A^{\rm c}(\theta_A(x);\theta_A(z)).
 \tag{22}
$$

The proof of (12) applies at this fixed volume. In particular
the two remainders can be discarded against smooth joint tests
at a positive separation. To pass from two profiles to a joint
test, partition into rectangles at positive separation. The
bounds on the $R$ labels and mixed arrays give uniform seminorm
bounds at this fixed period. Terms involving $Y$ at the separated
sites have exponential decay including polynomial stencil costs
by (15). Use the Fourier extension of Products §5. Translation
invariance also follows by the lattice translations of the
original connected **plaquette** test, of spacing $a_N\to0$.
The constant ambiguity of an individual field drops out.

For each fixed $r>0$,
$$
             |G(z)|\le C_r\quad
                (\operatorname{dist}(z,d\mathbb Z^4)\ge r)
 \tag{23}
$$
uniformly as $d$ grows, with smoothness locally on this set.
Here is one verification which avoids differentiating a
plaquette at the bare mesh. In the connected expectation apply
Algebra (17) to its two current fluxes of opposite types, add
them and take the trace after inverting the spin matrices.
The $\mathcal C^1$ terms cancel and $\mathcal C^3$ is
antisymmetric. Thus the centered trace can be represented by
fixed linear combinations of centered two-current products,
each a flux with a gradient supported in a small annulus
around the label. The factor $1/a$ is bounded by Rate (3).
This use is an equality against *any* separated spectators
of the one-box algebra. When replacing both fields use the
first pair as spectators for the second, centering each pair.
Choose both annuli inside disjoint neighborhoods of fixed
radius depending only on $r$. For currents in these two regions
the finite-period proof of Rate (5) applies also to four
currents at a fixed margin. In detail, mollify all four
locations, and in a difference at one label insert the nested
surfaces inside its own margin. In Rate (8) replace $7$ by
$14$ and the exponent $6/5+2\rho$ by $12/5+4\rho$. Take the
fixed order larger than this exponent plus the desired number
of derivatives. The proof uses only (6) and (7) of Rate, which
allow arbitrary fixed finite lists. This proves (23) and
justifies the use of sharp locations, including configurations
across a seam after lifting. All these estimates precede the gap.

For every coordinate axis and fixed difference $0<t<d$ on
that axis, the kernel $G(t,y-y')$ is positive semidefinite
on the transverse three-torus. We detail why the observable
can be chosen reflection even here. Take the **A** readings
in (8)–(11) for this fixed period only. Give $\mathcal S$ a
Hermitian metric also invariant under the antilinear coordinate
reflections, by averaging the real part and using the complex
structure. The finite readings of $X$ and the **line** of the
reading of $Y$ are invariant under these reflections.

Indeed $X$ has real scalar coefficients, including the corner
average. For $Y$ use the decomposition of the reflection on even
arrays in Trace §2 into the linear parity $\varpi$ and the real
structure of Scalar §1. The former preserves the bilinear with
its reflected test by Trace (5), covariance of $D$ and exchange
of the chiralities. For the latter set $J_0=J_{\rm spin}$ in
Words §1. In the paired basis $J_0$ is real,
$J_0^T\bar C J_0=C$ and $\bar D J_0=J_0D$ since the projections
commute with the antiunitary. These identities give invariance
of the ordered pair under conjugation with the two slot matrices
$J_0$. The neutral projection is preserved, and the bracket
transforms by contraction with the same slot metric. A numerical
term does not affect the reading. The signs from the two
imaginary factors in the reflection on a kinetic entry are
already in Products (17). The averaged steps and all their
readings intertwine these actions by Products §6 and Trace §2.
Proper signed permutations give the other axes.

Consequently the projected vector $u_A$ of (9) is fixed.
Its limit is $-\pi^2/3$ times the trace modulo a null direction
by (11), applied at this period. Use the limit of these vectors
in the separated covariance (22). Use Products, Theorem 5 on
a slice at $t/2$ from a permitted link plane, with smooth
approximations to that slice. The centering follows by including
the empty test in the reflected matrix. The reflection of an
even local observable introduces no spin seam sign. Translation
invariance of (22) removes the offset of the plane, and (23)
gives the slice limit. This proves the claimed positivity in
each of the four directions.

### An integrable cost for the omitted strips

Use coordinates $|z_j|\le d/2$ and write
$$
       p_j(z)=\frac{d^2}{\pi^2}\sin^2\!\frac{\pi z_j}{d},\qquad
       S(z)=\sum_{j=1}^4 p_j(z).
$$
Then $4|z|^2/\pi^2\le S(z)\le |z|^2$. For each $u\ge0$,
$e^{-u p_j(z)}$ on the circle has nonnegative Fourier
coefficients. Indeed it is a positive constant times the
exponential of a nonnegative multiple of $\cos(2\pi z_j/d)$.
Expand the two exponentials of the two opposite characters
in absolutely convergent power series. For $0<r<r_0/4$ chosen
inside the region where $\chi=1$, positivity in direction $j$
therefore gives

$$
       \int_{|z_j|\ge r} p_j(z) e^{-u S(z)}G(z)\,dz\ge0 .
$$

For a fixed allowed $z_j$, this follows by testing the transverse
kernel against the corresponding Fourier characters and summing
with the nonnegative coefficients. Integrate over $u\in[0,\infty)$.
Absolute integration is allowed for the fixed torus by (23) and
$p_j/S\le1$ on the strip complement. Hence
$$
 \int W(z)G(z)\,dz\ge0,\qquad
 W(z)=\sum_{j=1}^4 {\bf1}_{|z_j|\ge r}\frac{p_j(z)}{S(z)}.
 \tag{24}
$$
Set $W(0)=0$. The use of all four axes avoids assuming positivity
after cutting out a ball in the transverse variables.

The difference $1-\chi-W$ vanishes near zero and is bounded on
a fixed ball. Outside the support of $\chi$ the omitted portion
is the sum over $|z_j|<r$ of $p_j/S$. Outside a slightly larger
fixed ball each such term is bounded by
$C_r(1+|z_{\perp j}|^2)^{-1}$ on a strip of thickness $2r$.
Since $\int_0^{C d} t^2/(1+t^2)\,dt\le C d$, (23) gives

$$
      \int (1-\chi(z))G(z)\,dz\ge -C(1+d).
 \tag{25}
$$

This is exactly the desired lower bound on the limiting far
contribution in A **per physical volume**, by translation
invariance. The bound uses no decay at large separations.
Taking subsequences as in §4 gives the same eventual
finite-cutoff inequality with a fixed slack. Combining with
(19) proves the middle line of (4). The bound on $T$ follows
from (3), Denominator (4), (9), the common deficit bound and
convergence of the pressure derivatives for every convergent
subsequence of the compensated functions. This completes
(4), and the argument in §1 proves (1).

## 6. Quantifiers and use in the infinite-volume argument

In particular, choose any sequence of real displacements in
$J$, one per period. For each period take any one-box cutoff
limit with the data used here. Its energy tends to zero as the
period tends to infinity. Indeed the one-box limit at **that**
period and point can be refined to a common extraction for
Vacuum and Rate, adjoining the countable shifted data,
holomorphic pressures and local tests used there. The refinement
preserves the specified readings. The extraction for the next
period may be different. The bound (1) is independent of all
these choices. The assertion uses the cutoff limit first and
does not prescribe a joint rate of growth of $N$ and $i$.

Thus at a fixed displacement in this interior the choice for
Application §1 no longer needs a restriction arising from the
possible concentration of the **energy**. Keep the other
requirements, including those on the Ward data in Common §1.
If the data for the infinite-volume limit there are selected
and the charge normalization stays nonzero as in Rate (3),
the limiting density is zero. No bound on a nonvacuum spectral
threshold, no claim of purity and no nonvanishing of a chiral
matrix element has entered the argument. This establishes one
vacuum estimate subject to the construction inputs. Discharging
all those inputs and exhibiting the gap for the complete
physical sector are separate requirements.

## Input revisions

All blobs are at the input commit. Each result is used with its
stated hypotheses.

| Source | Use | Blob |
|---|---|---|
| [Denominator](gap_physical_denominator_dec28.md) | (1)–(14) | d5aeeebabf793fadaf2c328a70f33c931391fe7c |
| [Rate](gap_energy_rate_dec28.md) | (1), (3)–(8) | 7ed3130f15e45e01cc9e7a3d6e0d39f6b8871b06 |
| [Vacuum](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md) | §§1, 4, 5 | d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a |
| [Trajectory](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md) | (4)–(6) | 861e6c03a5bd8857304e336f339076d1115f7b58 |
| [Fixed comparison](../overlap_adjoint_20261205/overlap_order_common_dec26.md) | §2 (2)–(4) | c52916b3d8e57018f014a0f874db2deba93bd059 |
| [Trace](../overlap_adjoint_20261205/overlap_trace_action_dec26.md) | §§1–6 | 284a9a4bed0cebab61dec2d7a4937ac08386d964 |
| [Step](../overlap_adjoint_20261205/overlap_composite_step_dec25.md) | §§1–2, 4–6, (7)–(12) | 00e1f47fca40616f1b903db9a731aa1e24dd7e00 |
| [Connected](../overlap_adjoint_20261205/overlap_division_connected_dec24.md) | (2)–(3) | 410a60374454c009fc491f795d845805283f7f17 |
| [Scalar](../overlap_adjoint_20261205/overlap_charged_scalar_dec25.md) | §1 | 3c4ac85e8fb875b02a9c89d58229b48954abe62f |
| [Bra erratum](../overlap_adjoint_20261205/overlap_axial_profile_cross_family_review_dec27.md) | item 4, the bra | 1fac40281a2ecf5e27164adfd5e7118ae140741c |
| [Products](../overlap_adjoint_20261205/overlap_composite_products_dec25.md) | §§1–6 | cbd49ed9fdf7295ae6f73b539d1163f0c75be4c6 |
| [Words](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md) | §1 | 72170af7001bbbb355ebe1409d7f09eb4df5b1f1 |
| [Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md) | Lemma 1, Theorems 2–4, (17) | 5d6e73239bb2937d3225e85794f27910c7446791 |
| [Current](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md) | §4, (9b) | c7243f773b7215c5e43a3654569860108ad099b8 |
| [Short](../overlap_adjoint_20261205/overlap_short_distance_dec25.md) | §1, Theorems 1–2 | d15ad761d9ce7ffdf0b246d21c0c47e56441c27b |
| [Small boxes](../overlap_adjoint_20261205/overlap_division_small_dec24.md) | (1) | f96d956f87a57a263ab083e8f49b8460e0f8896c |
| [Witness](../overlap_adjoint_20261205/overlap_running_witness_dec25.md) | Theorem 2 | fc25eb5e0e1942bc56f8295f3e91f6762e24fed1 |
| [Common](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md) | §1 | 7b906167516995dad0b39bbe0d74309ae5ea4eb4 |
| [Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md) | §1 | 73c0755ff6ccb44c5aed0196ce2dcff814558b8f |

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
