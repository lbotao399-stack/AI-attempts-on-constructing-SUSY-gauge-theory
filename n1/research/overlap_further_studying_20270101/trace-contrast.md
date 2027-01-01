# Fixing the Wilson coefficient by two adjacent integrals

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We give a version of the trace
calibration using a linear functional annihilating the
entire scalar contact ambiguity **at cutoff**. In particular
one does not need to bound a contact coefficient to pass
to this measurement. We separate its microscopic evaluation
from its use on a normalized translation current.

## 1. The measurement

Use A of [Magnetic denominators](magnetic-denominators.md)
at fixed period and $\delta=\delta^0$ where $D^A_i>0$ on
the selected limit. Use the fixed history, the parity-even
mass field $M=M_++M_-$ of
[Witness (1)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md)
in reference units, and fixed smooth nonnegative nonzero
$f,g$ supported a positive distance apart inside the
unit ball. Put $f_r(y)=f(y/r)$ and likewise for $g$,
$r=e^{-t}$, using $t$ now for log inverse distance.
For sufficiently large $t$ set
\[
 G_N(t)=\omega_{A,N}(M(f_r) M(g_r)),\qquad
 B_N(Z,t)=\frac{\omega_{A,N}^{\rm c}(Z\,;\,M(f_r)M(g_r))}{G_N(t)} .
\]
The semicolon separates the insertion from the whole
pair. Use ordinary microscopic products for this definition.
The mass representatives at each $N$ are fixed at $\delta^0$,
including their coefficients. Define
\[
 I_T h=\int_T^{2T}h(t)\,dt-\int_{2T}^{3T}h(t)\,dt,\qquad
             \mathcal B_{T,N}(Z)= I_T B_N(Z,\cdot).
\]
Take $N$ large at each fixed $T$. Constants added to $Z$
and additions of $c_N G_N(t)$ to the connected numerator
drop out exactly, without any estimate on $c_N$.
For $P_N$ the actual bare sum in Magnetic denominators (8),
\[
 \lim_{T\to\infty}\limsup_{N\to\infty}
 \left|\mathcal B_{T,N}(P_N)-\frac{2\pi^2}{3}\log(4/3)\right|=0 .
                                                                         \tag{1}
\]
This limit uses no stress tensor, equation-of-motion
basis, trace anomaly matching or infrared Ward identity.

## 2. The microscopic derivative

Let $a_{q+1}<r\le a_q$ in the fixed history.
Use primes for $\partial_\delta$ at $\delta^0$.
By differentiation of the bare weight
\[
          B_N(P_N,t)=-(\beta_N')^{-1}\partial_\delta\log G_N(t).
                                                                         \tag{2}
\]
The two collar and fitted constant derivatives cancel in
the normalized expectation. A derivative of a running
representative would add the derivative of a different
observable.

For completeness we verify the actual complex interval
inputs of [Trace §4](../overlap_adjoint_20261205/overlap_trace_action_dec26.md).
At each level $s$ restart the fit of
[Same vacuum §1](same-vacuum.md) on the suffix with
$\eta=\beta_s-c_s$ in $|\eta|\le r_s^{\rm fit}/2$,
$r_s^{\rm fit}=x_s/(1+\log x_s)^{30}$.
Holding the constants and hard tests fixed, the contraction
proof there applies verbatim with the sum starting at $s$.
The restarted and original fits agree on the original suffix
by uniqueness. The original center displacement there is
at most $r_s^{\rm fit}/4$. For later levels the increment
bound $4d_j\le r_{j+1}^{\rm fit}-r_j^{\rm fit}$ carries
the entire real restart interval into each subsequent real
restart interval. Also
\[
  \frac{398}{399}\le\beta_s'\le\frac{400}{399},\qquad
  |\beta_N'-\beta_s'|
      \le C\sum_{j\ge s}d_j/r_{j+1}^{\rm fit}=o(1).                  \tag{3}
\]
The tail estimate uses the finite-interval sum of absolute
line derivatives, with the actual later increments, before
solving the contraction.

Write $L^{-3}\lambda_j$ for the scalar response on the
mass sum. Reflection of one axis with the linear spin lift
$\mathrm i\gamma_5\gamma_4$ exchanges the two mass
directions. It preserves the centered bilinear and the
action, and proper signed permutations act trivially on
the scalars. On the original step the coordinate order
of a gauge tree is transported and a spin forest maps by
carrying each parent direction and its unchanged height.
The parent remains inside the block with strictly smaller
height, and the same map with the inverse signed permutation
is inverse. Thus the uniform laws, signed bond inversions
and averaged placements intertwine these operations as in
[Fixed vacuum §3](../overlap_adjoint_20261205/overlap_order_vacuum_dec26.md).
The full corrected comparison uses both endpoint frames
on the same transported choices. Charge separates out
the neutral vector. This justifies a single mass-sum
eigenvalue even when there is off-diagonal mixing between
the two chiralities. On the complex disks it is within
$1/4$ of one by the lowest-column estimate.

On **every real restart interval**, the tangent calculation
of Same vacuum §3 gives
\[
  E_{s,N}=\sum_{s\le j<N}
      \left(\log\lambda_j-\log(\beta_{j+1}/\beta_j)\right),
  \qquad |E_{s,N}|\le \epsilon_s=C(1+\log x_s)^2/S_s                \tag{4}
\]
for sufficiently large $s$. The $1/n_s$ comparison there
is absorbed since $n_s=n_0 d L^s$ here. More explicitly
the two-slot tangent at flat links is read on the same
opposite diagonal waves before the branch comparison.
The charged one-step remainders $O(x_j^{-5/4})$ sum to
$O(x_s^{-1/4})$. The difference between the weighted
center increments and the telescoped stationary terms
costs at most $C/x_s+C\sum_{j\ge s}(x_j S_j)^{-1}$ by
summation by parts as in Witness §3, with the constant
depending on the original $L$. The real argument uses
only the later disks and the common stationary data.
The two-point comparison on a restarted interval does
not use a vacuum bound there.
Here is a direct differentiation bound useful with the
larger polynomial in (4). On a complex disk of radius
$R$ about a real point, suppose $|F|\le M$ and
$|F|\le e$ on the central real half-diameter,
$0<e\le M$. Truncate its Taylor series at degree
$n=\lceil2+\log_2(M/e)\rceil$. On the real segment of
radius $R/2$ the remainder is at most $M2^{-n}$, and
the derivative at the center is unchanged. Expand that
polynomial in $T_k(2x/R)$ where $T_k(\cos u)=\cos ku$
and $x$ is displacement. Cosine orthogonality bounds each
coefficient in modulus by $4e$, while $|T'_k(0)|\le k$.
Hence
\[
             |F'(0)|\le C e(1+\log(M/e))^2/R .                      \tag{5}
\]
A positive envelope suffices even when the real error
vanishes. We never estimate the complex derivative just
by the maximum observed at one real point.

Split the sum in (4) at $s=2^k q$ and truncate at $N$.
On the restart disk of radius $r_s^{\rm fit}/4$ around
the actual displacement the block is bounded by $C x_s$
using the number of its summands. On its central segment
it is bounded by $2\epsilon_s$ by subtracting two tails of
the **same** trajectory. Equation (5) and (3) therefore
give
\[
  |\partial_\delta E_{q,N}|\le
       C\sum_{s=2^k q<N}\epsilon_s(1+\log x_s)^{32}/x_s
       \le C\epsilon_q(1+\log x_q)^{32}/x_q .
\]
Here $q$ is large with fixed initial $x$, so $x_{2^k q}$
is comparable to $2^k x_q$ uniformly in $k$. The bound
tends to zero faster than $x_q^{-1}$ times any fixed
inverse power of $\log x_q$.

Write $\rho=r/a_q\in(1/L,1]$. For the two unit-reading
fields at level $q$ let $H_{q,N}(\rho)$ be their pair
expectation at this scaled separation. By the ordered
inverse formula of [Fixed period §4](fixed-period.md)
each fixed bare mass factor at the varied coupling is
the corresponding unit-reading factor times a constant
independent of the variation times $\prod_{q\le j<N}\lambda_j$.
Indeed the inverse on each constant-profile step is
$L^{-1}/\lambda_j$. The $L$ powers and the bare coefficient
at $\delta^0$ stay fixed. Consequently
\[
     \partial_\delta\log G_N
         =2\partial_\delta\log(\beta_N/\beta_q)
            +2\partial_\delta E_{q,N}
            +\partial_\delta\log H_{q,N}.                           \tag{6}
\]

Let $K=\lceil\sqrt{\log x_q}\rceil$ and $N>q+2K$.
For the scalar sum of $H_{q,N}$ from $q-K$ through
$N-1$ use the restart there. On the complex disk the
endpoint norm and the $M_{q,l}^{-7}$ joint bounds of
Fixed period §4 give $p_q=\exp(C(1+\log\log x_q)^3)$
after summing roots. They apply to this scalar without
division since each step uses its own fixed-coupling
Gaussian integral of total mass one. On its real segment
the difference from the flat value is bounded by
$C e^{-c\sqrt{\log x_q}}$. In fact the change to the
retained start, the early omission and the mesh error
are bounded by $p_q(L^{-K/20}+L^{-29K/10}+L^{-2K})$,
and the finite-window replacement by $p_q^{C K}x_q^{-1/2}$.
These are the estimates of Fixed period (4) without
its terminal term. All comparisons use the actual
couplings of the restart and hold uniformly for the
compact family of profiles parametrized by $\rho$.
The flat value is a positive constant times $\rho^2$,
by the separated mass kernel in
[Witness §6](../overlap_adjoint_20261205/overlap_running_witness_dec25.md).
Using (5) on the difference costs at most
$C e^{-c'\sqrt{\log x_q}}/r_q^{\rm fit}$ in the derivative.

Each earlier scalar at $s<q-K$ is bounded by
$p_q L^{-29(q-s)/10}$ on its own restart disk. Cauchy
there costs $C/r_s^{\rm fit}$. For $s\ge q/2$ use
$r_s^{\rm fit}\ge c r_q^{\rm fit}$ and sum the geometric
series. For $s<q/2$ use $r_0^{\rm fit}$ with the
exponential tail. Finally the terminal numerator in
the A compensation is bounded on the original disk
by $C_d p_q L^{-29q/10}$ by taking absolute values
before division as in Fixed period (3). Its denominator
converges locally and is nonzero at the chosen point,
so the terminal derivative costs $C_{d,\delta^0}p_q
L^{-29q/10}$. This proves both a positive lower bound
on $H_{q,N}$ for real parameters at the point and
$\partial_\delta\log H_{q,N}=o(1/q)$ there. No lower
bound on the magnetic measure has been used.

By Same vacuum §1 and (3), uniformly after the cutoff
limit on a fixed $[T,3T]$ at large $T$,
\[
  B_N(P_N,t)=\frac{2\beta'_q}{\beta'_N\beta_q}
                     -\frac{2}{\beta_N}+o(1/q),\qquad
       \beta_q=(3/\pi^2)t+o(t) .
\]
The $-2/\beta_N$ term drops out of $I_T$ exactly.
Since $\beta_q'/\beta_N'=1+o(1)$ uniformly in later
depths, integrating gives (1). In particular the
$1/t$ coefficient here has a positive sign. For later
use, if $G=\lim_N G_N$, then
\[
             e^{2t}G(t)=b\,t^{-2}(1+o(1)),\qquad b>0 .              \tag{7}
\]
Indeed the reference conversion at $\delta^0$ is
$a_0^4 L^{-q}/\prod_{j<q}\lambda_j$ per field.
By (4) the ratio of the latter product to $\beta_q$
has a finite positive limit, first selecting all
finite levels and then sending $q$ to infinity.
The flat value proportional to $\rho^2$ cancels the
$\rho^{-2}$ in $e^{2t}$. This also proves the lower
bound needed for the measurement on every fixed
sufficiently late interval.

## 3. A bounded row on the two neutral directions

Use the original low-weight columns with profile width
proportional to $a_s^{9/10}$ as in
[Step, Theorems 1–2](../overlap_adjoint_20261205/overlap_composite_step_dec25.md).
Let $\mathcal S$ be the neutral parity-even scalar space
through dimension four, with constants already removed.
There are two directions, represented by $\sum F_p^2$
and $\sum X^T C\gamma_\mu\nabla_\mu X$. Indeed the axial
vector has no invariant component and its divergence
changes sign under the reflection in §2. Pair flips
force a contraction of the two curvature planes or
the complementary-plane contraction. The latter is odd.
The vector and pseudovector are the only spin matrices
carrying the differential index, and again only the
vector contraction is even. The scalar mass pair is
charged. This is the calculation of
[Trace, Lemma 2](../overlap_adjoint_20261205/overlap_trace_action_dec26.md)
on the actual symmetry group. For a coefficient vector
$v$ let $O_N(v;1)$ be the corresponding reference field
summed with profile one.

At fixed $T$ define the linear row
$R_{T,N}v=\mathcal B_{T,N}(O_N(v;1))$. We need two
properties of this row.

* It is bounded uniformly in $N$ for all sufficiently
  large $N$ depending on $T$.
* Suppose the one-label arrays of a neutral even scalar
  $Q_N$ after its numerical extraction are bounded by
  $C_\epsilon L^{\epsilon N-(N-s)/3}$ at level $s$,
  for every small $\epsilon>0$. Then
  $\mathcal B_{T,N}(Q_N)=O_T(L^{-N/4})$.

Here and below the scalar label is assigned to the
invariant profile one after polarizing. We justify the
inputs of the two statements in some detail.

The original even columns use the reading at zero,
the first two-spinor differences and the curl Hessian.
Physical step §6 with two moments and the fixed four
spin averages gives the zero-reading contraction for
a fixed child: with two ends, two further differences
cost $C L^{-5}$, for a scalar use
[Root gauge §§1–5](root-gauge.md), and with four open
ends the cost is $C L^{-6}$. The short projections are
split by the original compact stencils. For a joint
profile Taylor-expand at the central child in units
$\rho_s$ of this width. The zeroth and first profile
readings are subtracted on bilinears. A second-order
remainder has coefficient $L^{-18/10}$ multiplying
$L^{-3}$ before the child sum. The cover and b-dependent
width factors stay bounded after the fixed choices in
Step §§2–3. These are the inputs for the complement
cost $C L^{-2/5}$ after the child sum there. In the
leading two-slot part retain only the canonical
transport of the value at identity. The difference
has zero readings. Its size in the propagated column
obeys the recursion at Step (8)–(9), with multiplier
$4C_A/L<1$ and an error tending to zero. In fact on
a leading transported value the extra regular
derivatives cost $C_{L,h}(1+b)^C t_s$, the fluctuation
and changed test corrections tend to zero by Physical
step §4, and the projected contraction on the regular
chart has vanishing normalized second derivative in
the limit. Apply this statement only to the leading
part. It need not hold for a general mixed tensor.
On a leading scalar the regular curl response is
$L^{-2}t_s/t_{s+1}$ at each end up to an error tending
to zero. The spin moments on the transported part
are the principal alias moments of Step, Lemma 2.
Consequently $L^4 M_s^{(4)}$ tends to identity
uniformly as $s$ increases with $N>s$. Both products
on $\mathcal S$, forwards and backwards on a segment
of length $b$, cost at most $C_\epsilon L^{\epsilon b}$
by treating the finitely many early factors separately.

Apply the minimal product recursion of
[Contacts, Lemma 1](../overlap_adjoint_20261205/overlap_coinciding_ward_dec25.md)
for one scalar and one mass. The only counterterm at
their intersection is a dimension-three charged
bilinear. A scalar number is forbidden by charge
and a derivative would exceed the dimension.
The reflection in §2 makes this bilinear proportional
to the mass sum when the scalar profile is one.
The coefficient is common to every bare site because
the child update is the average over a full block and
the lifted stencil coefficient is independent of the
child. The two mass profiles have disjoint supports
throughout the interval of integration, so no term
can meet both. The subtraction of the singleton
expectation disappears in the connected numerator.
After division by $G_N$ the two local changes are one
constant in $t$, removed exactly by $I_T$. This is the
step at which the integrated test avoids estimating
the contact coefficient.

For the subtracted terms the source with bounded
reference vector costs $C_\epsilon L^{\epsilon s}$
on the scalar leg and the mass costs
$C_\epsilon L^{-(1-\epsilon)s}$.
Physical step (2) bounds the joint forcing by
$C_\epsilon L^{-(1-3\epsilon)s}$.
For $Q_N$ the forcing is bounded instead by
\[
    C_\epsilon L^{-(1/3-\epsilon)N-(2/3-2\epsilon)s} ,
\]
on taking the constituent losses sufficiently small.
The downward complement costs $C L^{-2/5}$.
Solve the unsubtracted weight-four coordinates
backward with factors at most
$C_\epsilon L^{(1/10+\epsilon)(l-s)}$ from $l\ge s$,
and the weight-three coordinate forward at cost
$C_\epsilon L^{-(1-\epsilon)(s-l)}$ from $l<s$.
The $1/10$ covers the derivative width. Both sums are
geometric, preserving the small factor in $N$ for
$Q_N$. A set touching the other mass support has a
spare exponential in $a_s^{-1}/b_s$ by its fixed
separation for this $T$. This pays every power of
$L^s$, including the scalar root count. At zero use
the absolute exponential with the one A division of
Same vacuum §2. In the connected difference the
standalone scalar of $Q_N$ cancels. This gives the
two claims, with $\epsilon$ small, by the positive
lower bound for $G_N$ on the fixed interval. All
bounds are uniform on its compact family of profiles.

## 4. The equation direction and the same bare insertion in P

For either $Z=P_N$ or the neutral equation
\[
 Y_N=h^{-2}\sum_o [X^TC(o)(DX)(o)-\tau_o]_0
\]
of Trace (7), write its reference extraction as
\[
                   Z=O_N(v_Z;1)+Q_Z+\text{number}.                 \tag{8}
\]
Here $\tau_o$ is the onsite bracket, including its gauge
dependence, and the subscript zero selects charge modulo
four. The bare plaquette is distributed equally among
its corners. Its identity value and linear variation
vanish. Its small-field derivatives through six cost
$C(1+b_N)^C t_N^2$ and its flagged value is bounded by
two per plaquette. For $Y_N$ use the centered half-overlap
relation in [Algebra (10)](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md)
in both chiralities. The path sums for $D$ and its
derivatives use [Bare rows §§1–3](bare-rows.md).
The bracket at identity is a number and its curvature
reading costs $O(h^{-2}t_N^2)$. The free operator has
$D(p)=\mathrm i\gamma_\mu p_\mu/2+O(|p|^2)$, so the
first spin reading of the neutral equation is bounded
away from zero in slot units. These facts bound both
bare array norms independently of $N$ after removing
the numbers.

Split off the readings at $N$ and propagate the
complement by the contraction of §3. The new projection
coefficients $z_s$ and complements have modulus at most
$C(C' L^{-2/5})^{N-s}$ for $s<N$. At $s$ the difference
from the column returned from zero is the complement minus
the lift of the earlier projections
$\mathcal D_s\sum_{l<s}\mathcal L_{s,l}z_l$.
The segment estimate of §3 gives the bound there for
$Q_Z$ (in fact without $L^{\epsilon N}$). In particular
\[
  |v_P|+|v_Y|\le C_\epsilon L^{\epsilon N},\qquad
  |v_Y|\ge c_\epsilon L^{-\epsilon N}.                              \tag{9}
\]
For the lower bound first compare the returned reading
at $N$ to the initial reading. The sum of the missing
terms is $O(L^{-2/5+\epsilon})$ using the stepwise
bound two before passing to the subpower estimate.
Choose $L$ large. Transport this lower bound back by
the inverse segment estimate. There is no cancellation
assumed between independent large raw stencils.

At constant profile, moving the removal operator of
$DX\Psi=(D-1)C^{-1}X^\dagger\Psi$ through its adjacent
letter cancels $\tau_o$ in the mean. This is an ordered
operator identity valid in every paired rank. Projection
to charge zero leaves the expectation unchanged in
both seam laws by [Magnetic denominators §2](magnetic-denominators.md).
With two separated mass labels, each of their four letters
is replaced by $X-DX$ since $CD$ is antisymmetric.
In a second application the onsite bracket at a mass
would leave a single charged mass against a gauge factor
and vanishes. A bracket between the two supports pays
$C_T e^{-c_T/a_N}$ by the kernel tail after summing
positions and fixed powers. This gives the constant
$4/h^2$ in $B_N(Y_N,t)$ up to that tail, as in
Trace (8). Thus by (8)–(9)
\[
 R_{T,N}\frac{v_Y}{|v_Y|}\longrightarrow0,\qquad
 \mathcal B_{T,N}(P_N)-R_{T,N}v_P\longrightarrow0 .                 \tag{10}
\]
Both errors here vanish at fixed $T$.

There is a second functional that annihilates the equation.
With $r_N=\mathcal Z_P/\mathcal Z_A$ at this box define
\[
    \mathfrak D_N(Z)=
       \mathcal Z_A^{-1}\int_P Z-r_N\,\omega_{A,N}(Z)
\]
where the first integral includes the full P action and
source prescription. It annihilates every common number
and $Y_N$. For the residual in (8) we need to control
the **difference** of the emitted numbers. If the
prepared one-mark arrays and the scalar emitted per
root in A have bound $k_s$, the difference of total
extractions plus the terminal array difference is at
most
\[
         C\sum_{s=0}^N V_s (x_s L^s)^C e^{-c T_s} k_s,
        \qquad T_s=(n_s/b_s)^{3/4}.                                \tag{11}
\]
Here a bare winding tail is included in its own
exponentially small bound if present. To verify (11)
restrict each already summed entry to common short
records by $\Pi_s$ as in
[the canceled-source calculation §2](../actual_corrected_common_gap_original_antecedents_20261231/whole-canceled-AP-high-marked-source.md).
Write $X_s^B$ for that step's prepared arrays. In the
one-label map $F^B_s$ distinguish
\[
 F^P_s(X^P_{s+1}-\Pi_{s+1}X^A_{s+1})+
 (F^P_s\Pi_{s+1}-\Pi_s F^A_s)X^A_{s+1}.
\]
The second term uses the common-lift estimate (3) of
Magnetic denominators on the background and the
spare cover on the marked complete read. It costs
$C x_s^C e^{-2c T_s} k_{s+1}$ with a smaller rate.
The first term has linear cost at most $CL^4$ by
Physical step §6 without reading zeros. The same
argument applies to emission before dropping the root.
Iterate with $V_s$ roots and change summation order.
The powers from earlier steps are bounded by $(x_sL^s)^C$
at the changed level, giving (11). Apply this estimate
to the prepared residual of (8), including its emitted
coefficient, whose one-occurrence bound has the same
exponential decay up to a scale polynomial. For
$k_s=C_\epsilon L^{\epsilon N-(N-s)/3}$ the result is
$O_\epsilon(L^{-(1/3-\epsilon)N})$ since
$\sum_s V_s(x_s L^s)^C L^{s/3}e^{-cT_s}$ is finite at
fixed period. The terminal array itself costs the same
order on either side after the A division. The original
bare bracket and plaquette are the same lifted
expressions in both ensembles. This proves
\[
        \mathfrak D_N(Q_Z)=O(L^{-N/4}),\quad
        \mathfrak D_N(O_N(v_Y/|v_Y|;1))=o(1) .                     \tag{12}
\]
The latter convergence can absorb any fixed subpower
loss. No positivity of a Hilbert space in P enters.

## 5. Use on a translation current

Here is the precise remaining current input for this
application. Suppose $\Theta_{\mu\nu}$ is a centered
tensor with two vector indices in the original reference fields
through weight four, equivariant under the signed
group of §2. Assume its separated divergence vanishes
and its flux on $M$ against a disjoint mass spectator
is $\partial_\nu M$. We allow a subsequence of
reference coefficients with a limit. This paragraph
does not construct that tensor from the supercurrent.
The contraction below takes the divergence on the first
index only, so it requires no symmetry in the two indices.
No boost or charge Ward identity at coincident points
is required. Write $\theta=\sum_\mu\Theta_{\mu\mu}$ for
its coefficient in $\mathcal S$. We show
\[
 \lim_{T\to\infty}\limsup_{N\to\infty}
       |R_{T,N}\theta-2\log(4/3)|=0 .                               \tag{13}
\]

Use the product of §3 with the mass pair and the tensor.
A constant-profile insertion of its trace gives the same
$R_{T,N}$ because the difference of prescriptions is
removed before taking the limit. To see the local
dilatation formula choose $\chi$ supported inside the
box chart and one on a fixed ball about zero. Use the
test vector $x_\nu\chi(x)$ for the divergence at $x$.
The support of the divergence is on one or the other
mass position by separated conservation. In a neighborhood
of position $y$ split $x_\nu=y_\nu+(x-y)_\nu$. The
first term gives the flux on the mass with profile
$y_\nu f_r(y)$, or $y_\nu g_r(y)$. On the second term
one needs only the **first-order** diagonal estimate.
Here are details of the localization.

Multiply $(x-y)_\nu$ by a smooth radial cutoff supported
at distance $O(a_l)$ from $y$, equal to one nearer
$y$, before taking the $x$ derivative. This does not
change the divergence pairing. The derivative of this
test is a bounded scaled profile. Insert a smooth
partition in $y$ on $a_l\mathbb Z^4$ so it has the
form of Contacts (6) with $m=2$, $\sigma=1$. Apply
its Lemma 2 on the fixed box. Its inputs here are
the two-column recursion in §3, the scalar-remainder
estimate on compact supports and the fixed-period
bound on a mixed array separated from a spectator.
For the latter an occurrence joining the spectator
pays $e^{-c L^{19s/20}}$ at level $s$ in addition
to $p_l L^{-29(l-s)/10}$ below $l$, by the cover
argument of [Fixed period §4](fixed-period.md).
For overlapping profiles the array through $l$
has the scalar and counterterm at reference $l$
as in Contacts §2. The two-label scalar is zero by
charge. Below $l$ use the same one-array linear
estimate, with the one derivative width change
costing at most $L^{l/9}$ as in Contacts (7).
Thus the bound of that lemma is
$p_l L^{l/8}a_l$ on the lifted vector, with error
$C_{f_r,g_r}a_l L^{-l/20}$ after pairing. This is
at fixed $r$ before shrinking the mass pair.
On returning to the reference the weight-four
components cost at most
$C_\epsilon L^{(1/10+\epsilon)l}$ times that bound
and vanish. The remaining weight-three contraction
is a multiple of $M$ by parity and charge. Its
coefficient is independent of the profile and the
other label since the localized stencil was fixed.
It has a limit by evaluating against one disjoint
mass with nonzero $G$ in (7). This proves the
required contact statement. The localization can
equally be made on any convergent further subsequence
of the subtracted three-label products.

Let $A(t)$ be the resulting centered trace insertion
in the mass pair with profile one. Summing over $\nu$
the flux contributions are $r\partial_r G-8G$ by
integration by parts on the two profiles. The residual
above is a constant times $G$. Replacing the trace
profile $\chi$ by one and removing
$x_\nu\partial_\mu\chi$ costs $O_d(r^2 p_q L^{-29q/10})$
in the centered measurement. Indeed both changes have
fixed positive distance from the two scaled supports.
A noncancelling partition must have a small-pair
array at zero or join a fixed spectator in the course
of the transfer. In the latter case sum
$p_q L^{-29(q-s)/10} e^{-c L^{19s/20}}$ below $q$,
and use the spare exponential alone above $q$.
Each conversion from the unit-reading mass to
reference units costs $O(a_q)$ by (7) and its proof.
Consequently for $H(t)=e^{2t}G(t)$,
\[
                 A(t)/G(t)=-\partial_t\log H(t)+c
                                       +O_d(e^{-2t}) .             \tag{14}
\]
The constant includes normalization of the two
mass derivatives. It cancels from $I_T$. The remaining
integral is
$\log(H(T)H(3T)/H(2T)^2)+o(1)$, tending to
$2\log(4/3)$ by (7). On each fixed interval the
cutoff limits can be taken under integration by
the compact-profile bounds of §3 and the lower
bound in §2. Every subsequential limit gives the
same estimate after the constant cancels. This is
(13).


## 6. Identifying the coefficient

Fix a large **finite** $T$ for which the two measured
limits in (1) and (13) stay separated from zero.
By (10), boundedness of $R_{T,N}$ and (13) the two
vectors $\theta,v_Y/|v_Y|$ form a uniformly conditioned
basis. In fact the distance of $\theta$ from the line
of the unit vector is at least
$(|R_{T,N}\theta|-|\theta|\,|R_{T,N}v_Y/|v_Y||)/
 \|R_{T,N}\|$. This proves independence directly in
the reference readings without identifying the
entire null space. Write $v_P=a_N\theta+b_N v_Y/|v_Y|$
with $a_N,b_N$ here scalar coefficients, not spacings.
By (9) they grow at most subexponentially in depth.
Equation (10) gives
\[
          \mathcal B_{T,N}(P_N)=a_N R_{T,N}\theta+o_T(1)
\]
where the last term vanishes with $N$ at fixed $T$.
Thus $a_N$ is bounded. The same coefficients work on
all intervals. Letting first $N$ and then $T$ increase
in (1) and (13) gives $a_N\to\pi^2/3$.

Finally the unnormalized difference on $O_N(\theta;1)$
is bounded at fixed period. Use (11) for this fixed
column, whose array growth is subpower, and evaluate
at level zero in the two absolute sums divided once
by the A vacuum. Together with (12) this proves
\[
 \boxed{\displaystyle
  \partial_\delta r_i=
     -\frac{\pi^2}{3}\,\beta'_\infty
          \lim_N\mathfrak D_N(O_N(\theta;1)) } .                   \tag{15}
\]
The limit on the right exists on each chosen trajectory
subsequence with the assumed tensor because the derivative
of the ratio converges and (3) bounds its multiplier
away from zero. At a zero of the P integral with nonzero
A denominator use the derivative of the quotient itself
as in [Vacuum (14)](../overlap_adjoint_20261205/overlap_vacuum_energy_zero_dec26.md).
Equation (15) is independent of a constant on the trace
and fixes the sign for the bare sum $P_N$ used here.
Its use to obtain a vacuum energy still requires the
separated tensor and its normalization, the mixed
supercurrent flux and a selection argument in volume.
