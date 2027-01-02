# Uniform tests at a fixed stop of the second integration

OpenAI Codex, 2027-01-01. Use [the common cutoff](common.md),
[the retained induction](../../research/overlap_adjoint_20261205/overlap_joint_schedule_variation_dec26.md)
and [the two separations](../../research/overlap_adjoint_20261205/overlap_joint_schedule_passage_dec26.md).
Fix physical period $d$, stop $t$, $a=a_N$, $y=y_N$,
$\beta=\beta_{\rm bare}\asymp y$. Here and through the
joint estimates $N$ is the depth of the second schedule.
Our estimates are uniform on the selected family from
the individual onset for $t,d$ onwards.

## 1. Separated marks on the open ket

Use the measure and definitions of variation §1 with the actual
column $B_t$ and $T_{I,t}$ in the second integration. All of
(1),(2) there hold pointwise or on integration as indicated.
Indeed the pairing acts on each octet and the wave is real.
There are still $16V_t$ complete lines. The complete test
$\Xi$ of norm $2^{8V_t}$ is independent of the history.
Common §4 and finite packing at $t$ give
$\int\|T_{\varnothing,t}\|\,d\mu/\mathcal Z\le C_{t,d}$.
Fixed-level constants are used only after evaluation on the
whole output. Keep the flag and actual first noise events of
variation §2, allowing the threshold for the noise to depend
on the index in §3 below.

Write $A_r=M_{N-r,N}$, $0\le r\le N-t$,
$\varepsilon=10^{-9}$, $\lambda=3-\varepsilon$,
$\theta=3-2\varepsilon$, $p=\theta/2$.
For each of $m$ original slots and $q$ events choose
$0\le l_i\le N-t$ zero on events. A positive $l_i$ requires
separation in periodic maximum distance at least
$K b_N A_{l_i}$ from all other labels, with
$K=C(1+\log L_N)$. Require
\[
       \sup_{r,z}\sum_{i:v_i^{(r)}=z}
            A_{\min(r,l_i)}^\theta A_r^{-\lambda}\le C_0           \tag{1}
\]
on their iterated parents. For joint event $\mathcal B$,
\[
 \int_{\mathcal B}\|T_{I,t}\|\,d\mu/\mathcal Z
 \le C_{t,d}\exp(-q S_y^{3/2})
                   \prod_{i\in I} C y^{\varepsilon/2} A_{l_i}^{-p}. \tag{2}
\]
The onset may depend on the fixed $C_0$. For bounded counts
take maximal lengths. With $d_i$ equal to one plus nearest
distance capped by $A_{N-t}$, using the cap for a lone site,
the cost per coordinate is then $\le C y^\varepsilon d_i^{-p}$
since $2K b_N L_N$ to the power $p$ fits $y^{\varepsilon/2}$.

To verify (2) use each complete sum in variation (2).
Replace a single-line test by the sum of its eight nonnegative
colour choices, zero beyond eight pairs per chirality and site.
Attach radii $y^{-\varepsilon}$ to the chosen pairs and events,
with extra factor $e^{2 S_y^{3/2}}$ on events. All fixed-index
multipliers below, including the cost $8h_N^2$, first stencil
bounds, chart margins and combinations of these with powers
of $L_N$, enter the delay list of orderstep §1. Include the
bounds for each fixed multiplicity up to $J_N$ when needed.
Site flags use the assigned packing factors of variation §2.
Use that section's smooth noise majorant with $J_N+1$ bounded
derivatives in the squared chord. Each occurrence needs its
own first noise seed, since its threshold exceeds twice the
regular margin after delay. The costs including the increased
radii fit the gain $\exp(-c_j S_y^2)$ per seed by delay,
with $c_j^{-1}\le (1+\log\log y)^{1/10}$. Keep the held
arguments of the choice tests on each possible branch.

At step $r$ multiply each original radius by
$A_{\min(r,l_i)}^\theta$. The sum with exponent two over
entries carrying one distinguished label $i$, at these
radii, is bounded by
\[
 U_i(r)=y^{-4\varepsilon/5} A_{\min(r,l_i)}^\theta A_r^{-\lambda}.
\]
This holds at entry for pairs, and at the first integration
for events by the extra seed reserve, also paying
$L_N^\lambda$. Retain the cover through each label. At a
site hit a label at parent distance $l$ needs cover at least
$l/(2b_{N-r}+1)$. Using one exponent and (1) bounds the hit
at exponent one by $C C_0(1+b_N)^4 y^{-4\varepsilon/5}$
which is below $y^{-\varepsilon/2}$. On the next step with
ratio $L$, before growing the radii, the distinguished sum
including new scalar at any fixed larger exponent costs at most
\[
   U_i(r)\left(C_j L^{-3}
       +p_s\sum_{l\ge1}(p_s y^{-\varepsilon/2})^l\right)
                  \le L^{-\lambda} U_i(r).
\]
Here $s=N-r-1$. The linear term is jets (1) at the lowest
even weight with one child prescribed. A constant is extracted
before counting the remaining scalar vertices. There is no
child count on the total sum. For the other terms root the
two tree sums of extension §2 at the distinguished entry and
use the hit for each further mark. One exponent on these
hits suffices by the projected cover cost below $1/8$ in
columns §2. At the first integration allocate each event
to its forced factor before this count. Choose
$2C_j\le L^\varepsilon$ before the ratio, then use orderstep
(1) and $y\ge y_{s+1}$ for the other term.

Singletons pay just the next radius ratio. A singleton
pair cannot contribute a scalar since its charge is $\pm2$
modulo six. For a multiple term after step $r$ a label with
$l_i\ge r$ now has separation at least
$K b_N A_{l_i}/(2 A_r)$ even allowing for rounding.
The spanning walk of variation §3 on a cover of size $n$
visits its distinct assigned center before moving at least
a quarter of this original scaled separation. Consequently
$\sum_{l_i\ge r} A_{l_i}/A_r\le C n/K$. The logarithm of
all radius growth from just before the step to the end on
this term is bounded by
\[
 \theta\sum_{l_i\ge r}\log(L_{N-r+1} A_{l_i}/A_r)
                         \le C'(1+\log L_N)n/K.
\]
Take $C$ in $K$ large enough to pay it out of the spare
cover. This works also for extracted scalars. It proves
the induction, and summing scalar increments and the final
exponential costs $\exp(C(m+q))$ since
$\sum_r A_r^{\theta-\lambda}<\infty$ uniformly.
Use the vacuum bound once, remove the radii and sum the
two complete factors as in variation (2). Each event
occurs in both factors, retaining the stated gain. With
arbitrary positions, no events and $m$ unrestricted, reduce
all input radii by $1/(1+m)$ and set all lengths to zero.
The hit and final sum are then bounded irrespective of $m$.
The result costs at most
$C_{t,d}\exp(C(1+m)\log(2+m+y))$.

## 2. Separated derivatives

Each raw step has absolute block row and column sums at most
$L^{3/2},L^{-5/2}$ before its wave by the uniform residue
counts of a single centered box. The orthogonal octet paths
and signs preserve this majorant. For every fixed $\delta>0$
\[
 \|B_t\|\le C_{\delta,t} M_{t,N}^{-1/2+\delta},\quad
 \sup_i\|(B_t)_{\cdot i}\|_1+
 \sum_i\|(\partial_e B_t)_{\cdot i}\|_1
                  \le C_{\delta,t} M_{t,N}^{-5/2+\delta}.          \tag{3}
\]
Indeed the waves cost $\exp(\sum_{s\ge t}|z_s|/2)$, absorbed
into half the loss by orderstep (2) and a finite prefix.
Only the first raw tree with its smooth clip depends on
$e$ at fixed later fields and choices. All affected paths,
both ends, the derivative constant and $L_N^{5/2}$ enter the
fixed-index list, fitting the remaining loss. The input range
is below $\sqrt y/100$ after delay. Two separated derivatives
of a column entry vanish.

Take fixed $m$ original slots, $k$ bonds and $q$ events,
the latter two sets separated by $10H$ within their union
and from the slots. Use $H=\lfloor a^{-1/100}\rfloor$
for $k+q\le y^2$, or $H=\lceil\sqrt y\rceil$ for bounded
$k+q$. Then
\[
 \int_{\mathcal B}\|\partial_1\cdots\partial_k T_{I,t}\|
       \,d\mu/\mathcal Z\le C_{t,d,m}y^{m\varepsilon/2}
                     y^{-k/16}\exp(-q S_y^{3/2}/2).                 \tag{4}
\]

Here is the uniformity check in bonds §§1–2. Use (2) with
lengths zero on the originals. In the boxes of radius $2H$
around the separated centers add bounded groups of slots
or events with $A_{l_i}\le y$. For $A_r<cH$ a parent meets
at most one extra group. For larger ratios their contribution
to (1) is $\le C y^{2+\theta}(cH)^{-\lambda}$ in the first
case, bounded by the count in the second. This proves the
needed (1). For discarded endpoints past $H$, joined Wilson
derivatives and cross-equation tails use the unrestricted
estimate of §1 with at most $m+2k$ slots and no events.
With ordered partitions bounded by $2^k k!$ and contacts
by $(m+2k+1)!$, their cost is at most
\[
 C_{t,d}\exp(-cH+C(1+m+k+q)\log(2+m+k+q+y)).
\]
It fits half of (4) in both cases since $S_y^{3/2}=o(\sqrt y)$.

For the remaining terms take $R=\lceil y^{1/32}\rceil$,
and maximal lengths with $K b_N A_{l_i}\le R/16$ on
the separated pair only. The free trace still vanishes
by the full skew octet generator. Exterior multiplication
for an output contact or moving column uses (3) before
taking the norm. Thus bonds §2 costs per derivative at most
\[
 C_{t,d} y^{2\varepsilon}
 \big[(16K b_N L_N/R)^\theta+R^3\tau(y)+e^{-cR}
            +(1+R)a^{9/5}+R^4 e^{-S_y^{3/2}}\big]
                              \le y^{-1/16}/2 .
\]
Here $\theta/32-2\varepsilon>1/16$ and all factors in
$K b_N L_N$ are subpower in $y$. This absorbs even the
fixed period cost per derivative before multiplication.
A marked bad box used one of $O(R^4)$ flags. Keep all
prescribed events with (2) and absorb their constants into
half the reserve. This proves (4).

## 3. Products and equation rows

Let $D$ contain the other links, all auxiliary coordinates
and fixed choice data of smoothing §1. Use a single ordered
fundamental product $W$ with $b'$ segments as in smoothing
§4 in either regime of §2. For $d\rho_{I,t}=T_{I,t}d\mu/\mathcal Z$
we obtain
\[
 \|(W,D)_*\rho_{I,t}-dg\otimes D_*\rho_{I,t}\|_{\rm TV}
              \le C_{t,d,m} y^{m\varepsilon/2-b'/32},               \tag{5}
\]
where $dg$ is SU(3) probability Haar. At each index include
$d_L$ and all chart bounds, the threshold $\delta/3$ in
smoothing §1, the reciprocals of the two rates there, the
bump mass and $C_1$ chosen in smoothing §4, in the finite
delay list. In particular require $C_1 d_L$ and the fixed
products of constants below to be at most
$(1+\log\log y)^{1/10}$. The conditional law uses the
actual shifted stiffness, with the same strict Hessian after
choosing the two radii for that index. No derivative of an
auxiliary choice indicator is used. Applying smoothing
§§2–3 to an arbitrary centered test of $W$ preserves its
zero integral in the remaining suffix after each segment.
Apply (4) to all the resulting derivatives and event probes
together. With $M=\lceil C_1\beta\log\beta\rceil$ the cost
per segment including failed charts is
\[
 C'_j\left(\beta^2 e^{-c'_j(M-1)/\beta}
       +(1+\sqrt{\log\beta})y^{-1/16}
       +M e^{-S_y^{3/2}/2}\right)\le y^{-1/32}.
\]
Restoring the mean as in smoothing (4) gives (5).

In particular $h_*=\lceil y(\log y)^{3/2}\rceil$ straight
steps fit arbitrarily many fixed segments in the second
regime, yielding $O_{B,t,d,m}(y^{-B})$ for any fixed $B$,
also in a single circuit. On disjoint products each with
its own unused stretch, telescope in full variation at the
sum of these errors. On a monotone short lift of length
$D_*=\lceil a^{-1/20}\rceil$ the first regime admits
$b'=\lceil400u\log(1/a)/\log y\rceil\le y^2$ for fixed
$u\ge1$ on an isolated piece, since
$b'(4d_L M+300H+10)=o(D_*)$. The power in (5) absorbs
the fixed factors with a gain of $a^{8u}$.

For a path equation row $e=a^{-1/2}v^T C^{-1}B_t^T$ of
incident §1 retain the entire output. Expanding its squared
norm against $|\rho_{\varnothing,t}|$, use (3) with
$\delta=1/10$ at both endpoints and the neighbor count
there through distance $100D_*$. On the other pairs the
last isolated stretch of the longer path misses both column
stencils since their ranges are below $H/100$. Write the
variation density as $\langle\Xi,T\rangle$ first and apply
(5) at $u=1$ to the lone adjoint, which has zero Haar average.
The bound per root at unit squared counting budget is
\[
 C_{t,d} a^{-1+24/5}(D_*^4+a^8(d/a)^4)\le C'_{t,d}a^{7/2}.
\]
For several roots at one width the cross integrals vanish
by independent rotations, contracting the output index
even when it is at a root. Sum the squared weights and use
Cauchy–Schwarz over $O(1+\log(d/a))$ widths including the
fixed rays. The second moment is $\le C_{t,d} a^{17/5}$,
so the integrated norm of $(e\zeta)T$ divided by $\mathcal Z$
is $\le C_{t,d}a^{3/2}$. No derivative or supremum bound
on arbitrary local Borel rows is part of this path argument.
