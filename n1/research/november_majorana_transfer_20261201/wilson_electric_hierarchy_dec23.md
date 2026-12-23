# Joint electric, equation and gluino coefficients on long Wilson cells

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
at D01–D04 and E10. Li Botao, operator. OpenAI Codex GPT-6
/root, 23 December 2026 UTC. [Target and base](wilson_electric_time_target_dec22.md).
Use [time §§1–4](wilson_electric_time_dec22.md) and
[intervals (1)–(8)](wilson_electric_intervals_dec23.md).

## 1. Physical readings

Use the original thermal cube with $a=1/(36b)$, $b=3^j$,
$N=36b^2$, $h=1/\beta=g^2/4$, $\beta=4\log N$,
$|m|\le1/2592$. Keep [energy (1)](wilson_electric_energy_dec22.md),
$\log(Z_2/Z_1)=o(Nh)$. The estimates hold uniformly on
the closed complement of [the mass interval (2)](wilson_orbit_window_dec22.md).
Uniformity on any other family means that the little-oh
in the spin comparison holds uniformly there.

Use the [raw tags (2)](wilson_raw_hierarchy_dec22.md) in
the order $k$ equations, $l$ ordinary gluinos, $n$ electric
clovers, with their actual factors
$$
       a^{3/2}D_W(m)\lambda,\qquad a^{5/2}\lambda,\qquad
                              a^2 F_{0i}/g .
$$
Keep the joint equation subtraction only. Use all spin and
color components and any of the three electric directions
$i$ at each clover. Sum each slot over **all** fine sites
against a smooth joint test $\Phi$ supported in a fixed
compact physical box in each argument. Write $\mathcal T(\Phi)$
for the maximum supremum norm after applying $(1-\Delta)^4$
in any subset of the arguments, including the empty subset,
with physical Laplacians. We use [the original complete
ordered law](wilson_critical_products_dec21.md), blob
**a71f928510b93ca042d71b72a31e3ead6c82b118**, including temporal
antiperiodicity, periodic spatial spin and links, the negative
Majorana exponent, charge division and signed $Z_1$.

Here specify the following **rectangular source geometry**.
Partition the lattice into translated cells with time side
$b$ and spatial sides $D$, with $D$ a fixed ternary power
dividing $b$. The lower corner of each cell is its own root.
Use the actual time-first digit paths to this corner with
the spin signs for fermion tags. These are restrictions of
the $b$ tree translated to the corner. A different spatial
cell uses its own root, even within one larger $b$ cube.
Thus the time side has fixed positive physical length $1/36$.
This family uses no change of the Wilson action and no
multiplicative correction for the aperture. It does not
identify the roots with a common large spatial corner.
There are no additional gauge observations.

For $k=l$ and $n=2q$, define $\mathcal J_D(\Phi)$ as follows.
For each permutation $\pi$ matching the equations to the
ordinary rows take the product of the corresponding $C^{-1}$
spin contractions and inverse color metric entries with sign
$(-1)^{k(k-1)/2}\operatorname{sgn}(\pi)$. For every perfect
matching of the $2q$ electric labels multiply by one inverse
color metric entry per pair and by the following matrix
element for its two spatial axes $i,j'$:
$$
 \begin{aligned}
 K_D(i,j')&=\frac1{D^3}\int_{[-\pi,\pi]^3}
   \left|\sum_{\substack{x\in[0,D)^3\\{\rm spatial\ offsets}}}
                       e^{{\rm i}p\cdot x}\right|^2
               \frac{\sin p_i\sin p_{j'}}{u}\,\frac{d^3p}{(2\pi)^3},
 &u&=\sum_{\substack{d\in\{1,2,3\}\\{\rm spatial\ axes}}}
                                     4\sin^2(p_d/2).
 \end{aligned}                                                       \tag{1}
$$
Use zero at $u=0$. The inverse color metric is the identity
in the orthonormal Pauli frame. The matrix $K_D$ is **per
color component**. The factor $1/3$ in the scalar dot reading
has already converted the three-component contraction to
this entry. There is no further factor $1/3$ on the inverse
metric. Multiply by the integral of $\Phi$ with
the arguments identified within every pair and ordinary
four-dimensional Lebesgue measure per pair. Sum over the
permutations and matchings. Use the empty products with their
unit coefficient. For $k\ne l$ or odd $n$ put $\mathcal J_D=0$.

The original rectangular reading $\mathcal I_D$ satisfies
$$
 \boxed{\begin{aligned}
     |\mathcal I_D(\Phi)-\mathcal J_D(\Phi)|
                 &\le o_{D,k,l,n}(1)\mathcal T(\Phi),\\
     K_D(i,j')&=0\quad(i\ne j'),\qquad
           \frac13-\frac1{2D}\le K_D(i,i)\le\frac13 .
 \end{aligned}}                                                      \tag{2}
$$
Constants also depend on the fixed support. The first line
is simultaneous for the full continuous test unit ball at
each fixed order. In the second line reflect one spatial
coordinate for different axes. For the diagonal use
$\sin^2 p_i=4\sin^2(p_i/2)\cos^2(p_i/2)$. Dropping the last
square gives $1/3$ by permutation symmetry in the probability
density of (1). The loss is at most the mean of
$\sin^2(p_i/2)$ there, exactly $1/(2D)$ by counting adjacent
offsets. The three-dimensional multiplier in (1) has
operator norm at most one also for the spatial counting norm.

## 2. The charged gaps and their multiplicities

Apply the ordered identity (3) of critical products with no
front insertion. For $k>l$ it is zero. Each other assignment
forces the matched sites to coincide with weight $a^4$. Their
paths and spin signs cancel, giving the ordered mixed entries
above and leaving $p=l-k$ ordinary slots. Odd $p$ gives zero.
The identity holds as a polynomial before the gauge integral,
including for every singular Pfaffian. After summing the $k$
coincidences the absolute counting weights cost a fixed
constant, and their sites are otherwise free. We estimate
the integrated coefficients of the $r=p+n$ remaining labels.

First apply independent site rotations at the roots. The
assigned mixed entries are already invariant. Every remaining
root must have at least two tags, since the adjoint has no
invariant vector. With exactly two, independent projection
gives the inverse color metric times the dot divided by
three. The tensors with more occurrences are bounded at
each fixed order.

Take $A_N=\lceil\beta^3\rceil$. Order the $r$ times in the
fixed physical box, splitting at every successive difference
greater than $A_N$. There is a blank exterior of length at
least $N/2$ eventually. We can discard all terms containing
a time group with just one tag with error smaller than every
fixed inverse power of $N$ after all position sums. To see
this, place the temporal seam outside the box and all
touched cells. Take temporal gauge on this enlarged interval.
The long vertical parts of every path are now identity.
All that remains for each tag is a bounded endpoint interval
of width depending only on $D$, transforming as one adjoint
at its spatial corner under time-independent site rotations.
The constant root tensors can be held as external contractions
until the end.

In this gauge transfer on the enlarged interval is unrestricted
between markers. The exterior is neutral, by the Haar
holonomy. On each sufficiently long interior gap of length
$g_0$ split the transfer into the neutral part and its
orthogonal complement. With a nonneutral choice,
[energy (1)–(2) and one-sign reflection](wilson_electric_energy_dec22.md)
give
$$
      \|(1-P_0)(T')^{g_0}\|_{N/g_0}
              \le \tau^{g_0} e^{-c h g_0},
$$
where $P_0$ is the neutral projection. Indeed the full
nonneutral trace is at most $Z_2 e^{-c_1 Nh}$ by
[reflection (1)](wilson_holonomy_reflection_dec20.md).
Keep all components in that estimate. The fixed spatial
matrices cost their bounded norms, each scaled clover
costs $C\sqrt\beta$ by its compact link expansion, and
each ordinary slot costs a constant by the joint centered
row bound of [time sources (2)–(3)](wilson_holonomy_sources_dec21.md),
blob **c0eb2f7a499dc99b2eb55eff68843a9597f4595e**. At shared
times use one coherent integral. Hölder on the unrestricted
parts costs at most a fixed factor, since their total length
is at most $N$ and $\operatorname{Tr}(T')^N\le2 Z_1$.
Thus the crude fixed-position bound is $C\beta^{n/2}$
and each gap of length at least $A_N-O_D(1)$ chosen
nonneutral gives $e^{-c'\beta^2}$. This absorbs the polynomial
number of all positions, with constants depending on order.
Discard every summand with a nonneutral projection on **any**
intergroup gap, also for groups of size two and higher.
There are at most $2^r$ choices of projections. Between the
remaining neutral cuts a singleton vanishes by the independent
site action in that interval.
In this argument the trivial matrices from the vertical
pieces carry external indices. They impose no static energy
cost on the unrestricted gap estimate.

Let $v$ be the number of distinct roots and $z$ the number
of time groups. With singletons excluded, $v,z\le r/2$.
The spatial corners cost at most $C a^{-3v}$ including
the bounded choices of physical time cells. Spatial offsets
cost a constant for fixed $D,r$. In each group keep one
time at cost $C/a$ and the others at cost $C_r A_N$ each.
Including the weights, the result is bounded by
$$
     C\,\beta^{n/2} A_N^{r-z}
       a^{\,p/2+3(r/2-v)+(r/2-z)}\|\Phi\|_\infty .                  \tag{3}
$$
Indeed $5p/2+2n=2r+p/2$. This tends to zero unless $p=0$
and both partitions consist of pairs. The empty list needs
no gap estimate and gives just the mixed quadratures.

For the remaining pairs, two roots at the same spatial
corner but different time cells cost an extra $O_D(a^3)$
in (3), by deleting a free spatial choice. Discard them.
Every time pair now uses just one root: the projection
between neutral cuts kills two adjoints at distinct spatial
corners by independent spatial rotations. Thus the two
partitions are identical. All surviving source contractions
are the scalar electric pairs prescribed in (1) with
the external inverse metrics restored. No two separated
pairs have been averaged independently.

## 3. Separated pairs in one trace

For each matched pair retain the earlier time $t$ as its
anchor. Use each orientation of the two labels in turn,
using lag zero only in one orientation. For a fixed choice
of anchors and offsets the later times have independent
lags $0\le n'\le A_N$. We may keep anchors at distance at
least $3N^{1/4}$ from one another and at least $A_N+2L$
from the ends of their time cells, where $L$ is the fixed
padding of time §2. Removing the other choices costs
$C a(N^{1/4}+A_N+2L)$ times the polynomial in $\beta$ of
(3). Indeed the boundary test removes that many choices at
one anchor, and the pair test does so after fixing the other
anchor. There are boundedly many time cells in the test box.
The order of anchors is now independent of all lags.

Replace every clover argument of the test by the spatial
corner and the anchor time of its pair. The error costs
$C a(D+A_N)\mathcal T(\Phi)$ times the same polynomial.
One may enlarge the compact support box by a fixed margin.
The first derivative bound follows from [the separated
Fourier expansion §2](wilson_spacetime_readings_dec22.md)
or the summability in four dimensions of
$(1+|\nu|)(1+|\nu|^2)^{-4}$ over Fourier modes $\nu$.
The remaining test has no lag dependence.

Use the weighted columns of intervals §1. For each lag
choice the exact trace is a product of $Q_{n'}$ with
neutral gaps between them, paired on the left and right
with $1$, as follows from taking the trace after multiplying
back the right powers of $\Lambda$. A gap between two
fixed anchors has length $g-n'$ with $g\ge 2N^{1/4}$
for large $N$, since the earlier interval ends $n'$
steps later. All lengths here sum to $O(1/a)$ except the
exterior neutral power left in the thermal weight.

Insert $F_N$ on both sides of each internal gap using
intervals (2). This has negligible error even after all lag
sums. Indeed the prior and subsequent products, read toward
the gap and using the adjoint on one side, satisfy intervals
(1). There are polynomially many lags. On the supported band
we can replace the intervening power $g-n'$ by $g$, since
$$
  \sup_{\substack{1-2\eta\le r\le1+2\xi\\0\le n'\le A_N}}
          |r^{g-n'}-r^g| \le C A_N(\eta+\xi),
       \qquad \eta=N^{-1/8},\quad \xi=N^{-3/4}.                     \tag{4}
$$
Here $g\le C\sqrt N$ and $A_N\eta\to0$. The weighted norms
on either side of each replacement are at most a fixed
power of $\beta$, uniformly in the positions. Indeed start
at $1$, use norm-one filters, (2) of intervals for each
unmarked stretch and the compact expansion at the fixed
number of marked slices, with $C\sqrt\beta$ per clover.
The intervening transfer inside each pair may have length
$A_N$ but is a **single power** there. This proves the
claimed bound also for the weighted adjoints acting from
the other end. Consequently (4) costs $o(1)$ even summed
over the fixed power of $A_N$ lag choices.

We can now sum each pair separately **as an operator**.
The product consists of blocks $F_N Q F_N$ of intervals
(8) separated by $\mathcal R_0^g$. At the exterior use
$F_N1=1$. From the right, apply the second line of (8)
to replace a block on $1$ by its scalar times $1$ with
vanishing norm error. Each error still satisfies intervals
(1), so the first line of (8) and intervals (2) bound the
effect of every subsequent block and gap by a fixed
multiple plus negligible errors. The scalar coefficients
are uniformly bounded by time §3. At fixed order this yields
the product of the free scalar sums with error $o(1)$
uniformly in the retained anchors and offsets. The argument
does not multiply an uncontrolled number of inverse
eigenvalue differences.

## 4. Counting the limiting contacts

Sum the two time orientations, counting zero once. By
[time (5)](wilson_electric_time_dec22.md) and its proof,
the scalar limit at fixed spatial offsets $x,y$ is precisely
the integral there with $e^{{\rm i}p\cdot(x-y)}$. The time
sum now uses mesh $a$ for one anchor per pair, independently
of the physical time cell. For each $a^4$ per clover pair
the spatial corners use mesh $aD$ with residual factor
$D^{-3}$. Summing the two independent offsets supplies
exactly the squared Fourier sum in (1). Restoring every
removed anchor coincidence or boundary choice on these
bounded scalar sums costs $o(1)$ by the counts above.
Mixed pairs use the original mesh $a$ in all four axes.
Riemann errors are bounded by $C aD\mathcal T(\Phi)$ with
$D$ fixed. The mixed sign is the determinant sign of
critical products (3), since no spinor rows remain. This
proves (2).

On a common sequence one may let $D$ tend to infinity
sufficiently slowly through powers of three. For each
integer $d\ge1$ fix $D=3^d$ and choose a strictly increasing
threshold $j_d\ge 2d$ so that (2) has error at most $1/d$
on the unit test ball for all orders at most $d$ and support
in the centered box of radius $d$, for all $j\ge j_d$.
This is possible uniformly on the closed mass complement,
or on a family satisfying the stated uniform spin comparison.
Use this $D$ until the next threshold. Then $aD\to0$
and the electric covariance is exactly one third the
identity in the three electric directions, with the inverse
color metric. The same sequence works for every fixed order.

This is a contact hierarchy at one positive time side.
It supplies neither a separated interaction nor a
propagating ordinary gluino. The spatial side $D=b$
in the original cubic test is not proved by this sequence.
Magnetic clovers, independent local currents and the spin
comparison at a tuned mass remain separate issues.

## 5. Periodic cylinders at every mass in the cap

On the physical cylinders of [static estimates §1](wilson_electric_cylinder_dec23.md),
the time estimate (1) of [the pair](wilson_electric_time_dec22.md),
the two interval bounds (8) and (2) of this note all hold
uniformly for **every** $|m|\le1/2592$, with the same $K_D$.
The slow-$D$ conclusion holds on one sequence for this whole
mass family and every allowed length, by taking the supremum
over both in the threshold choice. This retains the periodic
spatial spin even through the critical interval.

Indeed [static estimates (1),(2) and §3](wilson_electric_cylinder_dec23.md)
give energy (2) on the reachable spaces, its sharp last
exponent and the trial (7). All kernel and ratio identities
there keep the same $N$th powers and $Z_1$. The bounded-patch
inputs in the tail, time and interval proofs are gauge
polynomials at each fixed gap. Use [patches §§1–4](wilson_electric_patches_dec23.md)
before sending the gap to infinity. The crossed interval
estimates and the gap discard of §2 use the restriction in
static estimates §1 throughout. For the original gluino rows
the relative bound on each coherent integral uses only the
same spatial matrix inequalities $1+m\le B_m\le7+m$ and
the same bounded site degree. The mixed identity is algebraic
at any finite volume. The box sums in (3) count only the
fixed physical support, and the exterior time length is
unchanged. All translated cells fit since $N\mid L_1$.
This proves the extension. The threshold $L_*(N)$ has
no claimed upper bound of order $N$. This result does not
establish the missing sign comparison on equal sides.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
