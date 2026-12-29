# All ordinary orders on one massive draw

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap D01.2 with C14.2, C17 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input 9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9e1d4f5f01d42c6e158c5bd5df8c0705ab383d42).

Use [Law (1)–(8)](law.md) and the elementary rows of
[AP Measured §1](../overlap_ap_measured_dec25.md) with their
signed paths, deterministic data and physical powers.
For each ordinary row the power is $\sqrt a$ on the
counting-space column $v$ before any blocking noise.
Use the prescribed local columns and the actual
[profile budgets (2)](../overlap_division_profiles_dec24.md).
We prove the following version of
[Hybrid (3)](../overlap_spectrum_hybrid_dec25.md)
with $m$ now denoting the **bare mass**, $b$ the number
of ordinary rows, and $\varepsilon=10^{-9}$. For any
fixed $C'>0$ after the period and class delay, for
all $b\ge1$,
$$
 \boxed{\displaystyle
 e^{C' V_t} [\|T^m_{I,t}\|]_m
        \le [C a^\varepsilon(1+b)^{9/10}]^b .}                      \tag{1}
$$
There is no constraint on the elementary source
degree versus the cutoff. The full output and
variation in the original and auxiliary gauge draw
are retained. The estimate is for the unfiltered
physical word. There is no spectral subdivision
inside this norm.

## 1. Signed lists and the path geometry

For $1\le b\le a^{-1/10^6}$ first consider the **signed**
evaluation $[\langle\xi_t,T^m_{I,t}\rangle]_m$, with
the fixed complete-line row of Law §1. We show
$$
       |[\langle\xi_t,T^m_{I,t}\rangle]_m|
                          \le (C a^{1/2000})^b .                    \tag{2}
$$
Use chiral rows. The data also allow their partners
under conjugation and the two-spin matrix.
No spectator reading of a selected path bond is
permitted in (2).

Expand paths by widths and roots as in
[Ordinary §§2–3](../overlap_joint_schedule_ordinary_dec26.md).
The complete-line row, the sea mass and the auxiliary
integration are invariant under simultaneous site rotations.
Local letters are singlets. At a path slot the endpoint
rotation cancels against the coordinate ket, leaving the
adjoint rotation at the root. This remains true for
coincident sites or internal traversals. Every root
appearing just once gives zero. For each fixed choice
of widths, summing absolute products of the remaining
root weights costs at most $b^b$ by partition into
equal roots and Hölder with the size of each class
as exponent. Each size is at least two. Include a
fixed anchor with unit weight. There are at most
$C_d(1+y)$ widths per row. The sign of the spin
lift is retained at each occurrence.

Now expand endpoints as independent uniform counting
variables $z_i$ in the boxes of sides $h_i$ of Ordinary §3.
On a path the outside factor is $a^{1/2}h_i^2$.
For a ray, and when expanding a local row, take a
box with $c/a\le h_i\le C_d/a$ and restore the bounded
extra factor $(a h_i)^2$, with the prescribed polynomial
envelope on a local column. Use the fixed subdivisions
and zero extensions there. The independence is only
a device for the sums over positions. All rows use
the same gauge draw.

With $D_*=\lceil a^{-1/64}\rceil$ call a path large
if $h_i\ge a^{-1/8}$. Call it isolated when it is
large, its length is at least $40D_*$, and its
endpoint is at periodic maximum distance greater
than $40D_*$ from every **other path**, including
the endpoints of short paths. In this definition
do not count local sites. The balls of radius $5D_*$
about all isolated endpoints are disjoint.

For fixed path endpoints first consider the case that
at least one of these balls has no local site.
Expand the local rows into sites for this case.
Choose the first isolated endpoint with that property.
On its stretch between $D_*$ and $2D_*$ steps back,
all local stencils miss the chosen links. All other
paths stay outside, and every word site has the
margin in [Passage §2](passage.md) by monotonicity.
The positions and all choices of the test are fixed
before integration. Thus Passage (2) costs $K_t' a^{8b}$
on the signed integral. The outside factors and all
absolute site sums cost at most $(P_N a^{-3/2})^b$
before the root partition count. This proves (2)
for this part, including $\|\xi_t\|=2^{3V_t}$.

Otherwise assign to each isolated endpoint the **first**
local label in its ball. With $k$ isolated paths this
fixes $k$ distinct local labels. Expand only those
labels for now. The remaining restrictions on each
free local label forbid some of these balls, depending
only on the fixed path positions and label order.
In particular there is no constraint on one free
local label involving any other free local position.
Write $j$ for the remaining path count and $i$ for
the free local count, so $b=2k+j+i$.

## 2. The cost of the path events with unequal widths

For every nonisolated large path choose a witness,
either the short length, or another path within
$40D_*$ of its endpoint. These witnesses need not
be unique. The absolute estimates below permit
a union bound. At fixed target path the probability
of the second event, in the source endpoint, is
at most $C(D_*/h_i)^3$. Indeed each lift of the
target through the enlarged box of the source
traverses at most $C h_i$ bonds inside, since it
is coordinate monotone. A bounded number of lifts
suffices by the original span conditions.
Cover by $C(1+h_i/D_*)$ balls and enlarge them by
$40D_*$. The short length event has the stronger
fourth power by its fixed root.

For each witness pattern direct an edge from the
source to its chosen target, with a terminal condition
for short length. Integrating leaves first costs the
above probability on each removed edge. For a cycle
do **not** discard an edge at an arbitrary width.
On the probability spaces of its vertices the
indicator kernel of an edge has Hilbert–Schmidt norm
at most $C(D_*/h_i)^{3/2}$ by the bound conditional
on the target. The cycle integral is the trace of
their product. Its modulus is at most the product
of their Hilbert–Schmidt norms, by Cauchy–Schwarz
on two factors and bounding the other operator
norms by their Hilbert–Schmidt norms. There are
at least two factors. This proves the product bound
$$
             \prod_{\substack{i\\\mathrm{nonisolated\ large\ paths}}}
                       C(D_*/h_i)^{3/2}.                            \tag{3}
$$
Isolated paths have no outgoing edge. An assigned
local position required to be within $5D_*$ of
one of them is always a leaf, since no path event
points to a local site. When those local positions
are included in the probability, multiply (3)
by their **full** factors $C(D_*/h_i)^4$.
All restrictions on the free local positions
can be discarded in this absolute probability
bound. The choice of isolation pattern itself
can be dropped after the indicated necessary
events have been retained.

## 3. Two bounds for the same configurations

In what follows the powers listed are the gains
in $a$ after the deterministic site factors.
We leave outside $K_t'$ with an increased constant,
polynomial factors per slot and the counts specified
below.

**First bound, $i\ge j/14$.**
Hold path and assigned local positions fixed. Discard
their bounded matrix multipliers in the absolute
integral. Apply [Local (1)](local.md) on these
coordinates and the free local rows with their masks
from §1. Each free local row earns $2/5$.
Each isolated pair of path and first local label costs
at most
$$
          C_d a^{-3/2}\,a^{5/2}D_*^4
                              \le C_d' a^{1-4/64}
$$
by summing the physical local coefficient in that
ball. This is uniform in the path endpoint. Use
(3) on the other paths. A small path costs at most
$a^{1/4}$, and a nonisolated large one costs at most
$$
        C a^{1/2} h_i^2 (D_*/h_i)^{3/2}
              \le C_d a^{-3/128}.
$$
Hence the total exponent is at least
$$
  \frac{15}{16}k+\frac25 i-\frac3{128}j
      \ \ge\ \frac{b}{250}.
                                                                    \tag{4}
$$
Indeed at $i=j/14$ the gain per $i+j$
is $(2/5-42/128)/15=23/4800>1/250$.

**Second bound, $i<j/14$.**
Expand every position and use [Sites (5)](sites.md)
with $p=49/100$. Take Hölder exponents $4,4/3$
on the spatial weight and the event indicators.
For the spatial factor, with $\mathbf E$ denoting
the uniform endpoint sums,
$$
 \left(\mathbf E
    \prod_{\substack{r\\\mathrm{slots}}}d_r^{-4p}\right)^{1/4}
 \le [C(1+b)(1+d/a_t)^p]^b
             \prod_{\substack{r\\\mathrm{slots}}} h_r^{-p}.          \tag{5}
$$
To verify (5) use the cap $l^{n-t}=a_t/a$
or one directed edge to another slot per factor,
as in [Profiles (7)](../overlap_division_profiles_dec24.md).
The cap term is at most $(d/a_t)^{4p}h_r^{-4p}$
on a box no wider than a period. For a fixed target
the shell sum for $(1+\mathrm{dist})^{-v}$ on the
source box is at most $C_v h_r^{-v}$ for $0<v<4$.
For a leaf use $v=4p$. For the Hilbert–Schmidt norm
on a cycle use $v=8p=98/25<4$ before the square
root. Sum at most $(1+b)^b$ choices. This includes
all repeated positions.

The event factor is (3) with the assigned local
leaf factors, raised to $3/4$. Thus a nonisolated
large path costs at most
$$
      C a^{1/2} h_r^{2-p} (D_*/h_r)^{9/8}
          \le C_d a^{1/2-(2-p-9/8)-9/512}.
$$
Its exponent is $23/200-9/512>9/100$.
A small path earns at least $1/2-(2-p)/8>1/4$.
A free local label loses at most $3/2-p=101/100$.
An isolated path and its assigned label earn together
at least $3(1-1/64)-2(101/100)>9/10$.
In particular the total gain is at least
$$
        \frac9{10} k+\frac9{100} j-\frac{101}{100}i
                          \ \ge\ \frac{b}{250}.                    \tag{6}
$$
This use of conditional path counting is why a
smaller spatial exponent than in the massless
argument suffices.

For clarity on uniformity in $b$, equal-root
partitions, assignments of the first local sites,
and choices of witnesses each cost at most $(1+b)^b$.
Splits into isolated and remaining labels, component
choices and finite profile types cost at most $C^b$.
Local (1) costs $(1+b)^{2b}$, or Sites (5) and (5)
here together cost at most $(1+b)^{3b/2}$ apart
from the displayed polynomial factors in $y,d,l^t$.
One may therefore bound the sum by
$$
 K_t'\,[P_N(1+b)^{10} a^{1/250}]^b .
$$
All powers of $1/a_t$ and width counts are included
in $P_N$. Since $10/10^6<1/250-1/2000$ and
$\log K_t'/\log(1/a)\to0$, this proves (2).

## 4. Absolute variation and the other end of the degree range

For $b\le a^{-1/10^6}/2$ use Law (3) and integrated
Cauchy–Schwarz. For every nonempty subset the signed
read of all its paired rows has the bound (2) with
twice its cardinality. Both members of a pair are
summed **before** this bound, on the same histories.
The empty case uses Law (8). Taking square roots
and summing at most $4^b$ choices including both
chiralities proves (1), with room for $e^{C'V_t}$.

For $b>a^{-1/10^6}/2$ use the true massive Gaussian
of [Source (2)–(3)](../../mass_gap_d01_vanishing_sea_mass_20261229/source.md) at each draw.
For any subset of the $12V_t$ output slots the
absolute coefficient is bounded by $p_m$ times
the product of all row norms divided by $\sqrt m$
per row. Indeed the covariance has operator norm
at most $1/m$. Factor out the row norms and use
the exterior power of the contraction $mK_m C^{-1}$
in the determinant of the restricted matrix, then
take its square root. Odd totals vanish.
By [AP Raw (3)](../overlap_ap_raw_dec25.md) the
measured rows cost $C_d\sqrt{a y}$ and the output
rows at most $\sqrt a\exp(C S_y(1+\log y))$.
Enlarging the constant for $l^t$ as there, summing
all output subsets therefore gives
$$
 [\|T^m_{I,t}\|]_m
 \le (C_d\sqrt{y/\rho})^b
       \left(1+\rho^{-1/2}e^{C S_y(1+\log y)}\right)^{12V_t}.       \tag{7}
$$
This uses $[p_m]_m=1$ on the complete measure.
The logarithm per row of the first factor divided
by $\log(1/a)$ tends to zero by Law (2). The
logarithm of the second factor plus $C'V_t$,
divided by $b\log(1/a)$, tends to zero uniformly
in this range, by the lower bound on $b$ and
$V_t\le C_d\sqrt{\log y}$. But
$$
        a^\varepsilon(1+b)^{9/10}
              \ge 2^{-9/10}a^{-(9/10^7-\varepsilon)} .
$$
This proves (1) at every remaining degree, without
an exponential in $1/\sqrt\rho$ at small orders.
The argument includes the entire original kernel
at its actual positive mass and all output monomials.
