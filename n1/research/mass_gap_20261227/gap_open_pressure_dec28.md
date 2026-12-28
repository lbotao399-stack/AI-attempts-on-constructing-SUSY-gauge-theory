# Open boxes for the clipped integral, with a frame event in the same units

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root. Task overlap-adjoint-20261205,
C14, C18, Xu U14–U16. Input 0ab3e786a9200e51f39f6824dca13e433754728c.
This is a written estimate for the original regulators. No grade change.

## 1. The two costs

Take any sufficiently large even side $n$ and $V=n^4$. Assume
$\beta/\log n$ belongs to a fixed compact subinterval of $(0,\infty)$.
Write $\ell=1+\log\beta$, $u=\beta^{-1}$. Use normalized Haar on
the independent links. Divide **all** single-face weights by
$W_\beta(1)$ in this note and its application. The resulting weight
$w$ is between zero and one, is unchanged by inversion, and has
$-\log w(v)\le C(1+\beta)|1-v|^2$ for $v$ in a fixed neighborhood
of one. This follows from the Wilson exponential and the smooth
autocorrelation, which has a maximum at one. Write $d\mu_X$ for the
product of these normalized face factors times product Haar, in
geometry $X$. Call $X=A$ the all-antiperiodic untwisted theory and
$X=P$ the periodic spin theory with just the magnetic flux $b_{12}=1$.
Use the periodic-link presentation of P with the central correction
on the two outgoing seams. Thus on a non-wrapping open box the local
weights in both geometries agree.

On positive gauge weight use the actual massless half overlap $D_X$
and set
$$
 C_X=\prod_{i=1}^{12V}\max(\sigma_i(D_X),u)^{1/2}.
$$
The subscript denotes the geometry, unrelated to the charge matrix.
Off the support set $C_X=1$. The following comparison uses a third
**finite** side $N=32\cdot3^j\le n<3N$ and volume $V_T=N^4$,
at the very same $\beta$. Use T with antiperiodic spin in time only
and untwisted gauge. With $Z_{g,T}=\int d\mu_T$ write
$$
 g=V_T^{-1}\log Z_{g,T},\qquad
 c(q)=V_T^{-1}\log\mathbb E_{g,T} C_T^q,\qquad
 \rho=\ell^{16}\beta^{-2},\qquad \Delta=c(1)+c(-1)\ge0 .
 \tag{1}
$$
Here the expectation is with respect to the normalized pure gauge
law. Nonnegativity follows by Cauchy–Schwarz. In particular $c(0)=0$.
Our first estimate, for each fixed real $q$, is
$$
 V^{-1}\log\int C_X^q\,d\mu_X
 \ \le\ g+c(q)+O_q(\beta^{-5}).
 \tag{2}
$$
There also exists a single compact domain $\mathcal U$ for the
**untwisted** periodic gauge variables on side $n$, with globally
defined frames $h_x$ on it, such that
$$
\begin{aligned}
 &\max_{e=(x,y)}|1-h_x^{-1}U_e h_y|\le C\ell^4/\sqrt\beta,\\
 &V^{-1}\log\int_{\mathcal U} d\mu_A\ge g-C\rho,\\
 &V^{-1}\log\int_{\mathcal U} C_A\,d\mu_A\ge
                       g-c(-1)-C\rho=g+c(1)-\Delta-C\rho .
\end{aligned}
 \tag{3}
$$
Both the differential in maximum chord norm and the Lipschitz
constant across the domain of the frame map are at most
$C\sqrt\beta$. The full-coordinate statement matters for the
charged change of variables. No common global gauge section is assumed.

The proof of (2)–(3) needs just the pure frame event of Corner and the
finite definitions in (1). Section 5 supplies the smaller-than-first-order
bound on $\Delta$ from Thermal. The next note removes the spectral
clip and supplies a corresponding lower bound for the specific
separated chiral pair, with four exact zero modes contributing.

| Input at the stated commit | Blob | Use |
|---|---|---|
| [Gauge](../overlap_adjoint_20261205/gauge_weight.md) | b48862a87ad76d1e70707bb647f582671a73238f | Normalization and original collar |
| [Magnetic](gap_magnetic_inputs_dec28.md) | 94f95dac8c475b25386e8d915a55026a9ed8bd21 | Seams, product Haar, Wilson gap on support |
| [Corner](../overlap_adjoint_20261205/overlap_corner_frames_dec19.md) | f405c5b4d06bda85909e1791ebc967c15b11c059 | §§1–2, probability (2) and frame construction |
| [Thermal](../overlap_adjoint_20261205/overlap_thermal_density_pressure_dec24.md) | e44a5e17002771ec1ac3371aa1f27fd53e116525 | §§1–3, the signed exponential moments before dividing by the vacuum |
| [Spin](../overlap_adjoint_20261205/overlap_spin_pressure_dec25.md) | 5d27e149e8883539f45656bd531fbb275fc9278a | §1, singular trace comparison |

## 2. An open-box integral at a common size

Let $b$ be the least power of three at least $\beta^{10}$ and
$B=b^4$. For large sides, $N/b$ is an even integer. A box has $b$
**vertices** in each direction and only internal links. On it form
the Wilson kernel $H_b$ by dropping outward hops, retaining the
diagonal. Use a real odd polynomial
$$
 P_k(h)=\frac h{16}\sum_{j=0}^k
       \frac{\binom{2j}{j}}{4^j}(1-h^2/256)^j,\qquad
 D_b^{[k]}=(1+\Gamma P_k(H_b))/2 .
$$
For $|h|\le13$ the partial sum has $|P_k(h)|\le1$ by the binomial
series, also at zero. For $1/\sqrt2\le |h|\le13$ its error from
the sign is at most $C(511/512)^k$. The original and open Wilson
norms are at most 13 by their stencils. The open polynomial needs
no boundary gap. Take $k=\lceil K\ell\rceil$ with a fixed $K$ so large
that the error is at most $\beta^{-12}$. Write $C_b$ for the clipped
half product from $D_b^{[k]}$ and $d\mu_b$ for the internal face
product times internal Haar. In particular $u^{6B}\le C_b\le1$.
Define
$$
                   I_q=\int C_b^q d\mu_b,\qquad
                   i_q=B^{-1}\log I_q .
$$
One has $|i_q|\le C_q\ell$. For the lower estimate take each link
within $\beta^{-1}$ of one. The normalized face loss is $O(1/\beta)$
per face and each link costs $O(\ell)$ in log Haar mass.
This also proves strict positivity.

All these box quantities are invariant under reflecting the internal
links across any coordinate midplane of the box. For the polynomial,
combine the index reflection with a unitary spin conjugation flipping
the corresponding gamma matrix alone, implemented by $\Gamma\gamma_i$.
It flips $\Gamma$ as well. Thus the Wilson kernel transforms with one
minus sign, canceled by the outer $\Gamma$ because $P_k$ is odd.
Principal matrix compressions and the internal oriented hops obey
this rule with the same boundaries. The face scalar is central and
invariant under inversion.

On side $n$ pack an even number $m=2\lfloor n/(2b)\rfloor$ of boxes
per coordinate, starting at zero, leaving fewer than $2b$ vertices
per coordinate interval unused at the end. Write $M=m^4$. The unused
fraction $\delta=1-MB/V$ is at most $8b/n$. On T use $m=N/b$,
$M=m^4$, $\delta=0$, and volume $V_T$. On **every** configuration
of positive gauge weight,
$$
 \left|\log C_X-\sum_{a=1}^M\log C_b(U|_a)\right|
 \le C V\left(\beta^{-11}+\ell\left(\frac{k+1}b+\delta\right)\right)
 \le C V\beta^{-6}.
 \tag{4}
$$
Use $V_T$ in place of $V$ for T. Indeed the Wilson gap applies on
the torus and changing the sign to $P_k$ there costs at most
$6V\beta^{-12}/u$ by the $1/u$-Lipschitz clipped log and min–max.
Compare the polynomial to the direct sum of the open versions with
an identity on the remainder. The rows at distance greater than
$2k+1$ from the walls agree exactly by hop length. Every spin seam
and each central correction lies on the cuts. A change of rank $R$
changes each singular count by at most $R$ by min–max restricted to
the kernel of the change. Integrating the count against $dt/t$ on
$[u,1]$ gives the remaining cost. All singular values are at most one.

## 3. Matching the boxes in the reverse direction

Dropping all crossing and unused face weights in (4) gives the upper
bound $M\log I_q+C_q V\beta^{-6}$ on the log integral. The term
$|\delta i_q|$ is negligible. On T one has also
$$
                 |i_q-(g+c(q))|\le C_q\beta^{-6}.
 \tag{5}
$$
To see the other direction, group the at most $C b^3$ internal links
on the boundary of one box by their values in a cover by closed
balls of radius $\beta^{-2}$. One needs at most $\exp(C b^3\ell)$
joint boundary labels, by the smooth positive density on the
three-sphere or a packing by disjoint half-radius balls.
Use a label of largest $C_b^q d\mu_b$ mass. Each box is drawn
independently from this same restriction, reflected according to
the parity of its four box indices. Thus for each neighboring pair
the two corresponding tangential links of a crossing face differ
by at most $2\beta^{-2}$, also at the cyclic join because $m$ is even.
The tangential orientations agree since the neighbor parity changes
only in the crossing direction. Require every connecting link to lie
within $\beta^{-2}$ of identity. Faces crossing two cuts then contain
only connecting links. Every added face has chord at most
$4\beta^{-2}$ and positive weight. This argument never displaces
an internal face near the edge of its support.

The restrictions, including connecting Haar balls, cost in total
at most $C V_T\ell/b$ in negative log. The crossing scalar loss is
at most $C V_T\beta^{-3}/b$. Equation (4) holds on the resulting
domain. Reflection preserves the internal integrals, so this proves
(5), including negative $q$. Combining with the upper bound on
side $n$ proves (2). Neither this comparison nor its version below
reflects an interacting fermion measure.

## 4. Matching inside a small framed region

Let $r$ be the largest power of three at most $\sqrt\beta/\ell^4$.
On the T torus take the event $\mathcal G$ of Corner §1 in all
closed cubes of $r$ bonds. Namely all rectangle chords in a cube
are at most $\ell\sqrt{\text{area}/\beta}$ and the straight products
between neighboring coarse corners have chord to one at most
$1/1000$. The prescribed powers and the factor 32 ensure the
divisibilities there, including $18r\mid N$. The source gives
$$
                   \mathbb P_{g,T}(\mathcal G)\ge e^{-C V_T\rho}.
 \tag{6}
$$
Only the T lattice is used in (6).

In the open $b$-box take the closed event $G_b$ that these same
bounds hold for internal rectangles in each piece of an $r$-cube
and for internal coarse edges. Anchor the grid at the lowest vertex.
Since $r\mid b$, $\mathcal G$ implies $G_b$ on every box.
For $J_q=\int_{G_b} C_b^q\,d\mu_b$, the upper comparison before (5)
applied to this restricted integral and (6) give
$$
 B^{-1}\log J_0\ge g-C\rho,\qquad
 B^{-1}\log J_1\ge g-c(-1)-C\rho .
 \tag{7}
$$
For the second bound use
$\mathbb E_{g,T}[\mathbf1_{\mathcal G} C_T]\ge
 \mathbb P_{g,T}(\mathcal G)^2/\mathbb E_{g,T} C_T^{-1}$
before dropping faces. This avoids any assertion of typicality under
the sea law.

Here are details of the frame on $G_b$, since the last $r$-cube
has lost its last slice of vertices. Use the construction of Corner §2
with dyadic final side $d$ the largest power of two no larger than $r$.
Take a common random grid offset uniform modulo $d$ per axis and all
its dyadic reductions. From each $x$ go to its lower dyadic anchors
of sides $2,4,\ldots,d$, clamping each coordinate to $[0,b-1]$.
Next go to the lower $r$-corner of the final clamped anchor.
Between successive points take coordinate-order runs. All paths stay
inside the box and have length at most $Cr$. Take $v_x$ to be the
average transport from the final corner back to $x$ in the stated
link convention.

A rectangle of sides at most $Cr$ in the box has chord at most
$C'\ell\sqrt{\text{area}/\beta}$, by cutting at coarse walls and
adding the chords. Between two paths at one site the terminal
corners differ by at most one coarse step per axis. Join them by
internal edges of the coarse grid. Sort the runs in the resulting
closed path by coordinate, interchanging at most $C\ell^2$ pairs.
Each interchange stays inside the rectangular box since it replaces
two adjacent perpendicular sides by the opposite two. Combining
collinear runs or canceling inverse runs uses no plaquette. The total
discrepancy of the original transports is at most
$4/1000+C\ell^3 r/\sqrt\beta<1/4$. Hence $|v_x|\ge3/4$.

For two neighbors couple the offsets. The probability of a first
meeting at dyadic side $j$ is at most $2/j$, since at side $j/2$
the two underlying anchors must have differed. Equality after
clamping persists here as the unclamped lower anchors only move
downward. On this event the two prefixes closed by their connecting
edge use runs of total length $O(j)$, so cost at most
$C\ell^3 j/\sqrt\beta$. With probability at most $1/d$ there is
no meeting, costing at most two. Thus $h_x=v_x/|v_x|$ satisfies
the first estimate of (3) on internal links. Telescoping the
unit-quaternion products gives maximum-norm Lipschitz constant
$Cr$ between any two fields in the event, followed by a constant
for normalization away from zero. The derivative bound follows
on the open set where all $|v_x|>2/3$. These estimates depend on
$r$, independent of the much larger side $b$.

Now use the same reflections on the $m^4$ boxes in side $n$.
Use the pulled-back frame of the prototype orientation in each
reflected copy. At unused sites take $h_x=1$. Apply the boundary
label cover to **framed** tangential links of $G_b$ and require a
common label across the copies. Take the union of these matching
domains over labels. On every remaining edge, crossing or unused,
require $|1-h_x^{-1} U_e h_y|\le\beta^{-2}$. Conditional on all
box variables these balls have independent constant Haar masses.
The resulting compact union is $\mathcal U$. It has a single formula
for the frames independent of the label. To bound its mass below
for each of $q=0,1$, use a largest label under the corresponding
$J_q$. The two largest labels may differ.

The former crossing estimate applies within the packing, now in
framed coordinates. Every face meeting the unused region has chord
at most $C\ell^4/\sqrt\beta$ and hence a positive weight at log cost
at most $C\ell^8$ per face. There are at most $C V(\delta+1/n)$
such faces. The log cost of all additional link balls and the
boundary labels is at most $C V(\delta+1/b)\ell$. Equations
(4) and (7), and $|g|+|c(-1)|\le C\ell$ by the same link-ball
bound and clipping, give (3). In particular there is no requirement
that either a large ternary power or a large power of two divide $n$.

## 5. The signed moment cost

For fixed $q\in\mathbb R$, the cited Thermal estimates at $m=0$
give, with $p_{\mathrm f,T}$ the free thermal vacuum Pfaffian,
$$
 c(q)=q\left(V_T^{-1}\log p_{\mathrm f,T}+
                 \frac{a(0)}{\beta}\right)+O_q(s_*),\qquad
 s_*=\ell^K\beta^{-9/5}.
 \tag{8}
$$
Here and below increase $K$ to a fixed sufficiently large exponent
for the logarithms of Thermal. It can differ from the polynomial
degree constant in §2. In particular $0\le\Delta\le C s_*$.

For clarity, the negative moment follows from the **two-sided**
estimate preceding the vacuum argument there. Write
$F=\log(C_T/p_{\mathrm f,T})$. On the event $\mathcal B$ of Thermal §1
one has $|F-\widehat W|\le C V_T s_*$. The estimate (3) there
bounds the log moment of $\exp(q\widehat W)$ by
$qV_Ta(0)/\beta$ with additive error $C_q V_T s_*$ for every
fixed signed $q$. On $\mathcal B^c$ that proof gives
$\mathbb P_{g,T}(\mathcal B^c)\le\exp(-V_T\ell^4/\beta)$,
and the absolute bounds on $F$ and $\widehat W$ by
$C[(1+E_{\rm tot})\ell^2+V_T\beta^{-4}]$.
The gauge energy bound there allows either absolute exponent at
$2|q|$ with log moment at most $C_q V_T\ell^2/\beta$. Cauchy–Schwarz
therefore makes the missing part at most $\exp(-V_T\ell^4/(3\beta))$
for large $\beta$. This is negligible even relative to
$\exp(-C_q V_T/\beta)$ and proves (8). No negative moment of the
unclipped massless determinant is taken.

One may replace $V_T^{-1}\log p_{\mathrm f,T}$ in (8) by the same
infinite-grid density for all sides at an additional cost $O(1/N)$.
Indeed in each free momentum cell at distance at least $C/N$ from
zero, the log of the singular value has gradient bounded by
$C/|p|$ by the free symbol and its unique linear singular-value zero.
The cell differences therefore sum in normalized units to $O(1/N)$
by integration in dimension four. The remaining bounded number of
cells cost $O(N^{-4}\log N)$ since the thermal mesh misses zero by
at least $\pi/N$. This refinement is unnecessary in a ratio at the
same side.

Equations (1)–(7) keep the exact finite $c(\pm1)$ if (8) is set aside.
All estimates concern ordinary positive gauge integrals. They do
not postulate reflection positivity of the full fermion theory.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
