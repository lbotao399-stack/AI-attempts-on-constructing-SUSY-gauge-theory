# The entire physical mean series at one vanishing physical bare mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. [C14.1, §§2–3](../../milestones/spectral_sources_1_11.md).
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the unrestricted vacuum estimate (1)](overlap_folded_vacuum_dec24.md)
at **8677082ed82d1ae3e0e450a54f5ed41cae152895**.
The following earlier inputs are on main
**d703f1ed914352781f21ef6657534533da415794**.

| Input | Blob |
|---|---|
| [Positive descent (1)](overlap_thermal_probe_descent_dec24.md) | 8c0feeb4815a0afa761d90863f6aa5916f72fa08 |
| [Positive test (1),(3)](overlap_thermal_probe_positive_dec24.md) | 2d6cd1fbc6169a77f8a8273537ee0df57f116613 |
| [Columns (1)–(2)](overlap_thermal_probe_rows_dec24.md) | 521d1362c67cdde2541067c95d368d1cf3b06475 |
| [Exponent and mixed error (1),(4)](overlap_thermal_probe_series_dec24.md) | 7e962b7a8a9e631dfca1c35b21cd3c7dbed09f3e |
| [Gauge law (2)](overlap_thermal_rows_gauge_dec23.md) | 2decb415dbfb49fcade8038dcfcde7b4dcac35b5 |

## 1. Geometry and test family

Keep the [thermal sequence and paths §2](overlap_thermal_rows_target_dec23.md),
with $b=3^j$, $a=1/(32b)$, and physical side $d=1$ or
$d=3^{\lfloor\log_3(1+\log(1+j))\rfloor}$. Thus
$$
       N=32bd,\quad V=N^4,\quad
       \beta=\frac4{g^2}=\frac3{\pi^2}\log(1/a)+
                      \xi e^{-(32b^2)^8},\quad
       \ell=1+\log\beta,\qquad a/\sqrt\ell\le m\le a ,
$$
with the allowed fixed $\xi$ of that prescription. At $m=a/\sqrt\ell$
both $m$ and $m/a$ tend to zero. There is one mass in the action,
equation row, contact correction, covariance and denominator.
Use the exact positive single-Majorana orientation, original
smooth gauge density and the temporal spin sign of vacuum (1).
Both chiralities are included. The bounds use $j$ sufficiently
large and are uniform on this interval of masses. One can fix
$0<b_0<\pi^2/3<B$ so that $e^{-B\beta}\le m\le e^{-b_0\beta}$
throughout. In particular $\beta/\log N$ stays in a compact
positive interval and no long cylinder is required.

Use a fixed compact physical box, taking the periodic version
with the spin signs on the fixed torus. Choose any finite set
of nested fixed cell widths of the descending grid with one
common lower-corner convention. In physical units these are
$3^l/32$ for fixed integers $l$ for which the cells tile the
torus. On the growing sequence every fixed $l$ is eventually
allowed. Every tag chooses its own width and one of three
transports $R_{i,x}$ from a fine site $x$ back to that corner
in the adjoint with the indicated spin signs. Outward the
choices in cell offsets $(x_1,x_2,x_3,t)$ are:

* the actual ternary mean, reading places in descending order,
  at each place taking the four digits times the place in
  increasing axis order,
* four runs in directions $1,2,3,4$ with the given offsets,
* six runs in directions $2,3,1,4,1,4$ with lengths
  $x_2,x_3,(x_1-P)_+,(t-P)_+,\min(x_1,P),\min(t,P)$,
  where $P=\lceil\beta^{14}\rceil$.

These are fine rows before independent blocking noise.
At width $b'$ in lattice units the first choice has the
original [mean weight $(b')^{-2}$](uv20_exact_blocking.md).
For data constant on a cell, the ordinary and corrected
equation rows below therefore give the ordinary terminal
mean and its dual-dilated equation times $(ab')^{5/2}$
and $(ab')^{3/2}$, respectively, as in
[the frame calculation §1](overlap_thermal_rows_frames_dec23.md).

Take arbitrary deterministic complex arrays $f_i(ax)$ supported
in the box, initially of supremum norm at most one. Set
$v_i(x)=a^2 R_{i,x}^T f_i(ax)$. The counting norm is bounded
by a box constant. Stack the rows $a^{-1/2}v_i^T$ of equation
tags into $F$. With left equation sources $\xi_i$ and gluino
$\lambda$ the rows and subtraction are
$$
 a^{-1/2}v_i^T D_m\lambda,\qquad a^{1/2}v_j^T\lambda,\qquad
                   \exp(-\xi^T F D_m C^{-1}F^T\xi/2).
$$
Thus the site powers are $a^{3/2},a^{5/2}$. Use the original
order, with equation tags first. Write $H$ for the conditional
source polynomial with vacuum coefficient one, distinct here
from the Wilson kernel. By [square completion](physical_gluino_equation_contacts.md)
its three upper exponent blocks are
$$
         0,\qquad M_{ij}=v_i^T C^{-1}v_j,\qquad
                 a v_i^T D_m^{-1} C^{-1}v_j .                      \tag{1}
$$
The source exponent uses each upper pair once. The passage
to field order at degree $n$ costs $(-1)^{n(n-1)/2}$.
The undivided coefficients are $p_m$ times those of $H$,
also on every field with a massless kernel. We integrate
against $\mathbb P_m$ of vacuum (1), equivalently integrating
the undivided coefficients against the original gauge law
before division by $Z_m$. Write $H_{\rm mix}$ for the same
polynomial with the ordinary block set to zero.

## 2. The positive reading on the actual descending mean

Take $\epsilon=1/10^8$, $t=m/\sqrt{1-m^2}$ and
$B_t=t^2/(D^\dagger D+t^2)$. Vacuum (1) gives
$$
               V^{-1}\mathbb E_m\operatorname{Tr}B_t
                                \le C\beta^{-4-2\epsilon}          \tag{2}
$$
after absorbing the logarithms. Let $u$ be the least ternary
power at least $\beta^{1+\epsilon/4}$. It eventually exceeds
$4L$ with $L=\lceil\beta\ell^2\rceil$. For a single cell of
width $b'$ let $\mathcal X_{b'}(t)$ denote the maximal expected
$B_t$ reading of its column $(b')^{-2}R_x^T f(x)$ over
unit-bounded deterministic arrays as in positive test (1).
At $u$ each column has norm at most one. Positivity bounds
the reading by the whole trace on the cell even though the
column depends on the links. Signed translation gives
$$
           \mathcal X_u(t)\le \frac{u^4}V
                   \mathbb E_m\operatorname{Tr}B_t
                              \le C\beta^{-\epsilon}.
$$
For every selected fixed physical width $ab'$ one has eventually
$u\le b'\le N/32$, with $b'/u$ a power of three.
For $d=1$ the tiling condition requires $l\le0$.
For expanding $d$ the upper bound follows from $d\to\infty$
at fixed $l$. Hence positive descent (1) gives
$$
         \mathcal X_{b'}(t)
           \le C\left(\beta^{-\epsilon}+\sqrt{L/u}+\beta^{-1/5}\right)
           \le C'\ell\beta^{-\epsilon/8}.                           \tag{3}
$$
This applies to each width directly. The inequality needs
neither a common optimizing array nor a bound on a fieldwise
optimizer in a large cell.

Write $G=mD_m^{-1}$. Then $G^\dagger G=B_t$ by normality and
the overlap circle. Split each tree column over the bounded
number of meeting cells. Its restriction is $(ab')^2$ times a
test in (3), including after charge rotation, which commutes
with the color transports. Cauchy–Schwarz on the finite sum
of vectors and (3) give the following bound. For four and
six runs use columns (2) instead. Their proof uses the
number of meeting cells, fixed positive physical widths,
the final time runs, $P,L$ smaller than all these lattice
widths and $b'\le N/32$. These conditions continue to hold
for positive $l$ on the expanding sequence: the fraction
of initial layers removed in the transverse estimate is
bounded by $C L/b'$ and every remaining final time run
contains $L$ bonds. We get
$$
       \mathbb E_m\|G C^{-1}v_i\|^2\le C\ell\beta^{-\epsilon/8}.
                                                                    \tag{4}
$$

In fact for any partition of the singular values of $D$ with
spectral projections $\Pi_\rho$ of $|D|$ this implies
$$
 \begin{aligned}
 \sum_{\rho\ {\rm spectral\ parts}}
      |a v_i^T\Pi_\rho D_m^{-1}C^{-1}v_j|
 &\le (a/m)\|v_i\|\,\|G C^{-1}v_j\|,\\
 \mathbb E_m\sum_{\rho\ {\rm spectral\ parts}}
      |a v_i^T\Pi_\rho D_m^{-1}C^{-1}v_j|
 &\le C(a/m)\sqrt\ell\,\beta^{-\epsilon/16}.                         \tag{5}
 \end{aligned}
$$
Use orthogonality on $\bar v_i$ and $G C^{-1}v_j$ before
expectation. The projections include full degenerate slots
and the kernel. The pointwise bound on the sum is $C a/m$.
In particular a four-ordinary coefficient has three products
of ordinary pairs. The absolute first moment after expanding
both pairs over the spectral parts is at most
$C(a/m)^2\sqrt\ell\,\beta^{-\epsilon/16}$ by applying the
second bound to one pair and the pointwise bound to the other.
For four kernel slots the vacuum factor $m^2$ can cancel
both inverse mass powers. This term was included before
taking the expectation in (5).

## 3. Joint variation on a terminal graph and the full tail

Let $r_i\ge0$ be the exterior radii and require
$\sum_{i\ {\rm tags}}r_i\|f_i\|_\infty\le R$ in each of the
two lists for any fixed finite $R$. Rescale to unit-bounded
data and transfer the norms to the radii, omitting zero
columns. Write $\|\cdot\|_r$ for the sum of the moduli of
ordered coefficients times their product radii, with variation
mass in place of modulus for coefficient measures. In this
norm the exponential series with all ordinary pairs in (1)
has
$$
 \boxed{\displaystyle
  \mathbb E_m\|H-H_{\rm mix}\|_r
     \le C_R (a/m)\sqrt\ell\,\beta^{-\epsilon/16}
                              e^{C_R(1+a/m)}
     \le C'_R\beta^{-\epsilon/32}.}                                \tag{6}
$$
Indeed the sum of pair weights is bounded by $2R^2$.
Use (5) on one ordinary factor and its pointwise bound on
the others in the exponential difference, using $C$ for
the mixed factors. Summing the possible positions of the
chosen factor gives the exponential on the right. This
proof even permits absolute summation over independent
spectral parts on all ordinary factors in this expansion.
The last inequality uses $a/m\le\sqrt\ell$ and
$\log\beta=\ell-1$. The bound holds before any cancellation
in the gauge average. It treats every larger ordinary
surplus, including arbitrary coincidences.

Use any fixed finite list of terminal gauge observations,
adjoining the mixed connectors. Subdivide the straight
grid edges at all endpoints and intersections and let $W$
be the resulting array of distinct fundamental products.
Retain the spin signs for the transports. For each mixed
pair use the following connector from the second to the
first frame on each common fine cell $X$ of the physical
partition:

| Paths | $G_{ij}(W;X)$ |
|---|---|
| Two descending means | The upper tree from smaller corner to larger corner or its reverse in the specified orientation |
| Two four-run paths | Straight direction 1 if the two corners agree in directions 2,3,4, zero otherwise |
| Two six-run paths | Straight direction 2 if the corners agree in directions 3,1,4, zero otherwise |
| Distinct types | Zero |

For the same type and coincident corners this is identity.
Use the same link variable for each repeated edge, its inverse
for a reversal and its ordered factors under subdivision.
With $dg$ product probability Haar on the distinct edges
let $H^*(W)$ be the mixed exponential made with
$$
    M^*_{ij}(W)=a^4\sum_{\substack{X\ {\rm common\ cells}\\
                                      x\in X\ {\rm sites}}}
                 f_i(ax)^T G_{ij}(W;X) C^{-1} f_j(ax).
$$
For definiteness the graph and lifts use the fixed physical
refining grids, as in [frames §§1–3](overlap_thermal_rows_frames_dec23.md).
All fixed terminal products are functions of such an array.
With $\nu$ the actual coefficient measures on $W$,
$$
 \boxed{\displaystyle
    \|\nu-H^*(g)\,dg\|_r\le C_R\beta^{-\epsilon/32},\qquad
    \sum_{\substack{S\ {\rm ordered\ tag\ subsets}\\ |S|\ge n}}
           \|\nu_S\|_{\rm TV}\prod_{i\in S}r_i
                                    \le C_{2R}2^{-n}.}             \tag{7}
$$
Here $\|\cdot\|_{\rm TV}$ denotes total variation mass.
First push (6) to the graph. For the mixed difference use
the cited mixed error (4), with no quadrature on bounded
arrays. The discarded layers have volume at most $C aP$
and the exceptional first spatial coordinate for the tree
has fraction at most $C/P$. For the larger fixed widths as
well, there are a bounded number of corners, distinct corner
coordinates differ by a fixed positive physical length,
and each tree has $O(1+j)$ runs. Thus the coincidence cost
$C a(1+j)$ and the count of $O(\ell)$ lines in a passage
in frames §§2–3 are unchanged. The expected norm difference
of the mixed exponentials is bounded by
$$
                 C_R\left(aP+1/P+\ell^{21}\beta^{-1/16}\right)^{1/2}.
$$
Finally apply gauge law (2) to the fixed array for the
comparison alone, at cost $C_R\ell^{20}\beta^{-1/16}$, since
its weighted norm is bounded by $e^{C R^2}$. Every distinct
nonempty terminal subedge has fixed positive physical length,
so eventually contains the required $L+2$ bonds. Projection
to any requested functions of the graph cannot increase
variation. This proves the first bound. Apply it also at
doubled radii and use the comparison norm bound there to
obtain the second. Finite exhaustion gives both assertions
on countable summable lists. For replacement of $M^*$ by
physical integrals assume additionally
$\sum_{i\ {\rm tags}}r_i\operatorname{Lip}_{\rm cell}(f_i)\le R$
in each original list, with the maximum of the within-cell
Lipschitz constants. The oscillation on each fine grid cube
costs at most $2a$ times the Lipschitz constant. Apply the
product bound to the two profiles and sum with the pair
radii, giving an additional $C_R a$ by quadrature.
A supremum bound alone permits the profiles
$1-\cos(2\pi X_1/a)$ vanishing on the grid and with positive
integral on a fixed cell, where $X_1$ is the first physical
coordinate. For arbitrary bounded arrays the statement uses
the discrete mixed sums themselves.

These estimates concern C14.1. They do not include independent
blocking noise, establish critical mass calibration, pass
the full surplus to $m=0$ at fixed cutoff, or establish an
interacting continuum limit. At zero, the undivided balanced
identity continues as in frames §4. The vacuum trace in (2)
alone does not estimate the zero-mass saturated polynomial.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
