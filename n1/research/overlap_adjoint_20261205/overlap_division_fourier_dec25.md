# Total variation on long straight products with the occupied vector retained

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [conditional (1)–(3)](overlap_division_conditional_dec25.md),
blob **4d84092270ce5f5e2ca81398c493a138155552e5**,
and [spectators (1)–(3)](overlap_division_spectators_dec25.md)
through **e1f61508b4fccf699f9661eb1263203283d2b99e**.
The following estimate is in norm even for arbitrary
bounded readings of the products. It includes the
actual conditional first gauge kernel at its fitted
stiffness.

## 1. Geometry and statement

Write $y=x_N$, $\beta=\beta_{\rm bare}$ and take
$$
 t=\lfloor(\log_L\log y)/8\rfloor,\qquad
 H=\lceil\sqrt y\rceil,\qquad
 h_*=\lceil y(\log y)^{3/2}\rceil .                                  \tag{1}
$$
We use sufficiently large onsets. In particular
$1\le t\le t(N)$ in [combined (1)](overlap_division_combined_dec25.md).
At each period one can impose, in addition to the
onsets there and after matching (12),
$$
               e^{C_*(1+x_t+w_0)V_t}\le y^{1/100}.                 \tag{2}
$$
Indeed $V_t\le V_0\sqrt{\log y}$ and
$x_t\le x+C_L\log\log y$. Use $C_*$ large
enough for the fixed products of all volume
constants below. The reference and the microscopic
law are unchanged. The choice of increasing $t$
along a subsequence is still available.

Use the vector measure
$$
                  d\rho_t=v_t^{\rm hist}\,d\mu/\mathcal Z
$$
of [retained §1](overlap_division_retained_dec24.md),
with the Hilbert norm on its values. Its total
variation is at most $K_t'$ by retained (4).
Take any oriented straight interval of at least
$h_*$ microscopic bonds and at most one circuit,
and let $W$ be its ordered fundamental product.
Let $D$ be the data of all other bonds, the
auxiliary links and the independent reference
tags of conditional §1. Use only the conditioned
coordinates, excluding quantities recalculated
from the selected bonds. One may in fact include
every bond of the interval except the selected
ones below. Use a subinterval of length $h_*$
to make the selections. For every fixed $A>0$,
with $dg$ probability Haar on $SU(2)$,
$$
 \boxed{\displaystyle
       \big\|(W,D)_*\rho_t-dg\otimes D_*\rho_t\big\|_{\rm TV}
                                   \le C_A K_t'\, y^{-A}.}          \tag{3}
$$
The asterisk denotes image measure. Total variation
uses the full mass of the variation measure. The
constant in $K_t'$ can be fixed before $A$.
For a given $A$ the selection and the onset
can depend on $A$. The assertion also holds at
any $s\le t$ with $t$ replaced by $s$ in the
vector and the price. The proof makes no
probability interpretation of that vector.

We first record the separation used below.
In [moving (2)](overlap_division_moving_dec24.md)
take zero input letters and a **fixed** bound
on the number of derivative and event probes.
Then $10H$ suffices between probes. Indeed
in [bonds §§2–5](overlap_division_bonds_dec24.md)
and moving §3 use $H$ of (1) as the resolvent
cut. The discarded cost, divided by $K_t'$,
is bounded by $e^{-cH+C_A\log(2+y)}$.
This pays all the prescribed powers and event
rates since $S_y^2=\exp(2(\log\log y)^2)$
satisfies $S_y^2/\sqrt y\to0$. The good box
radius $\lceil y^{1/32}\rceil$ is still less
than $H/100$ eventually. In [sites (2)](overlap_division_sites_dec24.md)
the bounded number of groups gives at most
one group per parent up to $L^r<cH$. For
larger $L^r$ use the actual lengths in bonds
§5, $L^{l_j}\le C\lceil y^{1/32}\rceil$.
The extra contribution is at most
$C_A y^{\theta/32}H^{-\lambda}\le1$ after
delay. Thus the constant in sites (2) stays
fixed. These are the only uses of the longer
separation in the derivative and event proof.
In particular the conditional segment argument
now permits gaps of $30H$ between the selected
sets after allowing for its fixed windows.

## 2. Contraction and one derivative in every representation

Write $U_d$ for the irreducible unitary representation
of dimension $d\ge2$ in this proof. On a successful
conditional chart of one bond let $O(v)$ be its
matrix in the required orientation. With the
normalized chart density $p$ and the bar denoting
its mean, one has
$$
 \begin{aligned}
    \|\overline O\|&\le 1-c_L\min(d^2/\beta,1),\\
    \int (O-\overline O)F p
       &=\int\sum_{\substack{1\le j\le3\\\mathrm{chart\ directions}}}
                                  K_j\,\partial_j F\,p,\qquad
    \sup\|K_j\|\le C_L\min(d/\beta,\beta^{-1/2}).                   \tag{4}
 \end{aligned}
$$
For the first line conditional (2) and Taylor's
formula give a fixed minorant by the uniform
group ball of radius $\delta_L/\sqrt\beta$
about the minimizing link. Use the bounded
chart distortion and the interior minimum.
Apply [straight grid §2](overlap_straight_grid_dec22.md),
blob **e9d4e6e78cc72e85cda82244e4c20c289faf3ce4**,
keeping the mean squared weight $(d^2-1)/3$
when $(d-1)\delta_L/\sqrt\beta\le8$.
On its indicated annulus all cosines are
positive and the loss in absolute value of the
normalized character is at least
$c_L(d^2-1)/\beta$. Above that range the
absolute ball mean is at most $1/2$. Translation
and inversion preserve the estimate.

For the second line use the two independent
copies in [passage §1](overlap_division_passage_dec24.md).
The norm of the matrix difference is at most
$\min(C_L d|z|,2)$ for the chart difference $z$.
Indeed a unit group generator has weights
$\mathrm i(d-1-2l)$ for $0\le l\le d-1$ in
these coordinates. The first bound gives
$C_L d/\beta$ by the displayed integral in
passage. For the second replace $|z|^2$ there
by $|z|$. On the middle half of the interpolation
the Gaussian integral is bounded by
$C_L\beta^{3/2}\beta^{-2}$. On each outer
quarter integrate first in the interpolation
parameter at fixed other convex combination.
At distance $r$ from the first combination
the integral is bounded by
$C_L\min(r,1/(\beta r))\le C_L/\sqrt\beta$
with zero at $r=0$. This proves (4) in operator
norm independently of dimension.

Take $b'$ fixed segments of $M=\lceil C_1\beta
\log\beta\rceil$ selected bonds with spacing
$d_L$ as in conditional §3 and gaps $100H$
between segments. Reserve also $p_*$ fixed
additional bonds separated by $100H$ from
one another and all the segments. They fit
in (1) for sufficiently large $y$ since
$\beta\le C y$ and $h_*$ divided by $y\log y$
tends to infinity. The length used is less
than half a period, so periodic distances
satisfy the required separations also across
the seam.

In telescoping the product over the $M$ positions,
the sum of the norms of derivative multipliers,
including the preceding means, is at most
$$
     C_L\frac{\min(d/\beta,\beta^{-1/2})}
                     {\min(d^2/\beta,1)}\le C_L .
$$
Apply conditional §3 with (4) and the separation
of §1. The cost per segment is bounded by
$$
       (1-c_L/\beta)^M+C_L y^{-1/16}
                      +C_L M e^{-c S_y^2}\le y^{-1/32}
$$
after increasing $C_1$ and the onset. This uses
only one derivative or event per segment. In
particular $M$ does not enter the probe count
of §1. For every matrix entry of $U_d(W)$
the vector measure on $D$ obtained by inserting
that entry has variation at most $K_t' y^{-b'/32}$.
Indeed one may test by any measurable row of
norm one on $D$ before applying the estimate.
This is the dual description of variation in
a finite dimensional Hilbert space. It also
works with additional scalar factors of modulus
at most one depending on the reserved bonds
and their complement away from the segments.

## 3. Fourier summation in the variation norm

At each reserved bond use the two complement
requirements of conditional §1 and multiply
by a smooth chart cutoff equal to one through
radius $r_0/2$ and zero from $3r_0/4$ on.
Take their product as multiplier on $\rho_t$,
giving $\rho_t^\circ$. The change on the two
sides of (3) together costs at most
$C_L p_* K_t'e^{-c S_y^2}$ by retained (4).
Indeed failure to equal one still implies the
same flag or first noise alternative after delay.
Use this cost **once in total variation**.
All these cutoffs are fixed at the selected
segment bonds, so §2 holds on $\rho_t^\circ$.

On the chart at a reserved bond the original
conditional gauge density relative to group
Haar has first logarithmic derivatives bounded
by $C_L y$. Use the six faces, smooth positive
collars, bounded predictor derivatives and (1)
of conditional. Affected choice weights are
one on the whole tested chart. Unaffected
factors can be held outside, even if zero.
Distinct reserved bonds enter disjoint factors.
Every matrix entry of $U_d(W)$ as a function
of any one of them has negative Laplacian
eigenvalue $d^2-1$ in the unit three-sphere
metric. In fact the negative sum of squares
of the three left generators is central by
invariance of the metric, and its normalized
trace is three times the mean squared weight
in §2. Left and right translations and
inversion preserve it.

Use this eigenvalue separately on each of the
$p_*$ bonds and integrate by parts once per
bond. No boundary term occurs. The tested
complement remains fixed, and each differentiated
matrix on the product costs at most $d$ in
operator norm. This last bound multiplies for
distinct bonds by the single-use property.
Each derivative transferred to the remaining
integrand can hit the smooth cutoff, the gauge
density or the ket. Use a fixed bound, $C_L y$
or the estimate of §1 on the resulting sublist,
respectively. Integrate the latter against
the original measure, dropping bounded tests
after taking norms. The Fourier entry on $D$
for $\rho_t^\circ$ is thus bounded in variation
by
$$
                K_t' \min\{ y^{-b'/32}, (C_L y/d)^{p_*}\}.          \tag{5}
$$
Only derivatives of the undivided ket are used,
including the motions of its columns in moving
§2. In particular there is no inverse of the
Majorana vacuum at a fixed field.

The constant representation cancels in (3)
for $\rho_t^\circ$. Each dimension $d$ in
Fourier inversion costs at most $d^3$ times
(5), by the factor $d$, the $d^2$ entries and
the bound one on their matrix elements. More
explicitly the inverse series defines a measure
on $SU(2)\times D$ by taking the product of
each coefficient measure with the corresponding
matrix element times Haar. Absolute convergence
in variation follows from (5) for $p_*>4$.
It equals the desired difference by matrix
orthogonality and density of the matrix
coefficients in continuous functions on the
group, tested on every measurable subset of
the data space. At $d\le y^3$ the sum costs
$C K_t' y^{12-b'/32}$, and above that cutoff
it costs $C_{L,p_*}K_t' y^{12-2p_*}$.
Choose $b'>32(A+13)$ and $p_*>A+13$.
Restoring the removed variation proves (3).

## 4. Several products

Take $m$ disjoint sets of bonds carrying such
products, possibly with common endpoints.
In (3) for any one product retain all other
products and the common auxiliary data, by
projection. Telescope, projecting away the
coordinates already replaced and tensoring
with their independent Haar laws. This gives
$$
 \big\|(W_1,\ldots,W_m,D')_*\rho_t
             -dg^{\otimes m}\otimes D'_*\rho_t\big\|_{\rm TV}
                      \le C_A m K_t' y^{-A},                       \tag{6}
$$
where $D'$ excludes the measured intervals
but can retain all auxiliary coordinates as
in §1. No joint separation of the different
lines is required. A product and its reverse
must use the same group variable. For nested
straight edges first subdivide at the relevant
endpoints and use each resulting subinterval
just once if it has the required length.

The observation of [birth (2)](overlap_division_birth_dec25.md)
is a measurable operator on the retained
auxiliary data of (6). Thus at the indicated
physical radii the cost for applying it in
(6) is at most $e^{CV_t}$. To see this take
the density of the vector difference with
respect to its variation measure. The sum of
the norms of the coefficient evaluations with
their radii is bounded pointwise by birth (2)
times the norm of this density. No sum of
separate suprema over all histories is needed.
The identity also permits the fixed complete-line
row of retained (2). Its value is exactly
$\|v_t^{\rm hist}\|$ at every history by
retained (1) on the empty list and nonnegativity.
With (2) either cost together with $K_t'$ is
at most $y^{1/100}$ after the stated choice
of constant. Products shorter than $h_*$
and paths sharing unaccounted microscopic
bonds are outside (6).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
