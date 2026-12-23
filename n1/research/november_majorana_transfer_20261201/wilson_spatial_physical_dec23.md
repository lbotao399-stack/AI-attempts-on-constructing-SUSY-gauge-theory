# Physical source tests with the raw clover and both Majorana tags

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
and C18 at D02–D04 and E10. Li Botao, operator. OpenAI Codex
GPT-6 /root, 23 December UTC. [Base](wilson_spatial_sum_target_dec23.md).
Use [the series (1)–(4)](wilson_spatial_series_dec23.md).

## 1. The physical powers and the subtraction

Use $a=(36b)^{-1}$, $b=3^j$, $N=36b^2$, $\beta=4/g^2=4\log N$
and $|m|\le1/2592$. The physical and auxiliary spin signs
are those of [displacements §1](wilson_spatial_half_dec23.md).
On the cube or cylinder take $k$ equations, $l$ gluinos and
$q$ clovers summed against a joint smooth test $\Phi$, in
this order, with the exact factors of
[raw hierarchy (2)](wilson_raw_hierarchy_dec22.md),
$$
 a^{3/2}D_W(m)\lambda,\qquad
 a^{5/2}\lambda,\qquad (a^2/g)F_{0i}.
$$
Use the physical adjoint transports of series §1 with their
original spin signs on odd rows. The spatial forests for
the clovers are common at each time. Both odd tags use
the same assignment of paths at each site, which may differ
from that of the clovers. Include any fixed number of
bounded invariant multiplications of spatial links, each
of norm at most one. Require only polynomially many possible
root locations and support for each argument in a fixed
physical box $[-R,R]^4$, on its centered lift away from
the seam. The common initial time and all marked slices
fit in $M\le C_R/a$ including the extra end slices. Relative
to the cylinder the two allowed electric axes are transverse
to $x$. In particular all $b^4$ sites of a cell of physical
side $1/36$ are available in either domain.

Let $\mathcal I(\Phi)$ denote the reading normalized by $Z_1$
with the equation–equation subtraction of
[ordered contacts (3)](wilson_critical_products_dec21.md)
and no other subtractions. Let $\mathcal T(\Phi)$ be the
maximum sup norm after applying $(1-\Delta)^4$ to any subset
of the arguments, with the physical Laplacian in each.
Then, with fixed component and unit row tests,
$$
              |\mathcal I(\Phi)|
                 \le C_{R,k,l,q,A}\mathcal T(\Phi).                 \tag{1}
$$
Constants include the fixed polynomial bound and time
margin in (1) of the series. In particular they are uniform
over the entire mass search on the cylinders, and over
the long lengths in [cylinder (1)](wilson_cylinder_transport_dec22.md).

Indeed if $k>l$ or $l-k$ is odd the reading vanishes.
Otherwise the equation identity pairs the $k$ rows to
distinct ordinary partners. For the increasing partner
positions $j_1<\cdots<j_k$ and their assignment permutation
$\pi$, the sign in the prescribed order is
$$
       (-1)^{k(k-1)/2+\sum_{i\ {\rm ordered\ partners}}(j_i-i)}
                  \operatorname{sgn}(\pi).
$$
Each pair gives $a^4 C^{-1}$ on spin with the on-site
inverse color metric, because the common adjoint transports
cancel. The whole complementary source polynomial remains,
including at a singular Wilson operator. No clover-position
constraint is imposed.

First take a product of unit bounded position tests. For a
single mixed contact the total cost is at most $a^4(2R/a+2)^4$.
Each free gluino summed on a single time has row norm at
most $a^{5/2}(2R/a+2)^{3/2}\le C_R a$ by unitarity. Its
site transformation types have at most one root adjoint.
Summing the bound over at most $2R/a+2$ times costs $C_R$.
For each clover the series counting norm is at most
$a^2(2R/a+2)^2\le C_R$. Use series (2), summing at most
$l!/(l-k)!$ assignments. This proves the product estimate
also at coincident insertions.

Periodize with a fixed margin about the support. Integrating
by parts in every position bounds the absolute Fourier sum
by $\mathcal T(\Phi)$ times a fixed constant per argument,
since the sum over four-dimensional integer modes of
$(1+c_R|\nu|^2)^{-4}$ converges for $c_R>0$. Restrict each
mode to its box. This gives (1) without differentiating
any path, row or sharp cell indicator. One may include
bounded deterministic weights on individual arguments,
with the product of their sup norms. The same proof gives
commuting generating coefficients by division by the usual
multiplicity factorials.

## 2. All six planes together on the upper side of the cube

There is a stronger statement on the cube in the **closed**
mass range
$$
       -\alpha_*g^2+(C_*+1)g^{2+4/29}\le m\le 1/2592 ,              \tag{2}
$$
with the coefficients of [the signed law (1)](wilson_orbit_signed_dec22.md).
For every clover label use any oriented coordinate plane
$\mu,\nu$. Start its path in the $\mu$ direction to the
insertion's $\mu$ coordinate, then move in a forest on
that transverse slice. One may choose the two legs in the
opposite order of axes by using $F_{\nu\mu}=-F_{\mu\nu}$
and taking $\nu$ first. Forests, roots and the choice of
first axis may be different for **every label**. Keep
the interval and support bounds in §1 for each choice.
Use arbitrary unitary paths on the odd rows with matching
paths on a mixed contact. In (1) allow any additional
measurable scalar of all links of modulus at most one.

For $p=l-k\ge0$ even, with $d=g^{2+4/29}$, in fact
$$
       \boxed{\displaystyle |\mathcal I(\Phi)|
          \le C_{R,k,l,q}(a/d)^{p/2}\mathcal T(\Phi).}             \tag{3}
$$
The same bound holds in the integral of the absolute value
after the complete positions and Berezin integrations at
fixed gauge field, with division by $Z_1$ only outside.
The assertion includes the absolute joint gauge moments
when $p=0$. In particular all $p>0$ coefficients in this
family vanish. Neither (2) nor the existence of these
limits selects an admissible Ward mass.

### Gauge moments

Consider first an even power of a single real unit counting
profile and no fermion tags. If the first axis is physical
time, series (2) applies directly with $A=2$. For a spatial
first axis use that axis for transfer. The positive trace
now has the extra antiperiodic sign there and still has
the original antiperiodic time among its transverse signs.
To recover the physical integral put the fermion parity
of norm one at the exterior seam. In the auxiliary norm
trace there is no parity, and its full absolute Pfaffian
integral is at most $2Z_2$ by [signed (2)](wilson_orbit_signed_dec22.md)
for $m\le0$ and by nonnegativity for $m\ge0$. The spatial
lift on this transfer has the same bound since a signed
shift is unitary and the positive spatial lower bound
$1+m$ is unchanged. More explicitly the terms of a
transverse bond in the lift carry a fixed real spin sign,
so its square-zero perturbation and inverse convolution
use either of two bounded lists. This is the same proper
rotation and parity prescription as in
[reflection §2](wilson_holonomy_reflection_dec20.md).
The resulting extra factor $Z_2/Z_1$ is at most two by
[the window (3)](wilson_orbit_window_dec22.md). A reversal
of the clover orientation only changes its sign.

For every such profile the supremum of the scalar is at
most $C N^2\sqrt\beta$ by Cauchy–Schwarz on the cube. Write
$p_1$ for its physical vacuum Pfaffian with divisor. Since
$$
       \frac1{Z_1}\int(|p_1|-p_1)\,d\mu_{\rm g}
                   \le C_D N^{-D}\quad\text{for every fixed }D
$$
by the same signed bound, each even moment is uniformly
bounded also for $|p_1|$. Use Hölder in this positive
measure, increasing to even orders and splitting real
and imaginary parts. This gives absolute joint gauge bounds
for any fixed product of the indicated profiles, irrespective
of their different planes and paths.

### Unpaired gluinos

For completeness the minor bound used with those moments
can be taken with an integrable excess over the absolute
vacuum. Write $P_m$ for the entire ordered polynomial on
a row matrix $F$ and $\|P_m\|_t^2$ for the sum of squared
coefficient moduli weighted by $t$ per tag. With $s_i(F)$
its singular values let
$$
   W_m=\sup_{F,\,t\ge0}\frac{\|P_m\|_t}
          {\prod_{i\ {\rm singular\ values}}
                     (1+16t^2s_i(F)^4/d^2)^{1/4}} .
$$
Then
$$
    W_m\ge |p_1|,\qquad
    Z_1^{-1}\int(W_m-|p_1|)\,d\mu_{\rm g}\le C_D N^{-D}.            \tag{4}
$$
The supremum is measurable by continuity at each fixed
row count and separability. The first fact uses $t=0$.
On the negative interval including zero, the first line
of [signed (3)](wilson_orbit_signed_dec22.md) gives the
second since $m+h_0\ge d$ there and
$\int|p_1|\,d\mu_{\rm g}\ge Z_1$. For $m\ge d$ the real
part of $D_W$ is at least $d$ and the unshifted determinant
estimate in [transport §3](../transport_bounds_20261216/wilson/README.md)
with inverse norm $1/d$ gives $W_m=|p_1|$ pointwise.

Here are details on $0<m<d$. Use signed §§2–4 with their
same boxes, $h_0=(\alpha_*-C_*g^{4/29})g^2$, $\epsilon=g^{4/29}$
and **zero** tilt. The only required bound on the scalar
perturbation in [moving exclusion §2](wilson_moving_exclusion_dec15.md)
is $|m|\le h_0-3d/4$, valid since $h_0/d\to\infty$.
Thus for each failed-box set $S$ the operator with $h_0$
added on its sites has inverse norm at most $4/d$ and
the same local trace bound $C\epsilon^{-2}$ per site.
Its oriented Pfaffian $p_{1,S}$ is positive directly by
the strictly positive real part. Hence the box comparison
[signed (8)](wilson_orbit_signed_dec22.md) holds unchanged.
For the determinant split in transport (7) use the same
$H=K+g^2 1$ there, with $K=\operatorname{Re}D_W(0)$.
The second resolvent identity of transport (6) gives
$\|H^{1/2}(D_W(m)+h_0P_S)^{-1}H^{1/2}\|\le Cg^2/d$
because the change from $D_W(0)+h_0P_S+g^2 1$ is
$(m-g^2)1$ of norm at most $g^2$. The trace cost for
shift removal in transport §3 is at most
$C g\epsilon^{-1} n_S$ with $n_S$ the site count of $S$.
In that exterior estimate replace $2/(b+d)$ by $4/d$
for this zero tilt. The one-divisor argument then bounds
$W_m$ by $e^{C g\epsilon^{-1} n_S}p_{1,S}$ on the
corresponding failure event, also at singular fields.
On $S=\varnothing$ the bound is just $|p_1|$. Summing
the nonempty events by signed (8) proves (4).

For each product test after the mixed contacts, the $p$
remaining full four-dimensional rows have individual norm
at most $a^{5/2}(2R/a+2)^2\le C_R\sqrt a$, regardless of
their paths. Use $t=d/a$ and the bound on the row matrix
by its Hilbert–Schmidt norm. The degree $p$ coefficient
has modulus at most $C_{p,R}(a/d)^{p/2}W_m$. For its
product with the clovers, use the absolute gauge moments
just proved against $|p_1|$, and the polynomial pointwise
bounds against the excess (4). Summing the Fourier tests
and assignments proves (3).

## 3. One sequence for these source families

For any sequence of allowed masses and lengths, fix a
countable collection of the permitted choices at each
cutoff, including the empty reading, conjugates and ordered
sublists, subject to the joint forest restrictions of the
domain in use. For instance the cube in (2) can use all six
planes in one list. At each order and support box take a
countable dense set of smooth tests in the smooth topology
with fixed support. By (1) a diagonal subsequence gives
limits on all these sets. Uniform continuity in $\mathcal T$
extends these to distributions in the original positions
including their diagonals. The same bounds on differences
give independence of the chosen approximants. Normalization,
multilinearity, graded permutations, conjugation of the
original readings and restrictions to a shorter source list
pass on this single subsequence. The exact mixed equation
contacts pass as well, by restriction of smooth tests to
the specified coincidence diagonals. This gives no
uniqueness statement. The interleaved ternary paths of
[the full cells (2)](wilson_cell_series_dec22.md), arbitrary
local composite renormalizations and tuning of the signed
critical mass are outside these conclusions.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
