# Local Wilson observables in a product of summed curvature pairs

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana
C14, D02, E07 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use the [signed domains of the current calculation](wilson_equation_current_target_dec23.md)
and the [lengths (1)–(2)](wilson_magnetic_cells_target_dec23.md),
blob **cf35917acbf186b68d44028175e6e73f881dfe52**. In particular
$d=3^{\lfloor\sqrt j\rfloor}$ divides $b$, grows faster than
any fixed power of $\beta$ and $b^3/(dN^2)\to\infty$.
Brackets below use the original signed $Z_1$.

## 1. An estimate before taking any small-loop limit

Use any fixed number of [averages (4)](wilson_magnetic_blocks_dec23.md),
blob **37f30011f5e4cdbc7417e35b2614e6ac211fe661**:
$$
 Q=\frac{s}{3b^4}
       \sum_{x,\sigma\ {\rm layers,\ intervals}}
                 u_{x,\sigma}X_{p,\sigma}\cdot X_{q,\sigma},
 \qquad
 X_{p,\sigma}=\frac{1}{\sqrt s}
       \sum_{t\in\sigma\ {\rm times}} R_t F_p(t,x,y,z)/g .
$$
Here $\sigma$ specifies $y,z$ and a time interval on their
vertical line, $s=d$ or $1$, $R_t$ goes to its first time,
$|u_{x,\sigma}|\le1$. Keep the translated or reflected grids,
all six planes and the fixed multiple of the support box there.
Besides these averages insert a product $O$ of a fixed number of
gauge singlets, of bounded coefficient sum after writing each as
a contraction of the following factors:

* a fixed number of original gluino site rows,
* a fixed number of unscaled fundamental or adjoint paths,
  each a concatenation of boundedly many coordinate-monotone
  pieces.

Assume each singlet even, supported in an $x$ interval of
length at most $C d$ and within the stated box. The positions
can be fixed and the lengths of the pieces need not be fixed.
In particular an adjoint trace of a path to one site, one
joining link and the inverse path from the other site is
allowed after removing the common prefix, if the two sites
are in one ternary $d$-cell. For that trace both remaining
paths are inside this cell. We have
$$
              \boxed{\left|\left\langle O
                 \prod_{i=1}^{v} Q_i\right\rangle\right|\le C_v.}   \tag{1}
$$
The constant includes the stated bounds on $O$. Each $Q_i$
restricted to a true time box of width $\epsilon b$, at fixed
$0<\epsilon<1$, gives a further factor $\epsilon$ in the
upper limit, with the same support and coefficient bounds.

Indeed use the $x$ transfer of [layer (1)](wilson_magnetic_layer_dec23.md),
blob **258107cb994c1b6873004e745281c67c2b684e49**,
$Z_2=\operatorname{Tr}T^L$, $\tau=Z_2^{1/(2L)}$. Retain
parity on the seam outside the box. First exclude any two
average layers within four of each other, or one within
four of any of the $x$ intervals of $O$. In the excluded
sum one layer has only $C(1+d)$ positions after fixing
the other data. By [strips (1)](wilson_cell_strips_dec22.md)
with no selected segment, contracting each piece at bounded
cost, the entire excluded part is at most
$$
                      C_v(1+d)(\beta d)^v/b=o(1).
$$
This uses the full two time counts in every average and
their factor $1/s$. It allows arbitrary overlaps, including
coincident gluino rows. No restriction was imposed on
overlaps of the different singlets in $O$ with one another.

In the remaining sum hold the average layers fixed. They
use the actual three-slice operators of blocks (1) with
$J=b^3/s$, each of Schatten $L/3$ norm at most $C\tau^6$
after taking out its $1/b$ layer count. In a time box take
$J=\epsilon b^3/s\ge N^2$ eventually, with outside weight
$\epsilon/b$. All other halves are unchanged except for
the insertions in $O$. Keep the path slots unsplit as in
strips §1. A cut carries bounded total dimension. A slice
map is a tensor product of contractions between the slots,
with a bounded total number of endpoint tensors. The
coherent map at the marked slices costs $C$ per original
row by the joint compression in that proof, also when
marks coincide. In a stretch containing only part of
$O$ we may keep the full transfer before projection,
tensored with the carried slots, between site projections.
For precision, the unrestricted $L$th trace in layer §1
is at most $2 Z_2$. A half with extra dimension $D$ thus
costs at most $(2D)^{1/(2L)}\tau$ in Schatten $2L$,
by restricting a positive trace or dropping an orthogonal
projection on the input. This is a single bounded cost
over all such halves, even for an interval growing with
$d$. Outside the singlets the cuts are neutral. Hölder
on the original circle and $Z_2/Z_1\le2$ prove (1).
The same argument bounds a reflected product at independently
chosen positions, in the same trace.

## 2. Fixed patterns with the physical averages

Now take $s=d$ in the averages, with the separated spatial
and time tests of [spectators §1](wilson_magnetic_spectators_dec23.md),
blob **2aa9fe02f9093442fc61a96c1555faa2f7b37ede**.
For each of a fixed number of other labels take a fixed
even gauge-singlet polynomial $O_i$ in unscaled links
and gluinos on a fixed finite patch, translated to $v_i$.
Use a time test smooth of compact support and a bounded
spatial test in units of $b$. Also allow a bounded mask
on the residues of $v_i$ modulo a **fixed** ternary power
$D$ in each direction. With $f_i(v_i)$ the product of these
weights, set
$$
      Y_i=b^{-4}\sum_{v_i\ {\rm sites}} f_i(v_i) O_i(v_i).
$$
Let $\nu_i$ be this same scalar quadrature with $O_i$
replaced by its infinite-lattice free Wilson Wick value at
mass $m$ and every link set to identity. The contractions
are $D_W(m;1)^{-1}C^{-1}$ with the original ordering.
Let $\mu_i$ be the scalar quadrature of spectators §1
for $Q_i$. Then
$$
       \boxed{\displaystyle
       \left\langle\prod_i Q_i\,\prod_j Y_j\right\rangle
                   -\prod_i\mu_i\,\prod_j\nu_j\longrightarrow0 .}  \tag{2}
$$
The products run over the indicated source labels. This is
uniform for the mass cap on the cylinders and on the
admitted part of the cubes. It permits the positions of
currents and of local insertions to cross one another in time.

First restrict the centers and starts to smooth windows in
true time with separation at least ten window widths as in
spectators §2. The support of a fixed translated patch is
included by a bounded enlargement. Read the earliest window
on the vacuum side. For the later product $W$ use the column
$V_W$ of that proof at an intervening cut. A column is the
actual interval with its length in neutral propagation removed
on the right. The weight on a neutral input eigenvalue
$\lambda_j$ is $\lambda_j^N/Z_1$. At fixed placements $O_i$
adds boundedly many spatial multipliers, finite cut slots and
joint coherent insertions with bounded centered norms. This
preserves the polynomial column bound of [intervals (1)](wilson_electric_intervals_dec23.md),
blob **e876fd829b6554b2257ddabba24a51871b41be50**,
using the reachable space of [cylinder §1](wilson_electric_cylinder_dec23.md).
The change to lengths $O(b)$ and ratio cutoff $1+N^{-11/12}$
is precisely spectators §2. Indeed there are $O(b^3)$
reachable spatial sites and $N-2O(b)\ge N/2$. The trace
on the reachable subspace is bounded by $2Z_1$.
The same region works after a fixed number of reflections.

In the square of $V_W$ the patches and their reflected
conjugates have independent positions. Reflection of a
coherent insertion is reversal with the corresponding
spin matrices as in [errors §2](wilson_magnetic_errors_dec23.md),
blob **fe6d4962cfb752c4a1deb5da713be789e86cd8d2**.
Cuts are padded outside the patches, so no product of
two independently compressed rows at a shared slice is
used. The reflected word satisfies (1) at fixed local
positions. Summing those positions at their $b^{-4}$
cost gives $\|V_W\|_w\le C$ and the two propagation
estimates of spectators (3).

### Earliest local patch

Subtract the free mean times the unmarked interval for
each placement in that window. For its centered column
acting on the vacuum identity the squared norm after
a fixed number $k$ of additional neutral steps is the
reflected two-patch reading with $2k$ intervening steps.
This is [tail (2)](wilson_electric_tail_dec22.md) in
the neutral sector with the padded coherent reflection
just described. Along any subsequence with mass limit,
[errors §1](wilson_magnetic_errors_dec23.md) gives the
unscaled free value at every fixed $k$. Free expectations
at $m$ have the same subsequential limit by the uniform
integrable momentum bound there. The isolated means
are zero. Every remaining Wick term has a contraction
between the two patches tending to zero with $k$ by
Fourier integrability. This also covers constant and
pure gauge terms. All translations have the same bound.

At transfer ratios at most one the squared norm cannot
increase with the gap. On ratios through $1+N^{-11/12}$
the additional factor for $O(b)$ steps is at most two
eventually. The remaining part is negligible by the
moment estimate just cited. Hence the norm after the
actual gap tends to zero, taking $k$ large after the
cutoff upper limit. Pair with $V_W$ and sum the $O(b^4)$
placements. The scalar term gives exactly $\nu_i$
times the reading of the later product.

### Earliest curvature pair

Use spectators (4)–(5) with this $W$. The only dependence
needing an additional argument is the reflected position
sum in its magnetic square. For the central start $u$,
a later patch center at time $t$ has reflected center
$t'=2u+d-1-t$. Its offsets are reflected, including all
spin factors. Since $D\mid d$ eventually and $u\in d\mathbb Z$,
the residue of $t$ is $-1-t'$ modulo $D$ independent
of $u$. Only the smooth time factor depends on $u$ in
the new sum. Periodize it on the larger fixed box and
expand at $(2u+d-1-t')/b$. Two derivatives suffice for
absolute summability. The phases on the central interval
and reflected sites separate, and every summand now
obeys (1) with a bounded total cost for all patch
positions. The reflected curvature starts use $2u-v$
as before. This proves the magnetic square bound. The
electric estimate uses the same column bound with no
new position change. Thus both sides of the lag
Cauchy–Schwarz estimate in spectators §4 hold. Its
identity-column tail tends to zero by mixed (4), and
each fixed lag gives its scalar by the centered two-mark
estimate there against the bounded $V_W$. The neutral
propagation error remains $O(\beta d^2/b)+\mathfrak e_N$
where $\mathfrak e_N$ is smaller than every inverse
power of $N$. This replaces the first pair by $\mu_i$.
Iteration proves (2) in separated windows.

For a partition of mesh $\epsilon/2$ as in spectators
§5, a product with $v$ averages and $h$ patches in
windows of width $\epsilon$ costs at most
$C\epsilon^{v+h}+o(1)$ by (1) and ordinary counting for
the patches, for fixed $\epsilon>0$. The scalar products
have the same bound. At most $C\epsilon^{1-v-h}$
choices have a close pair. Their upper limit costs
$C\epsilon$. This proves (2) on removing the windows.
The proof takes $D$ fixed before passing to the cutoff
limit. It uses no common convergence rate as $D$ increases.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
