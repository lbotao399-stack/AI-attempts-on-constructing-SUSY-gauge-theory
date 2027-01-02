# Physical means in three orders at vanishing physical bare mass

OpenAI Codex, 2027-01-01. C14.1. Baseline comparisons are
[descent](../../research/overlap_adjoint_20261205/overlap_thermal_probe_descent_dec24.md)
and [the absolute series](../../research/overlap_adjoint_20261205/overlap_folded_means_dec24.md).
Here all three routes descend through the ternary hierarchy.
We compute their joint contact measures with one shared fine
field, allowing all choices of width and route on each tag.

## 1. Domain and result

Take $a=1/(32\cdot3^j)$, $N=32\cdot3^i$ with $j\le i\le2j$,
$aN=3^{i-j}$, $\beta=27\log(1/a)/(4\pi^2)$ and
$\alpha=\beta/3$, $\ell=1+\log\alpha$. Use
\[
               a/\sqrt\ell\le m\le a,\qquad
       d\mathbb P_m=p_mG_\beta\,dU/Z_m .
\]
In particular $2m/a\to0$ at the lower endpoint. The action,
rows, subtraction and divisor all use this same $m$. These
periods include each fixed side $3^k$ eventually and the
deterministic expanding sequence $i=2j$. They satisfy the
compact ratio and exponential mass conditions of
[pressure](pressure.md), for instance with
$b_0=2\pi^2/9$ and $B=8\pi^2/9$. No longer time axis is needed.

Use a fixed compact box in a common lift or the fixed periodic
torus with the four AP identifications. Choose any finite list
of nested physical widths $ab=3^l/32$ for fixed integer $l$
on the common descending grid. Use widths tiling the torus and
$b\le N/32$, as holds eventually on the expanding sequence
and on the unit side for every tiling width. For each tag
choose its width and one of the orders
\[
                  1234,\qquad 2341,\qquad 3412 .
\]
Use that order at **every** ternary place in the descending
path of [passages §1](passages.md). Let $R_{i,x}$ carry the
colour at $x$ back to its tag's corner with the spin sign.
For arbitrary deterministic complex spin and colour arrays
$f_i(ax)$ supported in the box, put
\[
 v_i(x)=a^2 R_{i,x}^T f_i(ax),\qquad
 E_i=a^{-1/2}v_i^T D_m\lambda,\qquad O_i=a^{1/2}v_i^T\lambda .
\]
The first order with cell-constant data gives exactly
$(ab)^{5/2} b^{-1/2}Q_b\lambda$ and
$(ab)^{3/2} b^{1/2}Q_bD_m\lambda$ against those data. These
are the original means before any independent noises. Put
$F$ equal to the stack of $a^{-1/2}v_i^T$ for equation tags.
Use the correction $-\xi^T F D_m C^{-1}F^T\xi/2$ in the exponent
with equation tags $\xi$ first. Fixed field normalization
constants can be included in the profiles.

For each of the ordinary and equation lists allow
$\sum_i r_i\|f_i\|_\infty\le R$ with arbitrary fixed $R$
and nonnegative tag radii. Let $\nu$ be the exterior coefficient
measures on a finite terminal graph, in units $Z_m$. Use
any finite list of terminal gauge products, adjoining the
connections of §3. Use the actual straight coarse products
on the common grid with all shared portions subdivided,
one fundamental matrix for each distinct positive edge.
More general fixed polygons can use the prescription of
[lines §2](lines.md) within a compact lift. Write $dg$ for
product Haar on the subdivided graph and $H^*(g)$ for the
mixed exponential of §3. Then for $\epsilon=10^{-8}$
\[
 \boxed{\begin{split}
 \|\nu-H^*(g)\,dg\|_r&\le C_R\alpha^{-\epsilon/32},\\
 \sum_{|J|\ge n} \prod_{i\in J}r_i\,\|\nu_J\|_{\rm TV}
            &\le C_{2R}2^{-n}.
 \end{split}}                                                       \tag{1}
\]
The norm in the first line sums over all tag subsets with
their product radii times total variation **mass**. Constants
allow the fixed support, graph and widths. The observable
pushforward to any bounded readings of that graph retains
the variation bound. For the expanding sequence the compact
support and fixed lengths, including corners, are fixed in
physical units. For finitely many initial $j$ increase the
bounds on the domain where the listed paths exist. The case
of an infinite summable list follows by finite exhaustion.

## 2. The low spectral subspace on the actual paths

In a width-$b$ cell use a column $v$ of site norms at most
$b^{-2}$ with arbitrary deterministic data transported in
one of the three orders. For width-$u$ descendants define
\[
       Z_u=\sum_{I\ {\rm width}\ u}\mathbb E_m
                  \langle v_I,B_t v_I\rangle,\quad
 B_t=t^2/(A^2+t^2),\quad t=m/\sqrt{1-m^2}.
\]
Keep the transport to the original corner in each restriction
$v_I$. Take the smallest ternary $u\ge\alpha^{1+\epsilon/4}$.
Eventually $4L\le u\le b$. By positivity, the norm bound on
each restriction and signed translation of the expected trace,
\[
 0\le Z_u\le u^4 V^{-1}\mathbb E_m\operatorname{Tr} B_t
                         \le C\alpha^{-\epsilon}                    \tag{2}
\]
by pressure (3). This bound needs no independence of the
columns from the measured operator.

We sum the sibling cross terms between $u$ and $b$. For two
different children of side $n$ in a parent of side $3n$
choose a direction in which their digits differ. The path
to every site in the larger-digit child uses the last $L$
bonds before its entering coordinate, on a common line.
The other child avoids those starts after removal of its
last $L$ layers in that direction. This removal costs
$\sqrt{L/n}$ in relative counting norm. All higher runs are
retained. For $u\le n<\alpha^{10000}$ use passages (1)
with $q\le C\ell$ on the two restricted columns, dividing
each by $(n/b)^2$. The direction can be chosen in any of
the three digit orders. Summing the $81\cdot80$ ordered
pairs per parent over $(b/(3n))^4$ parents cancels the
two column factors up to an absolute constant. These
$O(\ell)$ levels together cost
$C(\sqrt{L/u}+\ell^2\sqrt\delta)$.

For $n\ge\alpha^{10000}$ first use the columns in their
own child frames with site norm at most $n^{-2}$.
We need the **expected absolute value** of their cross term.
Take in the separating direction lifts where the left
child occupies $-n,\ldots,-1$ and the right starts at
zero or $n$. Put $l'=\lfloor n/\alpha^4\rfloor$ and remove
the last $4l'$ layers of the left column at cost
$O(\alpha^{-2})$. Translate both columns by
$0,\ldots,l'-1$ in that direction and all common transverse
translations. By the four signed translations the expectations
are equal. All resulting supports lie on opposite exterior
intervals for the **same** two buffers of length $d$ starting
at $-2l'$ and $N/2$ on the circle, since $d<l'$ and
$3n\le N/32$. The rank assertion of [buffers §1](buffers.md)
therefore provides a single cross matrix of norm at most two
and error $CV^{-2}$. Let $\Pi_1,\Pi_2$ be the projections on
its range and adjoint range extended by zero. Its absolute
reading is at most
$\|\Pi_1 v_1\|^2+\|\Pi_2 v_2\|^2$.
The lists each have $M=N^3 l'$ distinct origins with
$\mathbb E_m r'/M\le C\alpha^4/n$. Apply passages (3) to
each, including the deterministic deletion, and restore
the deleted layers. The bound is
\[
 C\left(\alpha^{-2}+
      \ell^{30}\left[\delta/(1+\log n)+\eta+\alpha^{-8}\right]\right).
\]
To return to the higher corner, expand its common rotation
over each child in the 64 colour matrix units acting on the
data before the child paths. Spin signs commute. Each
coefficient has modulus at most one, and the bound just
obtained was absolute inside the expectation. Thus both
rotations together cost at most $64^2$, with no independence
assumption. Restore the factors $(n/b)^4$ for each pair and
count parents as before. The number of levels is $O(\alpha)$
and $\sum_n(1+\log n)^{-1}=O(\ell)$ on the ternary grid.
The large-level cost is therefore
$C(\alpha^{-1}+\ell^{30}[\delta\ell+\alpha\eta+\alpha^{-7}])$.
Together with (2) this proves
\[
       Z_b\le C\ell\alpha^{-\epsilon/8} .
\]
For a physical tag of unit bounded data there are only
boundedly many meeting cells. Each column is $(ab)^2$
times the normalized one in each cell. By Cauchy–Schwarz
on that finite sum and $G=m D_m^{-1}$, $G^*G=GG^*=B_t$,
\[
   \mathbb E_m\|Gv_i\|^2+
   \mathbb E_m\|G^*v_i\|^2\le C\ell\alpha^{-\epsilon/8} .            \tag{3}
\]
This also holds after charge, conjugation of the data or
a fixed spin transformation, by reality of the octet
rotations and the common site norm bound.

## 3. Identifying all mixed connections

The actual equation to ordinary block at fixed links is
$M_{ij}=v_i^T C^{-1}v_j$. For equal orders and nested cells
the finer tree is a common suffix. Its orthogonality cancels
it pointwise. Keep the upper path from the second corner
to the first, including a reversal if necessary, or the
identity when they coincide. Denote this signed adjoint
connection by $G_{ij}(g;X)$ on each common cell $X$. Its
number of runs is bounded by the fixed level difference.
For different orders set $G_{ij}=0$. Define
\[
 M^*_{ij}(g)=a^4\sum_X\sum_{x\in X}
      f_i(ax)^T G_{ij}(g;X)C^{-1}f_j(ax),\qquad
 H^*(g)=\exp\left(\sum_{i,j} \xi_i M^*_{ij}(g)\,\theta_j\right)
\]
with ordinary left tags $\theta$. Use the same fundamental
matrix on repeats, inverse on reversals and ordered products
on subdivisions, also for multiple connections in one word.

To justify the zero for distinct orders choose an axis $\mu$
first in the first order and an axis $\nu$ preceding it in
the second. Let $b_*$ be the smaller lattice width. At the
same point $x$ the two paths have identical low offset digits
in its $b_*$-cell. Use all ternary places $h$ in
$[b_*^{1/4},b_*^{1/2}]$. Except on a fraction
$\le(5/9)^{\#\text{places}}$ of the cell, at one such
place the digits in $\mu,\nu$ are both nonzero. The
$\mu$ run of the first path at that place has length at
least $h$ and transverse $\nu$ position on the $3h$ grid.
In the second path its $\mu$ run at that place is shifted
transversely by $h$ or $2h$. No other $\mu$ run in that
path uses the same axial bond starts, since the axial
digit intervals for the lower places are identical as
intervals, and any extra ancestors lie before that cell.

Expand the squared norm of the mixed sum over $x,y$.
For fixed $y$ there are at most $C(1+\log N)$ transverse
$\nu$ positions of its $\mu$ runs on both paths. For a
specified $h$ the transverse position just chosen at $x$
is uniform over $b_* /(3h)$ values when counting the full
cell. Thus the fraction of $x$ matching any of these
positions at any tested $h$ is
$O((1+\log N)b_*^{-1/2})$ by geometric summation. This
bound allows the choice of successful place to depend
on $x$. Outside these two exceptional sets a length-$L$
piece in the first run is private, since $h\gg L$.
It occurs exactly once in the four paths. Every path
uses at most $C\ell$ lines on the chosen interval. Apply
the first form of passages (1) to this bounded reading,
using the zero Haar integral of an adjoint entry. Taking
the full cells for exceptional counts is valid for
arbitrary bounded profiles since only a bounded number
of cells meet the box. For unit bounded data this proves
\[
 \mathbb E_m |M_{ij}-M^*_{ij}|^2
 \le C\left(\ell\sqrt\delta+(5/9)^{\#\text{places}}+
                 (1+\log N)b_*^{-1/2}\right)                       \tag{4}
\]
where $M^*$ uses the actual products. No conditioning on
the terminal graph is required for this second moment.

For the graph law itself split the finite list at all
shared endpoints and overlaps as in lines §2. Every distinct
nonempty physical subedge has a private axial run longer
than $L$ on the lattice eventually. For a coordinate edge
take a portion separated from all noncollinear intersections.
For a tick path take a run of length $\ge c a^{-3/4}$
inside such a portion. For a periodic terminal grid split
at the period cuts as well. Apply passages (1) successively
to those private products. For the grid, the other graph
paths use only a bounded number of lines in a window.
For the optional polygons use a monotone lift of the
ticks along each segment. In any fixed axis with nonzero
component the successive tick displacements there exceed
$L$ eventually, so an interval of $L$ starts meets at most
two of their nonempty axial runs, apart from endpoint
connectors and lifts. A zero component gives no such run.
All seam signs are deterministic. Thus telescoping against
arbitrary bounded graph tests gives total variation error
$O_{\rm graph}(\sqrt\delta)$ from independent Haar on
the distinct subedges. A Haar replacement of a private
piece makes its containing product Haar even with its
prefix and suffix held fixed. Shared whole products were
subdivided before this operation. This is consistent under
further subdivision by Haar convolution.

## 4. The series with the original divisor

At positive mass square completion in [finite §4](finite.md)
gives the conditional exponential with zero equation block,
mixed block $M$ and ordinary upper entries
$N_{ij}=a v_i^TD_m^{-1}C^{-1}v_j$. The subtraction cancels
the complete equation block. For each fixed field the
undivided polynomial is $p_m$ times this expression. The
orientation and both chiralities are those of finite even
when $D$ has a kernel. Field-order readings recover the
usual sign $(-1)^{n(n-1)/2}$ at degree $n$.
By the profile budget and (3),
\[
 \|M\|_r+\|M^*\|_r\le C R^2,\qquad
 \|N\|_r\le C R^2\sqrt\ell,\qquad
 \mathbb E_m\|N\|_r\le C R^2\ell\alpha^{-\epsilon/16}.
\]
Here block norms mean the absolute exterior norms of their
quadratic exponents. Use $a/m\le\sqrt\ell$ and the
pointwise contraction of $G$ for the second inequality.
Submultiplicativity and the exponential difference formula
bound the cost of deleting $N$ by
$C R^2\ell\alpha^{-\epsilon/16}\exp(CR^2(1+\sqrt\ell))$.
For each fixed radius this is $O_R(\alpha^{-\epsilon/32})$.
Equation (4) permits the next replacement of $M$ by $M^*$
in expected absolute norm, by Cauchy–Schwarz on each entry.
Both errors dominate the total variation after pushing to
the graph. Apply the graph law to $H^*$ alone, whose norm
is bounded deterministically by $e^{CR^2}$. This proves (1)
including its tail by doubling the radii. Every ordinary
surplus, in particular four or more unpaired ordinary
slots, was included before any expectation cancellations.

For arbitrary bounded arrays the mixed sums in (1) are
discrete. For piecewise Lipschitz profiles with the same
weighted bound on the cellwise Lipschitz norms, replacing
them by integrals costs $O_R(a)$ by cube quadrature. At
fixed cutoff and $m=0$ the undivided identities and the
balanced coefficient formula continue polynomially and
$Z_0>0$ by finite §5. An excess of equations still vanishes.
For the ordinary surplus use complementary minors there,
which may saturate a kernel. The positive-mass estimate
(3) has no such implication at exact zero. The statement
here precedes all independent blocking noises and makes
no calibration or current-threshold assertion.
