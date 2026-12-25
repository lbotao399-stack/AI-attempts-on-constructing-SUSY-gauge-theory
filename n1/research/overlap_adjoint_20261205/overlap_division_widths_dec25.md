# Gauge averages at variable observed widths, including the transition between estimates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C17, C14.2 and C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [Fourier (1)–(6)](overlap_division_fourier_dec25.md)
through **aa5a99360a944cd25d9ad3ec9a683762cda1cee9**,
[gauge (1)–(6)](overlap_division_gauge_dec24.md) and
[spectators (1)–(3)](overlap_division_spectators_dec25.md).
In Fourier (3) all reserved bonds are among the
selected bonds excluded from the data $D$.
We keep its slower $t$, its $h_*$ and its onsets.

## 1. Observed gauge fields

At a gauge label $j$ choose a width $h=3^k$
of the measured hierarchy. Write $U^{(k)}$
for its actual link products. Use
$$
       Y_j=(ah)^4\sum_{\substack{o\in\Lambda_k\\
                                     \mathrm{grid\ sites}}}
                          f_j(ao)\,Y_{j,o}(U^{(k)}).                \tag{1}
$$
Here $\Lambda_k$ is in microscopic site coordinates.
Take $|f_j|\le1$ on a common compact physical box
and zero outside, with $(ah)^4\sum_o |f_j(ao)|
\le C_B$ on the indicated grid. The last bound is
automatic at bounded physical widths. Each $Y_{j,o}$
is gauge invariant, bounded by one, and uses a fixed
radius stencil at **its own** resolution. Include
the entire stencil in the neighborhood of $o$.
When $h<h_*$ take six uniformly bounded derivatives
in its group arguments. For larger widths measurability
suffices. Widths can depend on the cutoff and can
differ between labels. The total commuting radius is
at most $R_g<\infty$. Use the exponential convention
of spectators §2.

Split the series into two commuting factors at $h_*$,
writing $E_<$ and $E_\ge$ for the exponentials of
the small and large width lists respectively.
Let $\bar E_<$ replace each $Y_j$ in $E_<$ by
its **actual** unmarked mean $m_j$ in the original
vacuum units of gauge §3. All three norms are
at most $e^{C_B R_g}$. We first show
$$
 \boxed{\displaystyle
    \int\|E_<-\bar E_<\|\,d|\rho_t|
                              \le C_{B,R_g} L^{-N/12}.}            \tag{2}
$$
The measure here is the variation of the vector
on the full history **before** pushforward. This
permits arbitrary bounded simultaneous multipliers.
In particular no exclusion of intersections with
the longer products will be necessary.

## 2. The initial support cost for a short reading

For $h<h_*$ pull back each stencil in (1) by
the ordered products. There are at most a fixed
number of straight runs of length $h$, possibly
repeated. Connect them to $o$ by fixed lattice
routes at that resolution. In fine units the
result is contained in paths of total length
at most $C h$. Include the fixed incident tests
on the path sites. Its connected ball cover at
$b=b(y)=\lceil(\log y)^2\rceil$ has size at most
$C(1+h/b)$ by cutting each run into pieces of
length at most $b$. In particular no box of
side $h$ has to be filled. A hit has at most
$C(1+h_*)^4$ candidate roots at a given width.
Even a sum over all such widths costs at most
a further factor $1+h_*$. The number of fine
links in a single stencil including these tests
is at most $C(1+h_*)$. Each derivative in a
unit bond direction of a product uses the
corresponding generator in the indicated
position. A changed orientation uses the
derivative of inversion. Consequently derivatives
through six, with the directions of components
§1 about $o$, cost at most
$C(1+h_*)^{18}$ by distributing the derivatives
over positions, using $t_N\le1$ and the
quadratic distance allowance. Enlarge fixed
powers for additional support moments.

More explicitly, in the estimate of gauge §1
replace $P_N$ there by
$$
          P_N'=C_A(1+y)^{C_A}
                     \exp\{C_A(1+h_*/b)\},\qquad
                   \lim_{N\to\infty}\frac{\log P_N'}{N}=0 .        \tag{3}
$$
Here $A$ includes all prescribed fixed cover
reserves. The limit follows from
$h_*/b\le C y/\sqrt{\log y}$ and $y=x+N\ell$.
The polynomial includes $h^4$ in (1), the
number of roots and the derivative cost.
For clarity on the failed-stencil part, remove
the constant at identity, use the regular
difference on the good support and expand the
failed exponential into selected increments
as in gauge §1. Its failure predicate on that
support is precisely that some path-support
site is flagged. The smooth stencil difference
on this branch still uses the original products.
In particular a derivative away from the
assigned flags is bounded as above on the
entire group. The flags and tests are kept,
with derivatives on no indicator.

Give every small-width variable the common
additional multiplier
$$
                 (P_N' a^4 R_g L^{\alpha N})^{-1},
                   \qquad \alpha=2/5 ,
$$
when $R_g>0$. Take $C_A$ sufficiently large
in (3). After this multiplication and the
radii $L^{\alpha N}$ times the physical ones,
the sum of absolute costs of selected increments
at a hit, with any of the required fixed
cover exponents, is at most $(1+y)^{-20}$.
Indeed each positive-degree exponential
increment costs at most twice its exponent
norm when that norm is at most one. Use the
same support for all factors at one stencil
and the Banach product estimate through six
derivatives, increasing the fixed constant.
This hit estimate includes all choices of
roots and weights. It applies also to the
first regular increment after scalar extraction.

Merge intersecting selected failed stencils
and packing entries by connected components,
retaining the original assigned sets. Each
component contains an original entry since
each selected failure reads a flag, and each
actual flag must be covered. Conversely in a
merged support any missing actual flag would
violate the good test on the complement of
the assigned set. Thus the selection and the
original packing can be recovered term by
term with their tests. The smooth values may
use the whole support. For the exceptional
input the hard occurrence keeps all its
actual arguments as in [components §3](overlap_occupied_components_dec24.md).

Here is the summation with the increased radii.
Give each original packing entry a further
factor $e^{cS_y^2}$ using [startup §4](overlap_occupied_startup_dec24.md)
with reduced $c>0$. The two kinds of entries,
packing and selected increments, then have
combined hit at most $C(1+y)^{-20}$ with
spare cover weights. For a support of cover
$n$ at most $C(1+b)^4 n$ sites can meet
children. With child sums at most twice that
hit, the unordered child series costs at most
$\exp(C(1+b)^4 n(1+y)^{-20})\le e^n$.
One spare exponential per vertex proves the
same hit bound for rooted trees by induction
in their height. One may take the root to be
the first factor hitting the prescribed site,
then drop distinctness and all non-tree
constraints in the majorant. The merged cover
is bounded by the sum of covers. Fixed changes
of anchor or derivatives on the several
factors use polynomial moments of the total
cover and $1+b$, paid by further reserves.
Equivalently take an arbitrarily large fixed
power in place of 20 in (3) and the hit proof.
Remove a packing multiplier to restore the
exceptional gain. This proves the initial
estimate also in the presence of the old
exceptional terms. A summand carrying any
selected gauge label gains at least
$P_N' a^4 R_g L^{\alpha N}$ on undoing the
additional multiplier, which exceeds one
before undoing it for sufficiently large $N$.
The resulting initial marked bound is the
one in gauge (2) with $P_N'$.

## 3. Concentration with respect to variation

Apply the stopped calculation of spectators
§1 with this input. All later input norms
are exactly those of connected (1), with
every marked anchor and support retained.
In particular a long regular support with
$n^3\ge L$ uses the spare exponential case
of [linear §2](overlap_division_linear_dec24.md).
For a short support the usual localized
good mask and flat value removal apply.
The profile at $o$ is a bounded label as
in gauge §2 and no Lipschitz estimate on
the sparse mesh is used. For the physical
count one may always count **all** fine
roots in the box. The factor $h^4$ has
already been allowed in (3). The estimates
for successively smaller $s$ therefore give
$$
 \begin{aligned}
  |E_s|_s &\le C P_N' R_g
               L^{-(4-\alpha)s-(29/10)(N-s)},\\
  \|W_{\ge2}\| &\le C_{B,R_g}P_N' L^{-\alpha N}.
 \end{aligned}                                                       \tag{4}
$$
Here $E_s$ denotes the array carrying at
least one of these labels in gauge (2)
and $W_{\ge2}$ the sum of their extracted
scalars of degree at least two down to $t$.
The smallness test holds since the first
envelope times $p_s$ is at most
$C P_N' R_g L^{-29N/10}$ by collision (2).
Every fixed product of the extra costs (3)
can be absorbed with less than $N/10$ in
powers of $L$ after increasing the onset.
The same is true of fixed powers of the
volume price in Fourier (2). Thus spectators
(1) still holds with $L^{-N/5}$, in particular
for the complete-line row $\xi$ whose
operator norm is $2^{3V_t}$. Centering by
$m_j$ uses the empty bra first as in that
proof.

Take two distinct commuting labels of unit
radius with readings $Y_j,\overline{Y_j}$.
Multiply by the exponential of the negative
of the two vacuum means. The mixed coefficient
of the resulting product is $|Y_j-m_j|^2$.
By Fourier §4 the complete-line evaluation
of the ket gives its norm pointwise. The
centered version of (4) with this evaluation
therefore yields
$$
       \int |Y_j-m_j|^2\,d|\rho_t|
                                 \le C_B L^{-N/5}.                  \tag{5}
$$
This argument uses the linear reading of the
**same** vector on which the norm is taken.
It does not identify $m_j$ with a conditional
mean at $t$. Use Cauchy–Schwarz with
$|\rho_t|(1)\le K_t'$ and sum the resulting
first moments with the label radii. The
difference of exponentials costs at most
$e^{C_B R_g}$ times that sum. This proves
(2) by (2) of Fourier. It also proves (2)
with an extra factor $e^{CV_t}$ inside,
increasing the onset. For elementary contacts
with the orbit bound of [joint (6)](overlap_division_joint_dec24.md)
the same result holds with a factor $C_R$.
Indeed the error norm in (2), the variation
measure and the operator norm bound are
invariant under the joint rotations. Insert
the full orbit average on the absolute
elementary series before using (2).
This permits arbitrary bounded tests even
when they are not rotation invariant.

## 4. Large widths and a measured graph

Let $W$ consist of $m$ straight grid edges
at one or more observed widths at least
$h_*$. Include endpoints on the common grid
and permit reversed and repeated uses. Given
an exponential coefficient of $E_\ge$, expand
the site sums in (1). Each selected site
requires at most a fixed number of additional
straight grid edges. Split at all endpoints,
seams and intersections and keep the distinct
nonempty intervals. With $l$ selected sites
there are at most $C(1+m+l)^2$ such intervals,
by counting a bounded number of cuts per
pair of original runs. Grid divisibility
ensures length at least $h_*$: all the cut
coordinates are multiples of the smallest
width involved. Use one common independent
fundamental Haar variable per interval and
multiply in the indicated order, with inverse
on reversal. The resulting laws agree upon
projection for different selections. Indeed
products of independent Haar variables on
disjoint intervals are independent Haar
variables. Equivalently use the Haar field
on the full grid at the smallest allowed
width. Denote by $\mathcal H_W(E_\ge)$
the coefficient measures obtained by this
prescription on $W$.

For the joint measure on $W$ and the
auxiliary data $D'$ alone, coefficient
summation and Fourier (6) give
$$
 \left\|(W,D')_*(E_\ge\rho_t)
       -\mathcal H_W(E_\ge)\otimes D'_*\rho_t\right\|
       \le C_{A,B,R_g}(1+m)^2 K_t' y^{-A}.                           \tag{6}
$$
Here use the sum of Hilbert-valued variations
with the physical gauge radii. Indeed at
order $l$ the absolute coefficients of
all selected readings, including site choices,
cost at most $(C_B R_g)^l/l!$. The sum with
$(1+l)^2$ is finite. Multiplication by those
readings has norm at most one per site before
projecting to $W$. The bound is uniform in
the number and widths of the possible labels.
For a common countable list take finite
exhaustion in this estimate and in the
absolute exponential tail. For coefficient
observations of birth (2) multiply the right
side by $e^{CV_t}$ as in Fourier §4.

Together (2) and (6) treat gauge averages at
every measured step. The second estimate
permits a simultaneous polynomial number
of additional measured edges for any fixed
polynomial, by taking $A$ large. It does not
require that the **number of grid sites**
in a physical box at the smallest allowed
width be polynomial. Only the chosen sites
are included in each term. In particular
when $W$ is a fixed physical grid in a
compact box, arbitrary bounded functions
of that entire grid may be used in (6).
The leading gauge law still multiplies
the original integrated retained observation.
Its volume dependence requires separate
control.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
