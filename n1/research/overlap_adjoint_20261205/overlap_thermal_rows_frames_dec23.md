# Which mixed gluino contacts retain a gauge path?

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, D01, D02, D04, D10 and E10. Li Botao, operator.
OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the same action and inputs](overlap_thermal_rows_target_dec23.md)
and [source order (2)](overlap_thermal_rows_series_dec23.md)
at **0170f98e09c8fc90c9652155cc8a0210a785c244**.

## 1. The prescription on a common grid

Choose finitely many nested physical widths $1/(32\cdot3^k)$
with fixed nonnegative integers $k$, all with the same grid origin.
Use a common lower corner convention and lift, choosing the
origin at zero or a lattice translate fixed in physical units
on this sequence. Work with a fixed support as in series §1.
On the fixed torus one may cut at the common origin, carrying
the prescribed spin transition on changing lifts. On the growing
torus lift a neighborhood of the support with all the cells that
meet it. Write $X$ for a position in physical units. Each tag
uses its own width and one of the following paths, read here
from corner to site. The transporter acts back toward the corner.

* Use the four runs or the six runs of the target.
* Also allow the actual descending ternary places, in the
  increasing-coordinate order of [successive averages §§1,3](uv20_exact_blocking.md),
  blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**.
  Each run in a given direction at place $3^i$ has length
  zero, $3^i$ or $2\cdot3^i$ in fine units.

The tags multiply fine fields as in series §1. The last paths
are exactly those of $Q_u$ at fine width $u=3^{j-k}$. For
instance a test constant in one cell gives the ordinary
coefficient $(au)^{5/2}$ times that terminal mean and the
equation coefficient $(au)^{3/2}$ times its dual-dilated equation,
since $Q_u$ has weight $u^{-2}$. Independent blocking noise if
included has its own given Gaussian factor. It is not in either
of these fine rows.

For equation tag $i$ and ordinary tag $j'$ write $R_{i,x}$ and
$R_{j',x}$ for their signed transports at fine site $x$. The
mixed entry of the source exponent is
$$
 M_{ij'}=a^4\sum_{x\ {\rm sites}} f_i(ax)^T
                     R_{i,x}C^{-1}R_{j',x}^T f_{j'}(ax).             \tag{1}
$$
Tests are deterministic, bounded by one and Lipschitz with
constant at most one separately in each cell of their own frame.
Use the original charge, acting only on spin. The two colors
belong at their respective corners. In every cell of the finest
common partition use the following matrix $G_{ij'}$, with the
same orientation as $R_{i,x}R_{j',x}^T$.

| Pair | $G_{ij'}$ |
|---|---|
| Two ternary trees | The coarse path from the smaller cell corner to the larger cell corner if $i$ uses the larger cell, its reverse if $j'$ does. |
| Two four-run paths | The straight transport from the second corner to the first if the corners agree in $y,z,t$, zero otherwise. |
| Two six-run paths | The straight transport from the second corner to the first if the corners agree in $z,x,t$, zero otherwise. |
| Different types | Zero. |

Identical corners in the first three rows give the identity.
Retain the signs of the chosen lifts. Include the surviving
paths in a fixed list of straight physical observations, with
any additional fixed straight physical products desired, and
subdivide at all collinear endpoints. Use actual fine products
$W$ along these edges. Their physical coordinates are assumed
on the refining grids, with distinct nonempty subintervals
of fixed positive lengths. Winding and reversed uses are allowed.
Define
$$
 M^*_{ij'}(W)=\int f_i(X)^T G_{ij'}(W) C^{-1} f_{j'}(X)\,d^4X.       \tag{2}
$$
Here and in (1) the spin matrix is extended by the identity in
color and the transports by the identity in spin.

## 2. A single unpaired segment

Uniformly for $0\le m\le1$, including the original massless
vacuum, we have
$$
 \boxed{\displaystyle
 \mathbb E_m |M_{ij'}-M^*_{ij'}(W)|^2
        \le C\left(aP+P^{-1}+\beta^{-1/16}\ell^{21}\right).}        \tag{3}
$$
The constant may depend on the fixed geometry. We use a
consequence of [gauge (1) and §2](overlap_thermal_rows_gauge_dec23.md),
at **6c11178efade11eb8cb9315db00fd2799ad2dec6**.
In a bounded product of entries suppose one adjoint line
contains a straight interval of at least $L+2$ bonds traversed
once, all of whose bonds are unused elsewhere in the product.
Other paths need not have long runs. If in the middle window
of length $L$ the whole product reads axial bonds on at most
$q$ transverse lines, its mean in modulus is at most
$$
 C\left(\sqrt q\,\beta^{-1/16}\ell^{20}
                    +\beta^{3/4}e^{-c(L/4-1)/\beta}+1/\beta\right).
                                                                        \tag{4}
$$
The product here is of contractions of unit vectors and unitary
transports, with the indicated adjoint occurrence, or a bounded
finite sum of these with fixed coefficient cost. To see (4),
perform only the designated replacement in gauge §2. Average
the same reading over simultaneous transverse translations.
The marginal of the free lines it uses in the window costs
at most $Cq\beta^{-1/8}\ell^{40}$ in mean relative entropy,
since any one free line belongs to at most a fraction $2q/N^3$
of the translates. All other factors are functions of these
lines and the held exterior. The pure replacement makes
the designated window independent, with the good-bond estimate
of that proof. Replacing its whole product by Haar gives zero
by the absence of an invariant vector in the adjoint. This
proves (4), even if the other paths use individual short links.
For a bounded number of our paths $q\le C\ell$: per ternary
tree there are at most $1+\log_3 L$ smaller places on any axis
and at most two runs of length at least $L$ meeting the window
in a bond, up to splitting at a seam. This uses monotonicity
and projects onto the axial coordinate.

## 3. Cancellation and position counting

Two trees cancel exactly from the fine cell corner onwards,
since all lower digits are identical. The remaining fixed
coarse connectors split as in §1. For the other pairs discard
sites within $3P$ fine units of any cell face. The discarded
$a^4$ volume is at most $C aP$. For two six-run paths the
last $x,t$ runs of length $P$ coincide, so cancel them. What
remains in the two equal-type cases has one common direction
order, $x,y,z,t$ or $y,z,x,t$, to a common endpoint, in the
second case reducing its $x,t$ coordinates by $P$.

If the corners differ, let the last differing direction be
the last in this order on which their coordinates disagree.
Subsequent runs agree and disappear, and the two runs in that
direction reduce to the connector between the respective
corner coordinates. For the first direction this is the fixed
connector in the table. For a later direction the line has
at least one transverse coordinate equal to a site coordinate
or that coordinate minus $P$. It is used once, has fixed
positive physical length, and no surviving earlier run is
parallel to it. For four against six runs, take instead
the six-run $x$ interval at time $t-P$ in absolute fine
coordinates. All other $x$ runs have a cell-corner time.
This private interval has length $P$.

For a ternary tree against either other type, put
$B=3^{\lfloor\log_3(P/10)\rfloor}$. Discard also the sites
whose first spatial coordinate relative to the tree corner
is divisible by $B$. Their volume is at most $C/B$ by counting
this coordinate. For every remaining site the tree makes a
positive first spatial move at some place strictly below $B$.
Once it reaches its final spatial line, the time left on it
is bounded by the sum of the remaining digits, at most
$B-1$. The time interval from $t-P$ to $t-\lceil P/2\rceil$
on the final line is therefore used only by the other path.
In all cases the chosen moving interval contains $L+2$ bonds
eventually and its transverse line has a coordinate varying
as described above.

Expand the square of the sum of these moving terms, using
two independent site variables, including equal sites. For
a fixed second site, its two paths have at most $C(1+j)$
straight runs. In each common cell, a coincidence with a
parallel line of either path fixes at least one coordinate
of the first site modulo its period. The volume of these
pairs is at most $C a(1+j)\le C aP$. Bound their integrand
by a constant. For all other pairs (4) applies using the
first site. Complex conjugation of the second term preserves
the estimates. The bounded total physical volumes then give
(3), since deterministic connectors have only the $C a$
quadrature error on the common cells. This argument takes
the expectation after the two sums, without a supremum over
link-dependent tests.

## 4. All source degrees and the original massless contacts

Let the limiting gauge variables be independent probability
Haar on the distinct subdivided edges. Keep the same variable
in every use of one edge. In source order take the exponential
with only the mixed entries (2). Use the sum of coefficient
variation masses on $W$, weighted by the exterior radii of
series §1. This gives these common limits.

1. For $0\le m\le1$ take the terms with equal numbers of
   ordinary and equation insertions, allowing all three paths
   in both lists. At zero mass apply [the undivided identity
   (1)–(2)](physical_gluino_equation_contacts.md) to the
   actual rows by multilinearity, or take $m$ down to zero
   at each fixed cutoff in the undivided polynomial. The
   scalar is $p_0$ on every field, including zero, before
   division by the positive $Z_0$. Terms with more equations
   than ordinary insertions vanish. The error in this norm
   for $\sum_{i\ {\rm tags}}r_i\le R$ is bounded by
   $$
     C_R\left[\left(aP+P^{-1}+\beta^{-1/16}\ell^{21}\right)^{1/2}
                          +q^{3/2}\beta^{-1/16}\ell^{20}\right],    \tag{5}
   $$
   now with $q$ the fixed number of observed intervals.
2. For $a\beta^{-1/10}\le m\le1$ take **all** terms with
   unrestricted equation paths and the four or six runs for
   ordinary rows. Add $C_R d^4\beta^{-1/50}$ to (5).
   The [ordinary estimate (3)](overlap_thermal_rows_series_dec23.md)
   uses only the uniform counting norm for equation test
   columns once their exact contacts are extracted.
3. With at most one ternary ordinary tag, all terms are
   still covered for $a\beta^{-1/20}\le m\le1$, adding instead
   $C_R d^4\beta^{-1/100}$. Indeed a pair using that row
   costs at most
   $C d^4[(a/m)\beta^{-3/50}+a\beta^{1/10}]$
   by projecting just the other end in [projection §3](overlap_thermal_rows_projection_dec23.md).
   Pairing the exceptional label with itself is forbidden by
   the exterior product. The same complement estimate applies.

For (5) both mixed exponents have norm at most $C R^2$.
Telescope their exponential series and apply (3) with
Cauchy–Schwarz to each entry separately. This costs at most
$C_R$ times the square root in (5) since the pair weights
sum to at most $R^2$. Pushing to $W$ cannot increase the
coefficient variation. Change the law of $W$ only for the
comparison polynomial by [gauge (2)](overlap_thermal_rows_gauge_dec23.md).
This proves the bounds for each deterministic list uniformly
in its length, and by exhaustion for countable summable radii.
The joint smooth tests of series §3 follow by its absolutely
summed Fourier expansion with the same $C^{6n+2}$ bound at
total degree $n$. The field-order determinant uses the minus
of (2) as in series (5). Edge subdivision is consistent by Haar
convolution, cell refinement by additivity of the integrals.
The ordered polynomial gives the same coefficients on deleting
unused tags.

For example let two four-run corners differ only in $x$ and
take real one-color tests in their common cell, with spin
pairing and integral normalized so that (2) is a diagonal entry
of the adjoint connector. Its limiting first moment is zero
and its second moment is $1/3$, by orthogonality in dimension
three. Two disjointly supported pairs in that cell can read
that same entry with zero cross pairings. Replacing their
two connectors by independent draws would lose the resulting
four-tag contact. All these terms are supported on pair
diagonals. The estimate does not control two unrestricted
ordinary ternary rows in the surplus, or the ordinary surplus
at zero mass.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
