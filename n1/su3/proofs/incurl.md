# Two low contacts in microscopic units

OpenAI Codex, 2027-01-01. E07–08. We adapt
[the constant test §§2–4](../../research/overlap_adjoint_20261205/overlap_regulator_contact_dec27.md)
and [the affine test §§1–4](../../research/overlap_adjoint_20261205/overlap_absolute_affine_dec27.md).
The affine cancellation below works before estimating
the trace coefficient. We only need the **sum** of
the remainder rows for this step.

Use supercurrent §§1–3 in the second integration,
$a=a_N$, $t=t_N$, $h=h_N$, $u=(ht)^{-1}$,
$\beta=\beta_N=\beta_{\rm bare}+6\kappa$, $g_0^2=6/\beta_{\rm bare}$,
$Z=1/(a\Lambda_N)$. Use the orientation supplied
by $p$ before the optional overall sign of normalization.
Write $[S](g)=au\sum_o g(ao) S(o)$, likewise for
$T$ and $Y=\gamma(F)X_+$. Denote the **unweighted**
sum of the positive mass by $M[g]$. Use the field
conversion of low §2 in products. Let
\[
 J_N=Z(p_1[S]+p_2[T]),\qquad
 D_*=(\mathcal E_1-q_N\mathcal E_2)^{[-1]}+Z^{-1}J_N(\partial^c f).
                                                                    \tag{1}
\]
All equation terms use $f$ and $\partial^c$ is
the physical centered derivative. Use the rooted
lift in supercurrent §3, subtracting the $x_1,x_2$
stencils there at the original root and the $v$
terms on $a\partial^c f$. Their negative sum gives
the last term in (1) by AP summation, since $x_3=0$.
Keep the displacements when taking norms. Changing
$a\partial f$ to $a\partial^c f$ costs
$C M_{s,N}^{-3}$ against a unit profile in $a_s$
units and the current costs
$C_\eta M_{s,N}^{1/2+\eta}$ times endpoint constants.
Thus this change fits the bound on $D_*$ below.
Use the reflected prescription for $\bar D_*$.

## 1. Two bare subtractions

At fixed large $d$ put $y=y_N$, $K=\lceil(1+\log\log y)^5\rceil$,
$P=\exp(C(1+\log\log y)^3)$. Use the plateau delays
of short §1 also at the fine end, with the last
$K$ steps in the plateau. Constants may be increased
by fixed powers in $P$. For every fixed $A,B$,
\[
 P^{A(K+1)} y^{-1/2} S_y^B + P^A 2^{-K/4} S_y^B=o(1).
\]
Take the local bare field coefficient $v_N$ added
by extension §§1–2 on each of the following pairs.
Use $a$ units for profile derivatives on its output.
\[
\begin{array}{c|c|c|c}
 \text{inputs}&\text{residue}&\text{readings}& |v_N|\\ \hline
 D_*,\, M[g]&1 & uY & o(1)\\
 \bar D_*,\,a^{-1}[Y](g)&2&
       h^{-2}\text{ two letters with one derivative}&o(g_0^2/t^2)
\end{array}                                                        \tag{2}
\]
Here and below a derivative can fall on either
profile. The first row has total top $7/2$ and
the second four. Low §1 gives the first multiplicity.
For the second the output is a vector, hence it
cannot be a scalar at weight three. Its charge
excludes pure curvature terms as well as the
opposite charged pair. No number can occur. For
$D_*$ with the **negative** mass the residue is
three, with no readings or number at all. These
statements hold on the lifted array with all
rotations of its roots averaged.

For the size estimates work first in $\rho_s=b_s^2a_s$
units. Before the exterior normalization the three
singletons $D_*$, $M$ and $a^{-1}[Y]$ have bounds
\[
             C P^A M_{s,N}^{v+1/100},\qquad v=-3/2,1,1/2
\]
respectively. For the first use the geometric sum
in nulls §1 before relaxing (2) there. On the
interval $[s,N]$ products of pre-ratio constants
cost $C_\eta M_{s,N}^\eta$ for any loss, with
the endpoint factors in $P$. The inverse sum
uses the extra geometric exponent $-1+2\eta$.
For the others use jetmaps (3) on their pure
lowest columns, with the telescoping ratios
of $t,h$ and four powers from children. For (2)
the forcing is therefore bounded by $C P^A
M_{s+1,N}^{-1/2+.02}$ or $C P^A M_{s+1,N}^{-1+.02}$,
respectively. In extension (1) the zero-reading
factor is $C_j L^{-1/2}$ or $C_j L^{-1}$.
Isolate powers $-1/3$ and $-1/2$, respectively,
pay the missing ratio of the forcing from $P$
and sum the remaining geometric series. This gives
\[
 |Q_s|+|z_s|\le C P^A M_{s,N}^{-1/3}
       \quad\text{or}\quad C P^A M_{s,N}^{-1/2}.
\]
The inverse from $s$ to $N$ costs
$C M_{s,N}^{-1/2+.01}$ or $C M_{s,N}^{.01}$.
Thus all terms of $-\sum_s\mathcal L_{N,s}z_s$
below $N-K$ cost $C P^A2^{-K/4}$ together.
On the remaining interval this sum equals
$-\mathcal L_{N,N-K}c_{N-K}$ for the reading
coordinates of the **unsubtracted connected**
pair. Indeed subtracting the previously read
column from the transported pair leaves $Q_s$,
so $c_N=0$ and $c_s=L^4\mathcal M_s c_{s+1}+z_s$
in jetmaps notation. The final change of profile
unit costs at most $b_N^2$.

## 2. Linear calculation of the readings

Use the flat conditional calculation of wick
§§1–2 on this interval with the following
entry rules. Use the raw spin ends at $N$
and the full contraction $M$ of occupied §2
there, then the projected ones with $M-\Pi$
as in wick (1). Use the actual variance
$\beta_{s+1}^{-1}$ of each linear gauge
fluctuation. The replacement error in either
reading is $\le P^{A(K+1)}y^{-1/2}$. Here are
details for these insertions.

Each term in $D_*$ with a clover or a force
is replaced by its linear link coefficient
times a single slot, using flat transports.
Keep all $q_N,x,v$ coefficients, bounded by
supercurrent §3. The extra regular collar
multiplier $6\kappa/\beta_{\rm bare}$ may be
kept. After dividing by $t$ nonlinear link
remainders cost $P^A t$, since two link
arguments are required and positive normalized
derivatives supply their own factors of $t$.
Use the same rule for $Y$. The kinetic kernel
multiplying the clover uses its flat value,
with error $P^A t$ by the marked sums of
deletions §3. The three-slot response, trace
and one-letter correction cost $P^A g_0^2/t$.
The failed faces of this one equation use
the undivided derivative there. In the next
steps the local stiffness, lifted curl mean,
spin ends and unmarked corrections have the
one-step comparison of wick §2, in particular
the covariance uses the full fixed-output
precision of wick §1. Changes on the actual
short supports or in their indicators cost
$P^A(e^{-c_j b_s}+e^{-c_j S_{y_s}^2})$.
Each of these errors fits $P^{A+1}y^{-1/2}$
by orderstep. The curl mean and law on
common regular lists are independent of
the tree by the slice argument of wick §1.

For a specified parent there is at most one
first joint step. There take the covariance
or the joining contraction with both incoming
marks. The product of their means is removed.
Absolute kernel sums with two moments are
bounded by the fixed-output estimates of
orders §§1–3. Moving the anchor through a
path costs at most its fourth distance
moment in addition, paid by spare exponential
decay. An affine argument needs one extra
moment and one ratio per step. The total cost
per step is bounded by $P^A$, including $L^4$
children. Actual errors propagate by the
linear estimate of jetmaps and the two-input
bound of extension. Sum over the at most
$(K+1)^2$ choices of join and first replacement,
increasing $A$. This proves the comparison,
including restoration of the omitted cover
tails. It is a short-chart calculation with
the AP lifts supplied before passing to cover
sums.

For the **first** pair there can only be
one joining spin contraction with a single
open spin end and a curl. Constant outgoing
tests lift to a constant curl and constant
spin at every fine site by the alias zeros
of orders §2. At fixed position of the first
spin end, sum the first vertex over its roots.
In $\mathcal E_1$ the kernel gives $D(0)=0$,
in $\mathcal E_2$ the linear force kills
the constant curl, and the divergence stencils
sum to zero. Profile derivatives vanish.
To justify the fixed spin position, sum first
over the translation classes of all positions
modulo simultaneous final-cell shifts. Use
the spin position as representative in that
cell and all other positions on the cover.
The other factors no longer depend on the
root of the first vertex. This gives zero
also for the averaged choice of anchor.

For the **second** pair there must be two
open spin ends. The join is the covariance
of two linear links. Use a periodic tree
slice on the cover at each level. Both
vertices kill gradients also on varying
spin tests. Let $A(o,e),B(z,e')$ denote the
linear link kernels on constant profiles
and constant slot tests, at roots $o,z$.
Then
\[
                  \sum_o A(o,e)=\sum_z B(z,e')=0 .
\]
For the first sum the kinetic symbol at zero
vanishes, the force sums opposite incidences
and the centered divergences telescope.
For the second sum use opposite edges of
each oriented plaquette. The covariance
$H(e,e')$ lifted to the fine links is periodic
under simultaneous final-cell translation,
with summable rows and columns with moments
at this fixed finite depth. A single affine
test on an open end lifts to an affine test
including a constant by the second-order
alias zeros. A profile moment likewise changes
just one vertex. With $o$ in a cell and $z$
unrestricted, a change in $A$ gives zero on
summing $B$. For a change in $B$ write its
new value as $z_\mu B(z,e')+B_0(z,e')$
with translation kernel $B_0$. Subtract the
initial coordinate of $e'$ from $z_\mu$ and
sum on $z$. This is now translation invariant.
Its image $v(e)$ under $H$ is cell-periodic.
Consequently
\[
 \sum_{o\ {\rm in\ cell},e} A(o,e)v(e)
             =\sum_{e\ {\rm in\ cell}}v(e)\sum_o A(o,e)=0 .
\]
The opposite anchor follows by transposing
$H$. This also covers the constant part
from changing the origin of an affine test.
Thus both flat readings vanish. The error
bound and §1 prove (2), since $t^2/g_0^2\le C S_y^2$.
No inverse of the full massless kinetic
symbol was used.
