# Estimates between consecutive physical spacings

## Uniform low tests through changes of order

Use the [common schedule](history.md) with initial order at
least 24. Fix this before taking the initial ratio, the
delay and the vacuum shifts. This leaves all earlier
lower bounds intact. Include the [extra initial stretches](vacuum.md).
We need two assertions at tops at most four even and
$9/2$ odd, for one simple summand.

* The separated bound of [the small box](short.md),
  with ten scaled profile derivatives per position, holds
  for any fixed finite number of separated singletons.
  This derivative count excludes any extra differentiation
  explicitly requested on the profile.
* The [Wick identification](wick.md) holds uniformly for
  at most six such inputs, up to the stated small error
  and the error of the terminal evaluation below.

Use any sufficiently large $q$ and
$a_{q+1}<r\le a_q$, with $\rho=r/a_q$.
Tests have fixed bounded supports and positive mutual
distances in $r$ units. In $a_q$ units the support
distances may decrease by $\rho$ and a profile derivative
costs a factor $\rho^{-1}\le L_{q+1}$. We give the
changes in the proofs since the uniformity in the initial
stretch is needed before passing to four-space.

Take $Z_q,P_q,K,\epsilon_q$ of [the interior estimate](short.md).
Across $[q-4K,q+4K]$ the ratios $x_s/x_q$ tend uniformly to
one. Indeed the step increment is bounded by
$C(1+\log x_s)^{1/100}$, $x_q\ge x+cq$ and
$x_q\le C_x(1+q)^2$. On this window take the largest of
the finitely many required ratios, post-ratio constants,
weights and inverse rates, denoting a common upper bound
by $B$. By [the delays](step.md) we may use
$B\le C(1+Z_q)^{1/10}$ for the individual choices, with
fixed powers of $B$ for their products. Constants for the
initial index count once in the prefactor. The initial
$Q_s=n_0$ is fixed. No bound on the number of order
changes inside the window is required. In particular
$$
 3^{v-u}\le M_{u,v}\le B^{v-u},\qquad
 P_q^{CK} B^{CK}
 \left(\max_{|s-q|\le4K} t_s+e^{-c b_{q-K}/B^C}\right)
                 \le x_q^{-1/4}.                                  \tag{1}
$$
Indeed the logarithmic expense is at most $C'Z_q^9$,
whereas $\log x_q=\exp(Z_q-1)$ and
$b_{q-K}\ge(\log x_q)^2/2$. Constants in these
inequalities are independent of the extra stretch.
The same holds for every $q$ of a fixed schedule at
any fixed list of tops, after increasing the onset to
have the needed derivative orders throughout the window.

For a single input the [inverse estimate](columns.md)
uses at most $M_{q,s}^{\bar w-4+.01}$, with the
factor $M_{s,t-1}^{-1/20}$ on the start difference.
This follows also for an arbitrarily long stretch
by using the per-step bound before any asymptotic
improvement. The weights $h_s/h_{s+1}$ on a diagonal
are included in this bound. Use the same $c_w$ as
in the small box. Each label requires at most two
derivatives for a singleton column and at most one
profile derivative in the enlarged space. After
evaluation on separated supports, no joined set has
a diagonal lift or requires a Taylor subtraction of
the joint test. Thus the product rule here needs
only the displayed per-position budget. The traversal
threshold $E_s$ of that estimate acquires a factor
$\rho$ above $q$, so the onset $K_0$ still costs
$C Z_q$ steps. The linear expense there is at most
$(C B)^{{C Z_q}}$ times the pre-ratio factors, hence
at most $P_q^C$. Below $q$ the per-child estimates
$C_j L_{s+1}^{-3}\le L_{s+1}^{-2.95}$ and the same
nonlinear induction give total $P_q^C M_{s,q}^{-2.9}$.
In particular $P_q^C$ absorbs every fixed power of
$\rho^{-1}$ on the indicated compact families.
This proves the array assertion with no restriction
on the length of the separated list. Large fixed
lengths enter the constants in the connected estimate,
not the linear exponent at each step.

For the second assertion the additive degree in
[the polynomial comparison](wick.md) is at most 18.
Take the minimum ratio at least $4(18+1)$.
Use the smallest kernel rate across the window for
the polynomial norm and the actual $L_{s+1}$ for
each change of root. The geometric path inequality
therefore holds at each step. The recovery of a
polynomial on a short support in (1) there requires
at most 18 link derivatives. It uses the formal
ordered slot coefficients before pairing, so no
additional derivatives are needed for their number.
The cost per step in (2) there is bounded by $P_q^C$
including fixed powers of $B$. The cut error, after
$3K$ steps, is included in (1) here. At each step
use the current stationary linear lift and the
occupied and empty projection of the actual child
and parent. The conditional identities for curl and
spin telescope with these two endpoints exactly,
also at a change in filter. The lift at a ramp uses
$h_s$ and $t_s$ in the reading. On all-open terms
the successive factors are
$(h_s/h_{s+1})^k(t_s/t_{s+1})^n$ for $k$ letters
and $n$ curvatures. Thus the diagonal factor at $q$
is still $h_q^k(t_q\sqrt{\beta_q})^n$ after the
replacement at $T=q+2K$. In the compact defect and
return calculation replace $L^{s-q}$ by $M_{q,s}$,
and use $C_j/L_{s+1}\le L_{s+1}^{-.99}$ in the
zero-reading step, with the inverse loss at most
$.01$. Summing a factor $M_{s,T}^{-.99+.01}$
gives the same $.9$ margin. The small start
difference beyond $q+K$ or below that level costs
at most $P_q^C3^{-K/20}$ after the upper separation
tail, using $M_{s,T-1}$ in the estimate below it.
The mesh in the final Riemann sum in $r$ units is
$1/(\rho M_{q,T})$. All inverse powers of the scaled
separations and the differentiation costs of this
sum fit $P_q^C$. The lower omitted numbers cost
$P_q^C3^{-2.9K}$. Together (1) and these errors
are below $\epsilon_q$ for large $q$. In particular
one may use the diagonal factor alone at these tops,
with a fixed multiple of $\epsilon_q$ in the final
answer. The proof of this last assertion uses that
a contraction of at most three constituents leaves
only a number or a forbidden one-letter invariant.

## Terminal estimates

In a fixed box with nonzero A limit the error
in restoring the lower arrays and the terminal
evaluation after the reference scalar exponential
is at most
$$
                  C_{D_0}P_q^C H_q^{-2.9},
      \qquad H_q=a_0/a_q .                                         \tag{2}
$$
Use the total estimate at zero and the absolute
vacuum bound there at this fixed box, divided by
its fixed lower bound. Include the scalar translation
correction by the one-label version on each translate.
The same proof bounds a product with an additional
fixed word $Y$ at positive distance, after subtracting
the product of means. To see the gain, first extract
the numerical exponential using the scaled labels
alone. Terms with all these labels exhausted by it
give exactly the disconnected product after also
centering $Y$. At a first join with $Y$ at level $s$
above a fixed onset there is a gain
$\exp(-c H_s^{19/20})$ from the fixed distance.
Below $q$ the incident scaled part has total norm
$P_q^C M_{s+1,q}^{-2.9}$, and the other inputs, all
steps down to zero and all possible first join
locations cost at most fixed powers of $H_{s+1}x_{s+1}$
per such term. Indeed a repeated linear factor
$C_jL_{j'}$ with step ratio $L_{j'}$ is bounded by
$L_{j'}^2$, and there are only finitely many joins.
The traversal sums those powers including $H_{s+1}^{2.9}$.
Above $q$ it pays the entire power $H_q^{2.9}$
and the singleton growth. At the finitely many earlier
steps use the total bounds. This proves (2) for
the connected difference too. It applies on the
fixed complex disk to unnormalized arrays in units
of $e^{u_0}$, after removing any terms involving
the denominator. No analytic motion of a continuum
field is meant.

Here is the bound when the period and extra stretch
both vary. Write $H_i^{[p]}=M-V_0^{-1}\log D_i^{[p]}$
for the vacuum deficit, where $p$ counts added
steps, $V_0=(n_0D_0)^4$ and $M$ is the common upper
constant. The superscript distinguishes it from
a spatial dilation. Fix $\ell=3^{-m}/2$ and take
a fixed $s_0$ with $\ell/a_{s_0}$ integral and
$b_{s_0}a_{s_0}$ sufficiently small compared with
$\ell$, uniformly in the stretch. This is possible
by $L_s\ge3$ and $n_0=32\cdot3^{j_0}$. There are
an even number of cells on each axis. Use link
planes at $s_0$ and supports in the middle of
one cell. On fixed separated measurements there
the bound is $C_\ell\exp((n_0\ell)^4 H_i^{[p]})$.
For scaled tests as above the error from the
numerical expansion within the cell, in unit
coordinates at $q>s_0$, is at most
$$
     C_\ell P_q^C H_q^{-14/5}
                      \exp((n_0\ell)^4 H_i^{[p]}).                 \tag{3}
$$
Here for the estimate of a centered product one
can center after applying the estimate to each
sublist, keeping a separate copy of the bound
for each use.

Indeed by [the reflection theorem](positive_limit.md)
and [translations](translations.md) we may use
these planes after the cutoff limit. For a fixed
period there are finitely many reflections and
fixed profiles. The replicated numerical polynomial
can be evaluated by the original finite-cutoff
arrays before taking their limit, stopping at
$s_0$. The estimates for the [cell calculation](short.md)
use only the lifts on and above this stop if we
subtract exactly the scalar increments there.
These increments at the reflected cells agree
by odd refinement and the equivariant shares.
Any fixed scalar correction of a singleton may
be included separately. In the uncentered tests
needed for (3) with variable deficit the current
is odd and the mass has nonzero charge, so those
singletons have no scalar correction. The loss
for a cell crossed by a scaled set is now
$M_{s_0,q}^{-14/5}$ up to a fixed $C_\ell$. The
traversal threshold can start at a larger fixed
level depending on $\ell$ and the list, because
the intervening finite matrix norms and the first
finitely many $L_s$ are bounded over all stretches.
The scalar cost of lower levels within the cell
is bounded by $C_\ell P_q^C M_{s_0,q}^{-2.9}$.
The terminal norm at $s_0$ costs a fixed constant
per cell by [the vacuum inequality](vacuum.md),
except for the factor $\exp(V_0 H_i^{[p]})$
for the whole period. Taking the cell root gives
exactly the exponent in (3). This proof controls
also fixed separated products at arbitrary mutual
translations on bounded-deficit families by
[the several-group calculation](tiled_jets.md).
For its use with unbounded stretches retain a
radius exponent two for singleton growth at these
tops, absorb each fixed finite power in the
traversal for separated joins, and drop all joined
diagonal lifts. There is no use of a bound uniform
in the length of the word.

For the physical component sum on the original
schedule on four-space the same bounds with a
fixed constant follow by [the lifted cell proof](short.md)
and [the positive normalization](normalized.md).
For instance in a comparison with $Y$ use the
product of the two cell weights, counting a
scaled cell only where that group occurs. A
connected term traversing $m\ge2$ distinct
cell and group pairs has cost
$\exp(-c(m-1)H_s^{19/20})$ above a fixed onset.
This absorbs the product of the step changes
$L_{s+1}^{C m}$ and gives (3) with a constant
on a bounded-deficit sequence and fixed cells.
At fixed $q$ first take the cutoff and the period
limits, as needed for the winding estimate.
The local scaled numbers are those of the
untwisted analysis before restoring the empty
multipliers. Hence the statement also applies to
an orbit sum paired with fixed separated spectators.
No sign of a single nontrivial return is needed.
