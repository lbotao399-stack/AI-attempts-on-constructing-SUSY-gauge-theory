# Replacing a product in a small ball

## Nonscalar terms including the central shifts

Use [the one-ancestor calculation](point_inverse.md)
at $M=H_q$. Take $n\ge2$ labels of tops $\Delta_i$
including any profile derivatives. Use compact tests
on a fixed ball about $o$ in $a_q$ units, with bounded
rescaled derivatives through the required finite orders.
For each occurrence multiply the original source by
$M^{4-\Delta_i}$, before its prescribed derivatives.
Work first before [the translation change](translations.md).
For the full index set $I_0$ and nonempty subsets $I$
put
$$
 b_*=\max(5,\lceil w_{I_0}\rceil),\qquad
 v_I=b_*+|I|_{\rm odd}/2,\qquad \theta_I=v_I+3/4 .
$$
Here $w_I$ is the [coincidence weight](collisions.md),
and $|I|_{\rm odd}$ in this formula denotes **parity
of the product** (zero or one). Choose an integral-one
test in a separate ball for each nonempty $I$, all
outside the original support ball and mutually
separated in rescaled units. Subtract one single
field of top at most $v_I$ from the exponent, with
that test, the ordered product of source variables on
$I$ and the coefficient $d_I$ determined below.
Repeated variables vanish. The correction is in the
same parity as the replaced product.

With $G_s(I)$ the nonscalar connected entries, there
are choices independent of exterior words such that,
for fixed $B$ sufficiently large and any fixed $\eta>0$,
$$
 \begin{aligned}
 |d_I|&\le C_\eta M^\eta,\\
 |G_s(I)|&\le C_\eta M^\eta
 \begin{cases}
 M_{q,s}^{B|I|},&s\ge q,\\
 M_{s,q}^{-\theta_I},&s<q.
 \end{cases}
 \end{aligned}                                                     \tag{1}
$$
In the upper range use rooted cost before regrouping,
and include also the regrouped estimate at $q$.

First take original sublists only. In [the mixed
bound](mixed_jets.md) the factor $H_s^{w_I-4}$
cancels the initial rescaling up to $M_{q,s}^{w_I-4}$.
When explicit test derivatives have been moved onto
a profile, the decrease of label weight pays exactly
for these derivatives. If still in a column, use its
assigned top on the divided test instead. All further
scaled derivatives cost fixed powers of
$1+\rho_s/a_q=1+b_s^2/M_{q,s}$, bounded by $P_q^C$
for $s\ge q$. The weight loss in the fixed-list
estimate can be arbitrarily small. Pure two-letter
paths use the separate relative-coordinate estimate
there. Their kernel integrals are taken before
restricting their anchor. At $q$ the sum of all old
roots uses just the regrouping count. Correcting
fields alone use the single-column estimate of
[the inverse proof](point_inverse.md) and the ordered
inverse above $q$.

For a pure linear central input of dimension $d$
move derivatives onto the profile. It acts by a Wick
shift, outside the diagonal recursion. To track its
support at level $s\ge q$, perform so far just the
shift by $K^{[t]}-K^{[s]}$ together with the corresponding
pairs among linear inputs. Retain the unused linear
letters as open vertices. This is exact by the
composition of Gaussian shifts, also with the signed
spin letters. A hit on a dimensionless open leg,
differentiated $j$ times in $\rho_s$ units, costs
at most
$$
 C_j a_s^d a_s^{4-2d} a_q^{d-4}
        (1+\rho_s/a_q)^j
             \le C_j P_q^C M_{q,s}^{-(4-d)} .
$$
For spin this uses the locally integrable kernel
and differentiates the test. For curvature subtract
its constant inside the relative integral and use
the first absolute moment $C a_s$ times one more
derivative, costing the additional $a_s/a_q\le1$.
The shift is closed at a curvature argument. An
unused linear vertex integrated on one $s$ cell
costs $C a_s^{4-d} a_q^{d-4}$ also. Pairs among
linear inputs are numbers. These statements hold
including derivatives on allowed edges, since the
estimate is for the dual test on the whole open
leg. No nonscalar high contribution loses support
outside the original ball enlarged by $a_s/8$.
Below $q$ one may simply use the usual Wick step
on the remaining vertices, with no counterterm
added for these shifts.

For mixtures of original and correcting fields
expand over disjoint correction sets. Treat all
remaining original positions as one group. No
starting diagonal joins it to any of the correcting
balls, or two different balls to one another.
At $s\ge q+K_0$ a joined term must traverse a
positive distance in $a_q$ units. The cover
exponential of (1) of [the separated estimate](short.md)
pays $P_q^C$ and any required power of $M_{q,s}$,
including the polynomial hit costs of the smooth
edges. A central shell link has range $a_s/8$ and
a recombination by $K^{[s]}$ is internal to an
already connected term. The additional factors
$M^\eta$ are kept outside, allocating smaller
losses among the finitely many inputs. The last
$K_0\le C Z_q$ steps cost $P_q^C$ including the
child sum with the lower field minimum $3/2$.
There are at most $n-1$ proper joins. This proves
the upper range in (1) after choosing $B$ above
all the fixed powers.

Induct in $|I|$, omitting its own correction until
all proper parts are fixed. Below $q$ use only
the single ancestor for this group. For two or
more proper parts the sum of their $\theta$'s
exceeds $\theta_I$ by at least $b_*+1/4$.
The connected forcing at $s$ therefore costs
$C_\xi M^\xi M_{s,q}^{-\theta_I}$ for every
$\xi>0$, since $P_q^C L_{s+1}^{\theta_I}$ is
absorbed in this loss. Use the bound on the
actual E-shell edges, including those between
different central vertices. A simple identity
with a central slot is still an input here.
Adding $d_I$ changes only the homogeneous
solution on this set. Apply (1),(2) of the
inverse proof, reserving the rest of $\eta$.
This gives (1) also in the lower range. The
argument uses the same estimates on the special
integrated vertices by choosing the ordinary
single ancestor at $q$ **after** their internal
integrations. For the following lower steps the
Wick expansion agrees with these integrals by
linearity and the same full pairings.

## Numbers and other returns

In this group subtract also all the remaining
numerical coefficients $N_I$ of the exponent in
the reference, including the original scalar
counterterms with their original Taylor centres
and the emitted numbers of the changed placement.
A number is never input to a later join. Use the
ordered list and the original field-order sign.
Write $X_o$ for the resulting full coefficient.
At fixed $q$ every $N_I$ is bounded independently
of the later cutoff and period. To check this,
expand on disjoint sets of correcting labels.
At fixed $q$ their physical conversion costs
a constant by [the column bounds](short.md)
and the one-field solve. At and above $q$ use
the summable scalar remainder of [the source
construction](source_limit.md) on the resulting
sublists, with the prescribed cycle rule on
complete pure cycles. For a linear shift its
full smooth norm is bounded at fixed $q$ by
[the mixed bound](mixed_jets.md), as is the part
left at $q$. For the pending original subtractions
below $q$ the possible roots at cover $n'$ cost
$C_{q,s}(1+n')^4$ at each of the finitely many
steps, using the original placements. For new
lower emissions use (1). The required boundedness
is of these compensated sums, without a uniform
bound on individual ultraviolet counterterms.

The same $d_I,N_I$ work on actual returns. Here
are details of the loss in (1) on changing the
sheet. On short terms the whole identified
transport and the coefficients agree. On a
changed term at step $i$ there is a factor
$$
        C(1+x_i H_i)^C\exp[-c(n_i/b_i)^{2/3}]
$$
by [the winding estimate](sectors.md). At and
above $q$ it pays also the full fixed powers of
the microscopic rescaling and of $M_{q,i+1}$.
For a change propagated down through one group
at $s\le i<q$ one can use the crude bound
$C M_{s,i+1}^{C}$, with no reading zero.
Indeed a single input costs at most a fixed power
of the ratio and each split has at most $n$ parts
with at most $n-1$ proper joins on the whole tree.
The delayed polynomial hit costs use the spare
loss in (1). Relative to the desired
$M_{s,q}^{-\theta_I}$ the extra factor is at
most $M_{s,i+1}^{\max_J\theta_J}$ by the same
inequality on the sums of the exponents.
For the changed scalar emission retain this factor
all the way through level zero. The total loss
is finite uniformly, since
$$
 \sum_{\substack{i\ge0\\\mathrm{levels}}}
 H_{i+1}^{C'}(1+x_i H_i)^C e^{-c(n_i/b_i)^{2/3}}
                         \le C'' .
$$
The central local differences of the shells
are identical on the lifts. Fixed harmonic or
period images in the remaining smooth pairings
are legs at the bottom. Pure closed bivalent
cycles internal to this group have the same
actual period kernel on the surviving returns.
Indeed the action on the centre is trivial
there and the reference also uses this **same
period**. The nontrivial central returns were
removed on each fixed list by their vanishing
absolute cost before increasing the period.
Thus the extra numerical terms on the other
returns are covered by the lower estimate at
zero, with a new arbitrarily small loss.
These comparisons do not select a number or
a different correcting profile per sector.
