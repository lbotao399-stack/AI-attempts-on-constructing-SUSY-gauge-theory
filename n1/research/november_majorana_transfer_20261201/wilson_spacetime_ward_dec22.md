# Summing the Wilson current and the breaking when no equation hits them

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201, Wilson–Majorana C14
at E07, E10, E12, D02 and D03. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **e77fdbf7f94cf078c2657e5dc89205ca62dc325d**.

## 1. The odd number of transported triplets

Keep [the readings (1)–(3)](wilson_spacetime_readings_dec22.md).
We prove the remaining $q=0$ estimates with one current or breaking
front. The sign $(-1)^{d'k}$ in (2) there is the same for every
monomial of this front by odd parity. For each assignment and
Fourier entry write $O_*$ for the remaining ordered expression
including the Fourier matrices, the spectators after their $h$
contacts, the $p$ ordinary fields and all their transports.
Pull out the site weights and the deterministic paired contacts.
Thus $p+h$ is odd. The front is still complete.

Use [the projected forest (1)–(5)](wilson_spacetime_forest_dec22.md)
before expanding any local coefficient. The long part is negligible
at all the powers below even if every front site is counted separately.
At $p+h=1$ the short part is empty. At $p+h\ge3$, the short part
has total price for the other positions, including their weights
and (1)–(2) of the forest, bounded by
$$
                              C a^{7/2}\beta^D .                    \tag{1}
$$
Indeed with $h=0$ the exponent is $p/2+2\ge7/2$. With $h=1$
there must be at least two moving labels, and the floor improves
to $\lfloor(p-1)/2\rfloor$ in forest (4). The exponent is then
$3/2+p/2+4$. With $h\ge2$ it is at least
$3h/2+p/2+2(p\bmod2)$, which is at least $9/2$ under the
oddness condition. Polynomial factors in $1+H_0$ with
$H_0=\beta^{5/2}$ are included in $\beta^D$ here.

## 2. The current with its full spatial and temporal sums

For a separated test mode write $f$ for a bounded front profile
and use the current with weight $a^{1/2}$ per site, with the
original factor $1/g$ in the current. At fixed other data and
one short fused term call a time occupied if a remaining site
insertion, a local link or an active arm meets that slice or
either adjacent transition. Include both endpoints of each bond.
There are at most $C(1+H_0)$ occupied times. The classification
is independent of the position being summed in the front.
At each such time count the $C a^{-3}$ spatial positions separately,
expand the current in local leaves, and use the disjoint path
estimate as in forest §2. Even allowing overlaps, this costs at
most $C a^{-3}\sqrt\beta$ apart from the Fourier price. With the
front weight and (1) the total is bounded by
$$
                    C a^{7/2+1/2-3}\beta^D=C a\beta^D .             \tag{2}
$$

At each remaining time there is no static slot or other mark
on the current slice or its two transitions in the reduced
term. Use [the isolated current (1)–(3)](wilson_spacetime_current_dec22.md)
with $\|f\|_2\le C a^{-3/2}$ on that slice. Here is the estimate
on the **whole word** that permits this replacement. Split the
other paths and fixed local factors into disjoint arms as in
forest §2. Expand coefficients only at their ends and use physical
time transfer. Each path goes forward in time after reversal if
needed and spans less than $N$ times. Contract the temporal slots
as in [physical paths §1](wilson_holonomy_paths_dec21.md). Between
the two halves of an occupied slice, the spatial path maps are
contractions. The joint original rows there cost a constant per
row. Each unchanged cut contributes the product of its two Schatten
half norms, bounded by $Z_2^{1/N}$ by cylinder (2), including the
neutral value $\tau=Z_1^{1/N}$ at empty cuts. The current uses
one half on each of two empty cuts with their combined price
$\tau$ in the isolated-current estimate. Use the other halves
unchanged. Hölder gives, after division by $Z_1$, at most
$C\sqrt\beta\,\|f\|_2$ times the Fourier price, since
$Z_2/Z_1\le2$. We have used **no** spatial damping in this last
bound. The number of terms was already restricted by shortness.

There are at most $C a^{-1}$ times on the test support.
Thus the unoccupied times cost at most
$$
                    C a^{7/2+1/2-1-3/2}\beta^D
                                    = C a^{3/2}\beta^D .             \tag{3}
$$
For $\Lambda>H_0$ the crude fixed-site expansion preceding (2)
works at **every** time, retaining the exponential damping there.
This proves the remaining current bound. The proof of (2)–(3)
requires only sup control of the front profile on a fixed compact
support. In particular a central physical difference of a smooth
test mode divided by $a$ is allowed at the original first derivative
cost.

## 3. The odd derivation including all gauge dependence

Write the breaking test as $\xi^T C$ as in
[spatial Ward (3)](wilson_tree_ward_dec21.md), bounded with its first
physical derivatives after the Fourier weight in readings §2.
Extend it with the actual antiperiodic time law. Use
[the exact identity (15)–(22)](../stage30_20261124/wilson/ward/current_and_ward.md)
on each $O_*$ before taking any absolute values. With brackets
for the signed $Z_1$ reading and $\partial_\mu^c$ the dimensionless
centered difference the identity is
$$
 \begin{aligned}
 \frac{a^{-1/2}}g\sum_{x\ {\rm sites}}
             \xi_x^T C\langle B(x) O_*\rangle
    ={}&a^{-1/2}\langle Q_\xi O_*\rangle\\
       &+ a^{1/2}\sum_{x,\mu\ {\rm sites,\ axes}}
       \left(\frac{\partial_\mu^c\xi_x}{a}\right)^T C
                      \langle S_\mu(x)O_*/g\rangle .
 \end{aligned}                                                       \tag{4}
$$
The variation acts on every remaining factor, **including the
Fourier matrices for the observed links**. All site contacts and
neighbor shifts in (2) of the readings were taken before applying
(4). There is no variation of a removed slot. Indeed for $q=0$
the contraction identity gave that exact product of $B(x)$ and
the remaining expression. Thus (4) is used on a polynomial in
the original variables, not on a conditional inverse.

By (2)–(3) the current term in (4) is bounded by $C a\beta^D$
with the external position weights, including the full gauge
Fourier sum. For the left graded Leibniz rule in the first term
retain the original signs and apply projected forest §2. The
complete link variation of the short terms costs at most
$C g(1+H_0)$ in addition to (1). The gluino variation replaces
one slot by a covariant clover at cost at most $C/g$. Thus
their total after the prefactor is at most
$$
     C a^{-1/2}a^{7/2}\beta^D\,[g(1+H_0)+1/g]\le C a^3\beta^{D'}
$$
for some fixed $D'$. Increasing the Fourier powers in forest (2)
does not affect (1). The long part retains its exponentially
small bound also after the derivative. The determinant signs,
the chronological signs and all time ties are kept through the
calculation. Sum the absolute test coefficients with their first
derivative weight. This completes readings (1).

## 4. Scope

The full physical one-breaking estimate includes all $k,l$,
the corner contacts, the actual clover and hopping terms and
four-dimensional transports of nonshrinking physical size.
It also controls fixed products of the corresponding terminal
means at $b=3^j$. Indeed $b^{-5/2}=36^{5/2}a^{5/2}$
there, and the proof after separating the front allows bounded
indicator profiles on compact boxes for the ordinary and equation
positions. Gaussian noise contacts of the [successive kernels](../stage30_20261124/wilson/exact_blocking.md)
on finitely many cells are bounded deterministic contractions.
Restoring them only sums finitely many lower-degree estimates.
The scalar gauge density is bounded away from zero eventually
by [the cylinder density (1)](wilson_cylinder_sources_dec22.md),
so the sup estimates survive division by it as well.

The estimates use the original physical divisor on the specified
rectangles. They do not hold by this argument at equal sides
through the mass cap. Local spectators here have bounded lattice
coefficients. In particular another independently normalized
physical current, or a local polynomial with arbitrary negative
powers of $a$, is outside these estimates. Vanishing of the
single tested breaking throughout a bare interval does not
identify a tuned mass, a nonzero separated current or the
renormalized supersymmetry transformation. The unrestricted
physical hierarchy, its operator mixing and the Ward quotient
at $t=N/3$ remain open.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
