# Local error terms against a time-summed magnetic insertion

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana
C14 and C18 at D01–D04 and E10. Human operator Li Botao.
OpenAI Codex GPT-6 /root, 23 December UTC.
[Task and input](wilson_magnetic_time_target_dec23.md).
Use the domains of [plane §1](wilson_magnetic_plane_dec23.md).

## 1. A fixed fermionic patch on the long cylinder

For fixed local polynomials in **unscaled** gauge links
and the original gluinos the fixed-displacement limit, in
a rooted frame, uses identity links and free Wilson Wick
contractions $D_W(m;1)^{-1}C^{-1}$ in infinite volume.
Here one may pass to any converging subsequence of the
masses and use their limiting value. Only invariant scalar
readings or the averages of open components under a common
root rotation are meant. On the cube this is already the
[local limit (1)](../joint65_20261211/wilson_patch_limit_dec12.md).
We give details on the cylinder, including a reason the
constant mode does not remain.

Use the bounded-interval estimates of
[the cylindrical patches §§1–2](wilson_electric_patches_dec23.md).
At each fixed displacement two paths between the same
vertices agree in the limit in any such reading, by
sorting the closed walk and extracting one unscaled
face difference, at cost $O(\sqrt h)$. The same applies
to removing unscaled loops. Transport the rows to a common
root. The unscaled components at any finite list of sites
are bounded uniformly **in the limiting displacements**:
use temporal gauge, a vertical line to each time followed
by a spatial path at that time, and the coherent bound
[spatial lift (1)](wilson_thermal_lift_dec20.md).
Indeed the path coefficients are orthogonal. Between
different insertions multiply the unrestricted transfer
on the reachable space as in [the cylinder (1)](wilson_electric_cylinder_dec23.md),
with one neutral exterior projection. The product of norms
of all unmarked halves in units of $Z_1$ is bounded by two.
The row bound is uniform at any coincident times as well.
The same proof for one gluino position averaged with
equal weights on $D^3$ spatial sites of one slice costs
$C D^{-3/2}$ by its row norm. Here $D$ is fixed first.

Extract simultaneous limits on the countable set of
finite component words by further subsequences. With the
first fermion position free, the original ordered equation
identity [contacts (3)](wilson_critical_products_dec21.md)
for one equation gives the free Wilson difference equation
on these limits. Each covariant neighbor step concatenates
to a path that may be replaced by the chosen neighbor's
path. The contact at a later position has its actual
permutation sign and $+C^{-1}$, with identical transports
canceling. Thus by induction on the number of rows, the
difference from the free Wick prescription is a bounded
solution of the homogeneous free equation. The empty
reading after removing loops is the scalar identity.
The limiting real mass lies in $[-1/2592,1/2592]$.

On the momentum torus the product of the free symbol and
its adjoint is the scalar
$$
  \left(m+\sum_{\alpha\ {\rm axes}}(1-\cos p_\alpha)\right)^2
                      +\sum_{\alpha\ {\rm axes}}\sin^2 p_\alpha .
$$
It has no zero unless $m=0$ and $p=0$. The free inverse
has integrable bound $C(1+|p|^{-1})$, uniformly in the
mass near the zero, by the sine terms, and is uniformly
bounded on compact subsets away from zero. Its Fourier
coefficients decay at infinity. A bounded homogeneous
solution has distributional Fourier transform supported
at that single possible point. Its inverse transform is
a polynomial and hence constant. Average in the first
spatial position on the indicated $D^3$ sites. The free
average tends to zero by decay and the actual one by
the row bound. Let $D$ increase after the cutoff limit.
This kills the constant and proves the assertion. Neither
the inverse nor an antiperiodic gap for the actual field
has been used.

## 2. Spectral weight of an adjoint error

In physical time take a fixed-width column $A$ of
[electric tail §1](wilson_electric_tail_dec22.md)
with a single adjoint at $o$ and the neutral input.
It can use unscaled links and a fixed number of scaled
face differences $\sqrt\beta(U_f-1)$ on fixed paths.
Also allow a separate type of column using unscaled links
and an even number of **unscaled** original gluino rows
without scaled faces, in the original coherent ordering.
For either type
$$
 \|A\|_w\le C,\qquad
 \lim_{\delta\downarrow0}\limsup_N
       \|\mathbf1_{\{r\ge1-\delta\}}A\|_w=0,\qquad
                     \sqrt h\,\|A\|_{-1}\longrightarrow0.          \tag{1}
$$
The restricted norm uses $r\le1-\kappa h$ as in plane §3.
For gauge columns the first two assertions are exactly
electric tail (1), with the cylinder patch input there
replaced by [cylindrical Wick limits (3)–(4)](wilson_electric_patches_dec23.md).
For a fermion column the centered adjoint uses the reversed,
reflected ordered slice polynomial by [the coherent map
(8)–(10)](signed_pressure_dec12_inputs/source_transfer_theorem.md).
At a shared endpoint two separate coherent images need not
multiply into one insertion. Pad the column by a transfer
on each side so that its reflected square and all positive
moments have **distinct marked slices** on the two sides.
This is sufficient here and all uses of a fermionic error
below use those padded columns. Equivalently, for a
one-slice bounded centered matrix one can bound its norm
directly and use only strictly positive separating lags
for its second assertion.

At any fixed sufficiently large positive lag the reflected
square with its intervening adjoint line is a single
unscaled word of §1. Its limit goes to zero as the lag
increases. In fact each isolated endpoint transforms as
an adjoint, with zero free mean, so every nonzero free
Wick term contains at least one contraction joining the
ends. That contraction decays by the integrability just
proved. Applying the nonnegative moment estimate of
electric tail (2) proves the second assertion for these
columns as well. For the third, on $r<1-\delta$ use
$h/(1-r)\le h/\delta$, and on the remaining part of the
restricted range use $h/(1-r)\le1/\kappa$. Take the same
successive limits. All these statements hold also for
interval reversal.

## 3. Sum of the error rather than the sum of its pointwise bound

Let $M$ be the scaled magnetic clover of plane §1 at the
spatial and temporal origin, with its free adjoint.
For an insertion $A$ as in (1) at time $t$ join the two
adjoints by a vertical line at $o$, using an endpoint
path inside the fixed interval of that insertion. Allow
either orientation. Put $b=3^j$ as in transport §1.
For bounded deterministic scalars $a_t$ of modulus at most
one, whenever the finitely many overlapping readings are
bounded by the fixed-patch theorem,
$$
           \sqrt h\sum_{\substack{|t|\le b\\{\rm time\ lags}}}
              a_t \langle A(t)\cdot M(0)\rangle
                           \longrightarrow0 .                       \tag{2}
$$
Here the dot includes the stated transport. For each
sign of $t$ and disjoint intervals the expression at that
lag is the weighted pairing of columns with an intervening
$\mathcal R^s$, $s\ge0$ the gap length, as in electric
tail (2) and [time (4)](wilson_electric_time_dec22.md).
The column $M$ has no time width. The gap length increases
by one per further lag. At $r>1-\kappa h$ all moments
in use cost $\mathfrak e_N$ by the adjoint gap and (1)
of transport, the latter valid by the bounded-interval
expansion. On the remainder, sum the nonnegative geometric
series and apply Cauchy–Schwarz. The absolute sum after
multiplication by $\sqrt h$ costs at most
$\sqrt h\|A\|_{-1}\|M\|_{-1}$ per orientation, tending to
zero by (1) and plane (3). At each overlap use the original
joint coherent polynomial and the bounded patch estimate
before multiplying by $\sqrt h$. The patch bound in
[the cylinder §§1–2](wilson_electric_patches_dec23.md)
allows both scaled faces and coherent rows in this bounded
interval. This proves (2), including the sum with separate
absolute values on the integrated coefficients.

An unscaled plaquette difference multiplying another
scaled face in a single endpoint therefore costs $o(1)$
even **after** the lag sum. The same holds for the
$\sqrt h$ times a fermion bilinear in the link equation.
A pointwise error $O(\sqrt h)$ per time would not imply
this result on a physical interval.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
