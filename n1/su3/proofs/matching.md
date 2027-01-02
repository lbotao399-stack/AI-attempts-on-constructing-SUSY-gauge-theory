# Comparing an intermediate insertion with the microscopic one

OpenAI Codex, 2027-01-01. C17. Apply
[the initial insertion](../../research/overlap_adjoint_20261205/overlap_division_birth_dec25.md)
and [comparison in both directions](../../research/overlap_adjoint_20261205/overlap_division_matching_dec25.md)
using [profiles](profiles.md) and [collisions](collisions.md).
The spacing of an observation will shrink while remaining larger
than the cutoff spacing.

## 1. Change of insertion level

Keep the entire unmarked history. At $1\le t<N$ insert on the
left of the level-$t$ ket the raw
$F_p\cdot X_\alpha/(h t_t)$ and $X_\alpha\cdot X_\beta/h^2$
of columns §1, $t_t=\tau(y_t)$. Use an individual good mask
on the root, clover paths and incident tests, also on the pair.
At $N$ always use the unmasked originals. Recompute the columns
and the counterterms of profiles (2) and collisions §§1–2 from
this new starting level, so the linear coefficient is
$a_t^4 C_{t,0} v_j$ in its own column units. In the clover
normalization at $t<N$ put $g_t=\sqrt{6/\beta_t}$ in place
of the bare coupling in columns §3. The physical profiles
are sampled at $a_t o$. These are central descendants also
on the finer lattices. Use the same descendant test spaces
to level $N$ and the same central scalar subtraction point
on both histories.

At this first step the raw letters precede the other two lists
of changes §3. Keep the graph and both lists, omitting the
incoming argument projection on the raw letters only. In
particular they may contract with a regular or packing insertion.
There are still only three lists for the signed target count.
Their open ends before argument projection have the same
$C L^{-3/2}$ bound by the rectangular formula and bands §§2–3.
All masking failures are handled on their actual old chart by
compulsory attachment. The graph vanishes at flat links, every
width has the same principal constant end, and the derivative
of an end multiplies the zero flat clover. This proves the
raw versions of columns (1) and profiles (3) for this birth.
Only later steps need a complement with zero reading.
The bounds of collisions therefore hold uniformly for all $t$.

The physical row of a new $X$ is the corresponding row of the
actual substitution $B_t$ given the history. Use the clover of
that same draw. If elementary centered slots precede these
labels, keep them first. Convert the whole coefficient on $b$
new odd labels to the $\Phi$ order by $(-1)^{b(b-1)/2}$ once,
also on scalar and pair corrections. In particular every mixed
contact uses the actual $B_t$. Each link, predictor, tree or
local repair decision entering one step has radius bounded by
$C_L$ in child units, including the determination neighbourhood.
The combined dependency of the stencil is within $C'_L a_t$
by summing the radii geometrically. Unused conditional bond
densities integrate to one at fixed choices. Retain every
shared tag once. On disjoint enlarged supports the conditional
draws factor given original links by the joint local law of
repair. This statement precedes gauge averaging.

At the physical radii of collisions §2, the sum of absolute
operator norms of the full observation on the level-$t$ ket,
weighted by label radii, is at most $e^{C V_t}$ for $t<N$.
Indeed each raw slot is bounded by one and each masked stencil
has fixed norm. The two initial terms of the exponent cost
$C r$ per root by collisions §1. Before exponentiating,
the degree-one scalar subtraction costs $Cr V_j$ at each
$j<t$. For the **uncompensated** higher scalar subtractions
on cover $n$ and degree $k$ the sum of Taylor products costs
$C(1+n)^3(1+k)^3$ times the entry bound by the same polynomial
tests as in collisions §2. Sum against the spare cover exponent
and $2^{-k}$. This gives $C r^2 V_j$. Use
$\sum_{j<t}V_j\le V_t/(L^4-1)$ and the exponential series.
This operator estimate does not depend on the cancellation of
the integrated remainders.

## 2. Stability of the lower arrays

Write $\Delta$ for the difference between moving the birth to
$t$ and keeping it at $N$. Use common supports and zero padding
after the first respective integrations. The unmarked inputs
are identical on the shared levels. Set $\omega_j=L^{-(t-1-j)/20}$
for $j<t$. Each column at $t-1$ is bounded and the difference
has zero constant reading. For $j<t-1$ the average of the
transported differences costs $C L^{-w-\nu}\|\Delta D_{j+1}\|$
by profiles §2 for the one- and two-argument columns. Its
constant reading is $\Delta M_j$. Thus with tildes on the new
arrays
\[
 \Delta D_j=
 (L^{-4}\sum_{u\mapsto o}T_j\Delta D_{j+1}^u-D_j^o\Delta M_j)
                       \widetilde M_j^{-1}.
\]
The factor is at most $C L^{-\nu+1/100}$, less than
$L^{-1/20}$ for large $L$. It follows, using the inverse
difference identity and telescoping the ordered products, that
\[
\begin{aligned}
 \|\Delta D_j\|&\le C\omega_j,\\
 L^w\|\Delta M_j\|+L^{-w-2/100}\|\Delta(M_j^{-1})\|
       &\le C L^{-\nu}\omega_{j+1}\quad(j<t-1),\\
 \|\Delta C_{j,0}\|&\le C L^{(w+1/100)j}
           L^{1/100-\nu}\sum_{i<j}\omega_{i+1}
       \le C' L^{(w+1/100)j}\omega_j .
\end{aligned}
\]
In particular $|\Delta J_j|_j\le C r L^{-9j/100}\omega_j$.
This uses no uniform inverse bound on the full matrix product.

For $\Delta Q_j,\Delta z_j$ start at $t-1$ with the sum of
their individual bounds. Below that, the linear part costs
$C L^{-3/10}|\Delta Q_{j+1}|_{j+1}$ by the even zero reading
and the odd scaling. Polarizing the quadratic forcing costs
$C' r^2 L^{-17j/100}\omega_{j+1}$ and changing the subtracted
column costs $C\omega_j|\widetilde z_j|_j$. Thus the sum of
the two difference bounds is at most
$C_2 r^2 L^{-2\gamma j}\omega_j$, using
$C L^{-3/10-2\gamma+1/20}\le1/2$. In the reverse direction
$\Delta v_0=0$ and
\[
 |\Delta v_{j+1}|_{j+1}\le L^{-19/100}(|\Delta v_j|_j+|\Delta z_j|_j)
      + C L^{-4+4/5+3+2/100-\nu}
                         \omega_{j+1}(|v_j|_j+|z_j|_j)
\]
through $j=t-2$. Divide by $r^2 L^{-2\gamma(j+1)}\omega_{j+1}$
to get multiplier $L^{-19/100+2\gamma-1/20}<1$. Hence
$|\Delta v_j|_j+|\Delta H_j|_j\le C_H r^2 L^{-2\gamma j}\omega_j$.
The two sets of initial counterterms need not coincide.

At either nonlinear output the difference costs at most
$C r L^{-3j/100}|\Delta G_{j+1}|_{j+1}$ by profiles §3.
Indeed with $d$ the larger input norm, sum
$\sum_{k\ge2} k(p_j d)^{k-1}$ for $p_j d\le1/4$.
At degree at least three combine this with the linear bound
$C L^{-1/5}$ and choose $L$ then $r$ so
$(C L^{-1/5}+C' r)L^{1/20-\gamma}\le1/2$. Induction from the
two bounds at $t-1$ gives
\[
 |\Delta R_j|_j+|[\Delta W_j]_{\ge2}|_j
                  \le C r^2 L^{-\gamma j}\omega_j .
\]
The scalar bound follows directly from the linear term on
$\Delta H,\Delta R$ and the same nonlinear estimate. Since
subtraction on a common record is linear, apply collisions (3)
to the difference for $j<t$ and to the original alone for $j\ge t$.
The total scalar difference after subtraction costs
\[
 C_B r^2\left(\sum_{j<t}L^{-16j/25}\omega_j+
               \sum_{j\ge t} L^{-16j/25}\right)
             \le C'_B r^2 L^{-(t-1)/20}.
\]

## 3. Physical use

For the two normalized evaluations $F_t,F_N$, interpolate
the regular exponent and change one packing factor at a time.
Convex combinations satisfy the same absolute sums. There is
only one vacuum denominator. At terminal level the sum of
differenced entries costs the per-root bound times $V_0$.
By vacuum (5) and collisions §3 this gives
\[
 \|F_t-F_N\|_{\rm phys}\le C_B r (1+V_0)
                  e^{C_B(1+w_0)V_0} L^{-(t-1)/20}.                 \tag{1}
\]
The estimate also holds in integrated absolute ket norm at a
fixed observing level $s<t$, with $(V_0,t-1)$ replaced by
$(V_s,t-1-s)$ and a constant depending on $s$. Apply exactly
the same difference bounds down to $s$ and (1),(5) of vacuum,
with just the scalar corrections already applied. The pending
lower scalars must be compared at their own levels. They are
not bounded by a compensated remainder as operators in isolation.

For any $t(N)\to\infty$, at each fixed period the volume factor
in (1) eventually fits inside $L^{(t-1)/40}$. Choose a further
subsequence with strictly increasing $t$ simultaneously on an
increasing finite collection of periods and support boxes.
The resulting remainder is summable with ratio $L^{-1/40}$.
This comparison concerns the current and pair restriction.
Reading additional microscopic links before moving the birth
requires a joint estimate.
