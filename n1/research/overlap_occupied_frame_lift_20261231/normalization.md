# A common physical selection and the normalized estimates

This is a reapplication of the all-four-antiperiodic estimates to the
[reassembled transfer](assembly.md). The input here includes the
physical positivity, fixed-side nonidentity, original gauge estimates,
heat reflection theorem and measured path estimates of the cited
sources. No assertion about a periodic spin axis is used. The corrected
analytic comparison applies to the existential selection in the ledger.

## 1. An extraction independent of the short labels

Here is a way to make the choice of target insensitive to the allocation
of short constants. Use it **only for analysis of the integrated vacuum**.
Leave Reset (7), the gas and its subsequent inputs exactly as calculated
in [feedback](feedback.md). For $V_s=(n_0 3^i L^s)^4$, define

$$
 \ell_s=(R_s)_\emptyset(1),\quad
 \bar u_s=u_s+\ell_s,\quad
 D_s=e^{-u_s}\mathcal Z,\quad \bar D_s=e^{-\bar u_s}\mathcal Z .
$$

The subscript on the regular logarithm means its empty exterior
coefficient. At the bare end use the same convention with Startup.
The regular bound at the identity gives $|\ell_s|\le a_s' V_s$,
where one can take $a_s'=w(x_s)/1000$ after the fit and the
startup bound at $N$. In particular $\sup_{i,N,s}a_s'<\infty$.
Indeed every regular coefficient is counted once at its own anchor
and the weights are at least one. This assertion refers to the
**final regular sum at that stop**.

At the identity all external repair choices are inactive, the
exceptional packing is one, and the reference line projection kills
each nonempty relative word. Hence, with $A_s$ the full line
projection there and $S_s$ the complete external action,

$$
 e^{\bar u_s}= A_s(1)\exp\{S_s(1;\beta_s)+I_s(1)\},\qquad
 D_s=e^{\ell_s}\bar D_s .                                            \tag{1}
$$

Use the exponentials on the complex disk. They avoid an arbitrary
choice of logarithm. Formula (1) has two consequences.

* For the same column, physical parameters, transformations, stationary
  reference and fully integrated fine inputs, $\bar D_s$ is common to
  every exact representation. In particular, on the real line a
  lower bound on $\bar D_s$ transfers to *each* correct representation
  with its own loss $a_s' V_s$ in the exponent. A single selection is
  enough even for a collection of such descriptions indexed by a
  continuous parameter. A uniform comparison constant across that
  collection requires a common bound on $a_s'$.
* At consecutive resolutions $\bar u_s-\bar u_{s+1}$ differs from
  Reset (7) by $\ell_s-\ell_{s+1}$. A telescoping comparison of
  normalized values on the same history therefore costs only its
  endpoints. In particular one should not sum $V_j e^{-c S_{x_j}^2}$
  over the fine levels to compare two final extractions. Those terms
  need not even tend to zero as $j$ grows.

This proves a representation-independent selection principle for
valid expansions. It supplies no estimate of an undefined earlier
mixed-frame inverse or a long remainder calculated from it.

## 2. Proof of the lower bound with this convention

Vary the target as $x_*=x+R_x z$, with
$R_x=x/[8(1+\log x)^{30}]$ and $|z|<1$. Write $\bar D_{i,N}$
for the terminal $\bar D_0$. Holomorphy follows from feedback and
the uniform regular sum. [First boxes (1)](../overlap_adjoint_20261205/overlap_division_small_dec24.md)
gives $|\bar D_{i,N}|\le e^{M V_0}$ after adding the fixed identity
cost to $M$. Its first-period lower estimate (5) also transfers
with a fixed enlargement of $A_0$. To check the hypotheses, choose
$n_0=32\cdot 3^{j_0}$ between $C_L b(x)$ and $3C_L b(x)$ after
the common delays. For $L=3^{k_0}$ and $0\le i<k_0$, the momentum
shell count in [Hierarchy §3](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) has
$|p|\ge2\pi/n$. The regular relative error on the weak neighborhood
is at most $\exp[V_0(w(x)/1000+C_{L,h}/x)]-1\le1/2$. The remaining
Haar mass and free line bound are respectively at least
$(c_1 x^{-3})^{4V_0}$ and $(c'/(2n))^{6V_0}$. The original
nonnegative marginal on the complement is unchanged by (4) of
reference and positive real compensation. This argument applies
only at the first $k_0$ exponents.

For the period step compare $(i,N)$ to $(i-k_0,N+1)$, priming
the latter. The lattice at $s$ is identical to the one at $s+1$
in the primed description, including bare width and spin signs.
Use the restricted input of [Periods (1)](../overlap_adjoint_20261205/overlap_division_periods_dec24.md).
The local wave radii at adjacent arguments differ by a factor of at
most two. Both solutions lie inside both uniqueness disks, since
the fitted values have size at most $3r_z/32$. The complete common
line and the two-excitation coefficient agree successively from
the fine end by [feedback §3](feedback.md). This uses that the
raw column has no dependence on the fine independent repair frames
or on running threshold decisions. In particular the full physical
partitions agree, and (1) gives $\bar D_0=\bar D'_1$ on these data.
The additional step costs at most
$C_{L,h}(1+\log x_1)V'_0+a'_0V'_0+a'_1 V'_1$ with the corresponding
primed allowances. Thus for every real $|y|\le1/8$ there is a real
$|t|\le1/4$ with

$$
 \bar D_{i,N}(t)\ge e^{-B V_0}\bar D_{i-k_0,N+1}(y)                   \tag{2}
$$

for fixed finite $B$. No comparison of the two short coefficient
lists or of probes at a fixed physical separation has been made.
The strip estimate in Periods §3 has $\theta>L^{-4}$.
Choose $A\ge A_0$ with $\theta(M+A)>M+B+A/L^4$. Induction in $i$
simultaneously for all $N$ gives
$\max_{|y|\le1/8,\ y\ {\rm real}}\bar D_{i,N}(y)\ge e^{-A V_0}$.
Indeed (2) supplies the value at $|t|\le1/4$ that contradicts the
strip bound if this last inequality fails.

Use compact extraction on $|z|\le9/10$ diagonally in all fixed
periods. For the resulting functions $\bar D_i$, the zero-count
and Harnack argument of [Target §1](../overlap_adjoint_20261205/overlap_division_target_dec24.md) gives

$$
 \int_0^{1/8}\left(M-\frac{\log\bar D_i(t)}{V_0}\right)\,dt
               \le \frac{4(M+A)}{\log(3/2)}.
$$

The integrand is nonnegative. Fatou gives finite lower limit of
the deficits almost everywhere along any prescribed increasing
period sequence. Intersect the full-measure sets for the required
countable family, exclude zeros at fixed periods and use the
same fitted bare response for the exclusions of
[Fitted calibration §§2–4](../overlap_adjoint_20261205/overlap_fitted_calibration_dec25.md), at **both**
distances. This is one choice of displacement. Select periods of
bounded deficit from the prescribed sequence. At each selected
period, all sufficiently late depths in the common extracted sequence
then have $\bar D_0\ge e^{-\bar w V_0}$ by uniform convergence.
By (1), increase the constant to $w_0=\bar w+\sup a_0'$. Summing
Reset (7) only from zero up to the stop gives, for every $j$,

$$
 -V_j^{-1}\log D_j
 \le w_0 L^{-4j}+
       C_{L,h}(1+\log x_j)/(L^4-1).                                 \tag{3}
$$

The onset can depend on the period. This construction uses the
original symbolic choice of physical data. It does not assert that
an arbitrarily preassigned numerical target or subsequence works.

## 3. The heat comparison needs two separate fits

Fix the four spin signs on both histories. Use the same prescription
for $X$ and the same external tags, supports and coefficient placements
on every common step. At the heat startup use the whole raw pair
factor and [Heat (5)](../overlap_adjoint_20261205/overlap_gram_heat_dec25.md). On later heat steps use
the residual $E+vU$ including both even charges. Keep the ordinary
and heat scalars separate. These changes call for checking the wider
disk of [Step §§1–2](../overlap_adjoint_20261205/overlap_gram_step_dec25.md), since the small unmarked
ball in feedback alone does not cover that disk.

Write $W_j=w(x_j)+2^{-(N-j)}x_N^{-1}S_{x_N}^K$ as in Step (1).
Here $K$ is its fixed power, and $W_{j+1}\le2 W_j$.
On twice the normalized trial radii the incoming corrections cost
$O(W_{s+1})$, with $|v_{s+1}|\le2 L^{-3/2}W_{s+1}$.
The raw startup list uses [columns §1](columns.md). At the remaining
levels discard equal signed labels after multiplying the exponent
and before decorating, including the extra pair stencil. The
reassembled comparison is even and charge zero modulo four.
It acts on both even charge sectors. A seed still pays (2) of
assembly. Since $W_{s+1}\le2x_{s+1}^{-1}S_{x_{s+1}}^K=o(g)$,
the two connected estimates retain their small ratios. Away from
a seed the principal pair reading is that of the unaltered stencil.
Its leading $L v_{s+1}$ uses $L^4$ preimages and two open ends,
with error $O(|v_{s+1}|)$ by the one-power gain. The neutral
adjustments have zero signed pair reading. This supplies the
input to Step (3), including the subtraction **inside** the pair
estimate,

$$
 \|E'\|+\|E'-v'U\|+h^2|z_s|+(t')^2|\Delta_s|
       \le C(W_s/L+L|v_{s+1}|),\qquad
 |v'-Lv_{s+1}|\le C(W_s/L+|v_{s+1}|).
$$

Use Step's first-integration bound with $K$ chosen before delay.
The contribution $2^{-(N-s)}S_{x_N}^K$ to the coupling shift
is retained in the sum of
[Comparison trajectory (3)](../overlap_adjoint_20261205/overlap_gram_trajectory_dec25.md).
For the pair update divide $v_s-(v'_s-Lv_{s+1})$ by $L$.
Cauchy's estimate on the common lists and (3) of that note give
the normalized Lipschitz factors $1/64$ there. Below the first
integration these maps are identical for both fits, even though
their arguments differ. If $e_j$ is the maximum normalized
difference at level $j$ in (2) there, and $D=\max_j 2^{N-j}e_j$,
a neighboring update costs at most $D/32$. The coupling sum uses
$2^{s+1-j}\le1$ for $s<j$. At $N,N-1$ the unit balls give the
bound four. Thus $D\le\max(4,D/32)$, and the wave difference
has the additional factor $W_s/h^2$ of (5) there.

Subtract the two *separately compensated* densities at a stop.
The common unmarked reference and the disjoint branch tests give
the cost $2^{-(N-j)}e^{C(1+x_j)V_j}$ for their difference by
[Division (1)](../overlap_adjoint_20261205/overlap_gram_division_dec25.md). The extraction scalars
do not have to be close. Use (3) above to bound the physical
denominator, and the same difference to put the integrated heat
denominator within one half of the compensated physical one. On
the resulting onset the divided difference costs
$2^{-(N-j)}e^{C' A_j}$, $A_j=(1+x_j+w_0)V_j$. No pointwise
division by a Pfaffian or a vacuum coefficient occurs.

## 4. Returning both births and removing the volume

Let $t=\lfloor(\log_L\log x_N)/8\rfloor$ and fix the observation
level $s$. Two comparisons are needed, with different conventions.

* For the comparison between the heat and physical histories at $t$,
  apply the **same physical insertion operators** at $t$ on both.
  Only the respective unmarked histories, kernels and waves vary.
* To compare physical births at $N$ and $t$ use the **two**
  column sequences from their respective starting stencils on
  the same corrected unmarked background. Their numerical $M_j$
  need not agree. At $j=t-1$ both normalized columns have the same
  constant reading. For $j<t-1$ the common $T_j$ on zero-reading
  differences costs $C L^{-w-\nu}$ by columns §2. In particular
  $\Delta(M_j^{-1})=-\widetilde M_j^{-1}\Delta M_j M_j^{-1}$
  and the difference of normalized columns costs at most
  $C L^{-\nu+1/100}\|\Delta D_{j+1}\|$. The common zero-extended
  placement of lifts and subtractions is linear on each record.
  Hence [Matching (1)–(12)](../overlap_adjoint_20261205/overlap_division_matching_dec25.md) applies
  with $\omega_j=L^{-(t-1-j)/20}$, including the forward difference
  of the degree-two remainder, the reverse preimage difference
  and all scalar differences. Both births are divided by the same
  integrated physical vacuum.

For clarity, the volume removal uses the actual marked estimates
on **all** tile arrays. Use the tiles and blanks in
[Radius §§3–4](../overlap_adjoint_20261205/overlap_ap_radius_dec25.md), with one budget per tile.
At level $l$ the number of intersected tiles, weighted by profile
shares, costs $C(1+n)^4(1+l)^8$ at cover $n$, and its square for
pairs. Two spare cover exponents pay the $n$ factors. The two
evaluated low orders cost $Cr(1+l)^8L^{-9l/100}$ and
$Cr^2(1+l)^{16}L^{-8l/100}$ by columns §3. The higher-degree
contraction there is unchanged after increasing its fixed constant
for these two polynomial losses. Cross-tile diagonal corrections
vanish. For the corresponding separated evaluated supports,
$1\le C(1+n)^5 b(x_l)^5 L^{-5l}$. The total scalar above $s$
is bounded by

$$
 C r^2 V_0\sum_{l\ge s}
 \left((1+l)^8L^{-11l/25}+(1+l)^{10}L^{-46l/25}\right).
$$

The pending subtractions below $s$ cost $Cr\sum_{l<s}V_l$,
including the linear identities. Equation (3) then gives the
absolute bound $\exp(C_s V_s)$ for the normalized physical
reading. The operator sum at $t$ costs $\exp(C V_t)$. For
the further gauges telescope their probability kernels and
replace output rows one at a time by the alternating evaluation
bound of Division §2. These are the original rows of the physical
and heat fits on a common history. Reference (4) changes none
of their actions. Including the divided error yields
$2^{-(N-t)}\exp(C' A_t)$ uniformly over the tile arrays, as
in Radius (4). This is at most one at a common onset per
selected period, since $L^{4t}\le\sqrt{\log x_N}$.

Now apply the plane and buffer reflection inequality on the heat
integral itself. Every selected word retains its original order
and the two halves use the same draw on overlaps. Give each of
$k$ prescribed labels share $1/k$ in each occupied tile.
After dividing by $(8k/r)^k$ the heat array bound is
$\exp(C_s' V_s)$. Stopping the randomized half reflections
of [Tiles §2](../overlap_adjoint_20261205/overlap_volume_tiles_dec25.md) produces the full array
with probability $1/M$ for $M$ tiles and otherwise the unit
reading. The count of occupied tiles is a bounded martingale
and the doubling of the longest constant run gives almost sure
termination on each finite circle. Iterating the logarithmic
inequality with the uniform upper bound on unresolved paths
gives $C_s' V_s/M$ in the logarithm. A vanishing initial
reading needs no logarithm. Since $V_s/M$ is fixed at fixed tile
and resolution, the single-tile physical bound is
$2\exp(C_s' V_s/M)(8k/r)^k$, using the divided comparison once.
Taking the supremum over Borel multipliers separately in each
coefficient gives variation. The subset weight sum is at most
$1/k!$, so $\eta\le r/(16e)$ makes the remaining degree sum
geometric. The empty power is one.

For the birth difference the fixed-period factor times
$L^{-(t-1-s)/20}$ is at most a constant times
$L^{-(t-1-s)/40}$ after the period onset. This proves the
application of Radius (1) on the same selection. Exponential
volume costs have been used before the tile root or absorbed
in the onset. They do not multiply the local conclusion.

## 5. Scope of the measured continuation

The measured tower uses the actual ternary paths, spin lifts,
contacts and one joint noise law, including the open output.
On an arbitrary incoming polynomial reference (4) is the same
linear operator before projection. It therefore preserves the
measured conditional integral coefficient by coefficient when
its insertion and overlap arguments are fixed. When the insertion
uses a fitted column the very same column from (2) of
[columns](columns.md) must be used throughout that experiment.

In [Measured §2](../overlap_adjoint_20261205/overlap_ap_measured_dec25.md) the elementary rows use
the actual discrete table. [Raw §§1–3](../overlap_adjoint_20261205/overlap_ap_raw_dec25.md) acts on
the original undivided polynomial. Their errors
$C_R y^{-1/100}$ and $C_R a^{\varepsilon/4}$ precede the
projection to gauges. In [Graphs §§2–4](../overlap_adjoint_20261205/overlap_ap_graphs_dec25.md)
the other inputs affected by the auxiliary calculation are the
normalized open density at $t$, the birth operator sum, and the
two-birth error before projection. They have just been supplied
on the corrected history. The Haar replacements, tick runs and
the incidence rules on the physical graph see the same measured
paths. In particular the error in Graphs (2) still has the factor
$(1+y^{13})K_t'e^{C V_t}y^{-30}$ and fits $Cy^{-10}$ on that
onset. The leading open ket is evaluated on the prescribed local
arguments. No bound for the norm of the entire leading ket in
growing volume is used.

Consequently [AP Continuation (1)–(3)](../overlap_adjoint_20261205/overlap_ap_continuation_dec25.md)
uses one error $C(y^{-1/100}+L^{-(t-1-s)/40})$ on the enlarged
experiment, with the sharper four terms of its (3) restricted to
the original C17 list. Earlier and later observation projections
are contractive. There is no accumulated factor of the number
of stops. This gives the stated uniform bound for $3^J\le d/(32a)$
and the $2^{-k}$ tail at half radii. The true near-zero blocks and
their saturated coefficients survive at all stops, including at
zero empty coefficient. The claim is the cited physical-resolution
source estimate under its original hypotheses. It gives no
unrestricted pointwise inverse bound or continuum gap.
