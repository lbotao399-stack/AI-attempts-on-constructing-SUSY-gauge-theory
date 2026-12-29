# Separated microscopic pairs together with the actual comparison error

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09. 29 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6, author.
[Fixed input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e4be4b0094ee780f6b407aabf49357b27bb8d321).

## 1. A positive estimate with an explicit separation cost

Use the full setup and hypotheses of
[Defect §1](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md)
and [Probe §§1–3](../overlap_adjoint_20261205/overlap_window_probe_dec28.md).
These include the assumptions on
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**. Use the original
massless adjoint $SU(2)$ half-overlap, periodic gauge, all four
antiperiodic spin seams, one Majorana field in the fixed positive
exponent orientation, zero angle, trivial imposed center, actual
smooth collar and Wilson weight. Keep the original fit, common
trajectory, coupling and zero-energy selections and strengthened
increasing schedule there. Work at fixed selected physical period
$d$, plateau $J\ge6$, order, ratio $L$, retained level $s$ and
preceding schedule as in
[Interval §1](../overlap_adjoint_20261205/overlap_window_interval_dec28.md),
before choosing the final length of this plateau. Use its sufficiently
large preselected ratio and delay. In particular use the linear
constants below with $C_A<L$ at the required fixed exponent and
the slack in Joined (2). We keep these hypotheses explicit.

At a candidate cutoff $N$ put $a=a_N$, $x=x_N\asymp\beta_N$,
$q=a/\beta_N$, $a_k=a_sL^{s-k}$, $u=\lceil N^\theta\rceil$
and $r=\lfloor u/2\rfloor$ as in Interval. A cost $P_N$ is an
arbitrary fixed polynomial bound in $1+x$. A rapid quantity
$\epsilon_N$ is bounded by $C_b(1+x)^{-b}$ for every fixed
$b>0$. The bracket is the common gauge and entire auxiliary
history integral **before** multiplying by the vacuum Pfaffian,
divided only by the original $\mathcal Z$. Thus $[p_0]=1$.
Use [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md)
and [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md).
$P(I)$ is the undivided signed complete-line word and $P_s(I)$
its sum with every subset of complete output lines of $B=B_{s,N}$.
Both are nonnegative even at singular rank. Either can be used in
the following upper bounds. Take a single actual coordinate
$f$ of $F=B-T$, of either chirality.

Let $m$ be fixed. Take one microscopic line $e_i$ per label
at site $y_i$, summed over colors with its original partner.
Prescribe its chirality separately for each $i$. Take $a\le h\le1$
in **physical distance** (here $h$ denotes a separation, unrelated
to the fixed letter weight). Write $\Delta_m(h)$ for the ordered
tuples with every mutual distance at least $h$. Then
$$
 \begin{aligned}
 q^m\!\!\sum_{\Delta_m(h)}[P_s(e_1,\ldots,e_m)]
      &\le P_N h^{-m},\\
 q^m\!\!\sum_{\Delta_m(h)}[P_s(f,e_1,\ldots,e_m)]
      &\le P_N h^{-m}L^{-u/4}.                                    \tag{1}
 \end{aligned}
$$
There is no separation from $f$ or the retained output. We give
the marked calculation because simply repeating Probe and
multiplying the answers would change the law. Unlike the
[same-sign recursion](../mass_gap_d01_mixed_distinct_probe_conditional_recursion_dec29/D01-original-mixed-F-and-fixed-same-sign-micro-Probe-conditional-multi-label-induction-dec29.md),
we use separation to bound the purely microscopic scalar extractions.
No integer-changing rate stronger than the cited inputs is used.

## 2. One numerical mass profile

First insert a nonnegative scalar $\phi_i$ on each ordinary mark
with $\sup\phi_i\le1$, $\mathrm{Lip}\,\phi_i\le C_m/h$ and
mutually disjoint supports separated by $c_m h$. For a single mark
write $G_k^\phi(y)$ for its **numerical** anchored array after
summing fine descendants of the level $k$ site $y$ with their
actual profile values. Keep the support records and the full
regular and exceptional norms. The degree-one operation is linear
with the fixed unmarked fit. There is no one-mark scalar by
charge. Probe (2) gives $\sup_y\|G_k^1(y)\|\le P_N a_k$ in these
units, including the bare coefficient $q$. Use the same linear
representatives on the constant sum and the weighted sum. In
particular this includes the same linear charge decomposition
and signed placements of Running used there.

A useful point is that the constant-profile estimate also controls
these varying profiles without an extra inverse power of $h$ at
the meeting scale. Compare $G_k^\phi(y)$ with
$\phi(y)G_k^1(y)$, evaluating $\phi(y)$ at the physical site.
The maximum error $d_k$ is zero at $N$. By
[Local §1](../overlap_adjoint_20261205/overlap_division_local_dec24.md)
labels pass to their actual parent. By
[Linear (1)](../overlap_adjoint_20261205/overlap_division_linear_dec24.md)
the first linear estimate including the first raw step costs
$C_A L^{-3}$ for a prescribed child, hence $C_A L$ with all
$L^4$ children. Every child of $y$ is within $C a_k$ of $y$ on
the physical torus. Linearity, applied first to the old error
and then to the difference of the two scalar values, gives
$$
 d_k\le C_A L d_{k+1} + P_N a_k^2/h .
$$
Divide by $a_k^2/h$. The ratio on the old error is $C_A/L<1$.
Consequently
$$
 \sup_y\|G_k^\phi(y)\|\le P_N a_k(1+a_k/h).                         \tag{2}
$$
All uses of $P_N$ here are additive in the recurrence. This is a
numerical decomposition in the original coefficient norm. In
particular the child value is used **before** adding the new
error. No rough profile is passed into the constant reading
estimate or the test space at coarse resolution. One may choose
the scalar value at each parent in a fixed descendant cell
instead with the same distance bound. A root outside the parents
of the actual supported arguments has zero true coefficient,
regardless of the comparison used to estimate its norm.

## 3. Extracted terms on the true supports

Give each ordinary mark its own even square-zero variable
multiplying the original raw complete pair with weight
$q\phi_i$. All are on the left before projected increments,
with their signed orientations. Use the exact chronological
order, unmarked wave and coupling choices, packing tests and
negative restores of
[Connected §§1–3](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
For a pure set $I$ of $j\ge2$ ordinary labels, anchor the first
at one position and sum the other current positions in the
marked norm. The increment and this step's scalar extraction
together obey
$$
 D_k(I)\le C_A L D_{k+1}(I)
   + P_N\sum_{\substack{\mathcal P\vdash I\\|\mathcal P|\ge2}}
                     \prod_{B\in\mathcal P}D_{k+1}(B).             \tag{3}
$$
Here and below an extracted field-independent scalar is kept
outside later recurrences. On the right use only surviving
increments. For the homogeneous term one sums children of
**one** root because all other positions are already summed.
Linear (1) applies to an even occurrence including a short
scalar with the extracted value removed. Its absolute extraction
is included. The nonlinear term follows by taking the coefficient
of the prescribed distinct labels in Connected (3). Each
occurrence has a nonempty label set, hence there are only boundedly
many factors. The hit sum over the other anchors costs a polynomial
in the cover and $b_{k+1}$ against the spare exponential, as
in Connected §3. These conclusions use no cancellation from the
external profiles.

Put $A_k=a_k(1+a_k/h)$. Then $A_{k+1}\le A_k/L$.
By induction on $j$, (2)–(3) give $D_k(I)\le P_N A_k^j$.
Indeed the homogeneous ratio is at most $C_A L^{1-j}<1$,
the forcing after division is polynomial and all higher
initial increments are zero. At the bare end independent raw
factors are in the exponential, so their products are generated
by the prescribed coefficient operation.

At extraction the support contains the actual ancestors of all
its labels, including those whose slots have disappeared. Each
such ancestor is within $C a_k$ of its original argument by
[Tests §1](../overlap_adjoint_20261205/overlap_division_tests_dec24.md).
For two supported arguments in different labels the cover
therefore has at least $c h/(b_k a_k)-C$ units. Use the positive
remaining support exponent **at extraction** and the whole
root volume $O(a_k^{-4})$. This costs at most
$$
   P_N a_k^{j-4}(1+a_k/h)^j\exp(-c h/(b_k a_k))
   \le P_N h^{-j}.                                                  \tag{4}
$$
In fact for $a_k\ge h$ use $a_k^{2j-4}\le C$.
For $a_k<h$ use $a_k^{j-4}\le a_k^{-j}$ and
$t^j e^{-ct}\le C_j$ with $t=h/(b_k a_k)$ and $b_k\le P_N$.
The number of steps is polynomial. These scalars are numerical
and multiply the entire remaining expression by Local (2).
Disconnected products carry disjoint labels, so the total power
of $h^{-1}$ is at most their total label count. At the fixed
end $s$ the same bound holds for the unextracted arrays since
$A_s\le C_s/h$.

## 4. The two free measured indices

Use just the two odd labels of
[Joined §§1–2](../overlap_adjoint_20261205/overlap_window_joined_dec28.md)
for $f$ and its true partner. They carry independent choices
of original or comparison product up to $u$. Keep the signs
of their ordered source variables. An ordinary even pair moves
as a block among raw letters. The measured terms moved by
[Product (2)](../overlap_adjoint_20261205/overlap_window_product_dec28.md)
act on the entire remaining ket. Every other new raw term uses
the same third list before projected increments and exceptional
packing terms. Copies that repeat a raw coordinate vanish.
Both measured matrices act on the one occurrence if it already
carries both positions. Old supplying tests are made on their
old supports, with extra reads attached for joining. At $u$
apply the two signed differences, including $M_u$, to joint
terms as well as the individual raw and regular alternatives.
No product of two independent averages occurs.

Here is the extension of the Joined estimate needed when
more than one ordinary mark is present. For each input containing
a measured label keep the tensor with all its free indices,
even at ordinary slot degree zero. In particular a neutral
two-measured tensor with an odd number of the ordinary labels
can be a **proper** subset of the full label list. Keep this
as a regular tensor on its supporting reads, with the same
packing predicates if exceptional. It is not assigned a separate
scalar volume. This differs from the treatment of pure ordinary
scalars in (4).

* In the linear calculation of Joined the number of free reads
  is still one or two. The unmarked step acts on a single input
  occurrence. All ordinary labels on it are passive records of
  its support, passed to their parents and summed. With one
  measured index the occurrence is odd and the principal cost
  includes $C L^{-3/2}$. With two it is at most $C$, also for
  slot degree zero. For the latter use the original trivialization,
  six sensitivities and value estimate of Joined following (2),
  with no Hessian subtraction. The two explicit measured
  probability sums are $1$ at fixed output and $L^{-4}$ at
  fixed input as in Joined (4). Thus after the $L^{3/2}$
  per measured index the two linear multipliers are still
  $L^\zeta$ and $L^{-1+\zeta}$, $\zeta=1/32$.
* In a nonlinear term root at the occurrence containing the
  first measured index. Sum its other data in its own norm.
  Every other hit is bounded by its rooted sum times the
  polynomial hit cost of Connected, with the spare unit in the
  old support exponent. If that hit has the other measured
  read, sum its output using the same column weight as in
  Joined. In particular a two-measured slot-degree-zero tensor
  entering this estimate has both its support and its value
  norm. It can supply a hit through its gauge dependence, packing
  or reads. It never has to supply a slot. To see the bound also
  for this case, in the hit majorant of Connected §3 a marked
  occurrence contributes its coefficient norm, the product of
  its slot factors and its hit/support sum. The empty product
  is one. In any branch requiring a slot from that input the
  contribution is zero. The short scalar improvement is used
  in the **linear** pure step, nowhere in this hit bound.
  Possible constant tensors may be kept in the exponential on
  the indicated support just by multilinearity. Repeated hits
  and restores use the same original supplying events, with
  no separate gain required per label. Expand in independent
  small radii and cancel their product on the fixed multilinear
  coefficient as in Joined. Thus the nonlinear term is bounded
  by the proper-partition term of (3) with these measured norms.

For clarity divide each mixed bound at $k$ with $j$ ordinary
marks by $A_k^j$. Above $u$ the homogeneous ratio is at most
$L^{\zeta-j}$ for one measured index and $L^{-1+\zeta-j}$ for
two. The case of one measured index and $j=0$ is the original
singleton of Product. In all other cases the ratio is strictly
below one, and the product bounds on proper subsets give
polynomial forcing. At $u$ the two signed differences cost a
fixed factor. On $[r,u]$ insert the additional divisor
$L^{-3(u-k)/4}$ for any set with a measured index. The singleton
has this gain by Product (9). The worst other ratio is now
$L^{-1+\zeta+3/4}<1$. Each forcing term carries at least one
measured factor and the change of gain over one step costs at
most a fixed factor. On $[s,r]$ use instead
$L^{-3(u-r)/4+2\zeta(r-k)}\le1$. The singleton multiplier is
at most $L^\zeta$ as in [Gain (3)](../overlap_adjoint_20261205/overlap_window_gain_dec28.md)
and all homogeneous ratios are at most $L^{-\zeta}$. Induction
in subset size gives cost at most $P_N h^{-j} L^{-u/4}$ at $s$
for every term still carrying a measured index.

## 5. Positivity and removal of the profile partition

Evaluate at $s$ by the original complete-line row with norm
$2^{3V_s}$ as in Probe §3. The fixed remaining volume, unmarked
absolute sums, unmarked scalar comparison and original denominator
cost only the factors used there. Every term containing the measured
labels contains a factor with the gain just proved. Extracted
ordinary scalars carry (4). Restoring the order of the two odd
source parameters undoes the one sign from their crossing.
The ordinary marks carry the original chirality signs, and the
measured pair its own chirality sign. Thus this gives the two
bounds of (1) with $\prod_i\phi_i$ inserted instead of the
distance condition. This uses the actual charge symmetry and
intertwining of the partner by $F$. There is no absolute value
on individual cross terms of the signed difference.

To remove the profiles use the translated coloring argument of
[Shell §1](../mass_gap_D01_actual_flagged_shell_cofactor_and_adaptive_core_20261230/D01-original-separated-raw-mass-shell-multiscale-bound-and-adaptive-local-core-payment-dec30.md).
For $m\ge2$ tile the torus by equal cubes of diameter below $h/2$
and side comparable to $h$, using an integral number of cells.
In each cube take a smooth bump, one on an inner cube of volume
fraction $>1-1/(2m)$, zero within a fixed $m$-dependent fraction
of the boundary. Translate the grid uniformly over one cell
and color its cells independently with $m$ colors. Use the sum
of the bumps of color $i$ for $\phi_i$. Each eligible tuple lies
in distinct cubes, all its sites lie in the inner cubes with
probability at least $1/2$, and it receives the prescribed colors
with probability $m^{-m}$. The profiles obey the stated support
and Lipschitz bounds. Positivity therefore gives (1) by integrating
this numerical test, with factor at most $2m^m$. For zero or one
ordinary label just use the empty list or constant profile.
This averaging is independent of the field and introduces no
probability into the physical model.

For later use the unseparated $m=2$ upper bound, including the
diagonal, is $P_N a^{-2}$ and with $f$ it is $P_N a^{-2}L^{-u/4}$.
Use constant profiles in (3) with $A_k=a_k$. The sole possible
pure joint scalar summed over roots costs $P_N a_k^{-2}$.
All other steps are unchanged.

A consequence for physical distance $d(x,y)$ and each $p>2$ is
$$
 q^2\sum_{x,y}(a+d(x,y))^p [P_s(e_x,e_y)]\le P_N,                 \tag{5}
$$
with color sums understood. The part with distance at most $b$,
$a\le b\le1$, costs $P_N b^{p-2}$ by dyadic summation. The same
bounds hold with $f$ and the factor $L^{-u/4}$. At $p=2$ the
full bound is still polynomial since there are $O(N)$ shells.
The separated estimates use the numerical parent-value error
in (2). They do not assert convergence of contact-subtracted
physical fields against moving tests.

## 6. Reading a separated family at a fixed draw

For each ordinary mark choose a region of sites so that the
regions are mutually $h$-separated. Within the assigned region
one may take an arbitrary **unit** chiral row and its antiunitary
partner in place of the coordinate line. With all other lines
held, the complete-line coefficient is a nonnegative Hermitian
quadratic form in this row by multilinearity, pairing and Square.
It is invariant under replacing the representative by its partner.
Hence its value is at most its trace, twice the sum on the
standard representative lines in the region. Apply this one
variable at a time. This also works with $f$ fixed and with
$P_s$ in place of $P$. If one further ordinary variable ranges
over **all** standard lines at sites outside $h$-neighborhoods
of the chosen regions, the **sum** is bounded by the same
$2^m$ times the corresponding unrestricted separated sum in
(1), taking $m$ to be the total number of ordinary labels.
The two complex coordinates of a fixed line cost another
factor two if counted separately.

All these dominations are pointwise. The regions, rows and
choice of the additional sites can depend on the same draw.
There is no sum over possible partitions or adaptive frames
after this domination. What is controlled is the integral of the
actual positive marked expression. No adaptive source is run
through the marked induction.

Signed by OpenAI Codex GPT-6 under Li Botao.
