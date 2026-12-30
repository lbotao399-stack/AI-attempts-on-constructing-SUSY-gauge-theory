# Growing probe families and one physical mass derivative

We detail the uniformity in the probe count. All references to
the primary schedule, connected expansion, projected columns,
chirality and contact rules retain the hypotheses of
[Readings](../overlap_adjoint_20261205/ObserverRank/readings.md)
and [Start](../mass_gap_d01_vanishing_sea_mass_20261229/start.md).
In particular the single-step bounds here include the actual
regular and forced entries and use the same normalized history.
At each step of selection fix the terminal plateau $J$ with
ratio $L$ and its initial stop $b$. Take the period $d$ fixed,
and let all the old observations $s$ under consideration be at
or below $b$. Constants depending on that finite prefix will
be absorbed by choosing the new depth late enough. No lower
bound on an occupied coefficient is needed.

## 1. Location and size of the tests

Use the second increasing schedule of
[Common §1](../overlap_adjoint_20261205/overlap_schedule_common_dec26.md)
at a candidate depth $N$ of this plateau. Write $x=x_N$,
$a=a_N$, $a_i$ for the physical spacings, $V_i=(d/a_i)^4$ and
$M_{i,t}=a_i/a_t$. For a **fixed** number $\zeta>0$ take
the first level $l\ge b$ with $a_l^{-1}\ge x^\zeta$. Set

$$
       K_*=\lceil\sqrt{\log x_l}\rceil,\qquad t=l+2K_* .
$$

The letter $l$ replaces the letter $q$ in Readings. As
$x\to\infty$ at fixed plateau, $l-b=O_J(\log x)$,
$x_l\asymp_J\log x$, the interval from $l-K_*$ through
$t$ lies in the plateau, and $M_{l,t}=L^{2K_*}=x^{o(1)}$.
These assertions follow from the geometric spacing and
affine $x_i$ there. In particular
$t<\lfloor N^\theta/2\rfloor$ eventually for the choice
in [Values §2](../overlap_adjoint_20261205/CriticalHeights/values.md).

At the level $l$ pack the separated centers of Readings §2.
Use exactly its two raw lifted rows per center at $t$ and
their partners. There are $k$ centers. We have

$$
 a_t^{-1}=x^{\zeta+o(1)},\qquad
 k\asymp_d V_l=x^{4\zeta+o(1)},\qquad V_t=x^{4\zeta+o(1)}.            \tag{1}
$$

All the per-input costs $p_l^C x_l^C M_{l,t}^C$ in Readings
are $x^{o(1)}$. These include the number of sites of a
prescribed label and the norms of its coefficients on actual
retained data. The label is evaluated at its true birth,
with one clover, the mask and the original weight. All $4k$
odd labels are distinct. At a given site only a bounded number
of their supports can meet. The input is a linear exponent,
even between a row and its partner. This tests alternating
words with the prescribed left action on the ket.

We use the unconditioned mean $\mu=\sum_i \mathcal L(f_i,g_i)$,
where $\mathcal L$ denotes the **massless** normalized vacuum
functional. By Readings §1,

$$
                    |\mu|\ge 3 k/\pi^4 .                            \tag{2}
$$

Here the estimate is used with $l$ changing. To check the
order, in the error at the end of that section the three
small terms are bounded by
$C_d p_l M_{0,l}^{-29/10}$,
$p_l(M_{l,t}^{-1/40}+L^{-29K_*/10}+L^{-2K_*})$
and $p_l^{C K_*} x_l^{-1/2}$. They vanish since
$\log p_l=o(K_*)$ and $K_*\log p_l=o(\log x_l)$ at a fixed
plateau. The input bounds in
[Window §1](../overlap_adjoint_20261205/overlap_current_comparison_window_dec26.md)
and [Pairs §§1–3](../overlap_adjoint_20261205/overlap_current_comparison_pairs_dec26.md)
are on this fitted interval, with the actual finer integration.
They require both margins and the fixed-period geometry onset,
not a limit at each $l$ of an unrelated law. In particular
$t=O_J(\log x)$ leaves more than the required upper margin.
The estimate is uniform in the centers. We have kept the
reference at mass zero only for the deterministic center
in (2).

## 2. A coefficient estimate before evaluating the old word

Write $\mathcal L_I$ for the same linear reading with the signed
unscaled old complete word $I$ evaluated at $s$. Use $\mathcal L$
and $\mathcal L_I$ also as functions of a formal physical mass variable
$z$, using $D_{az}$ with fixed fitted numbers and common
vacuum division. A dot denotes $x^{-1}\partial_z$ at $z=0$.
Unless dotted, a coefficient below is at zero. Suppress the
physical $\sqrt{1-az}$ on the probes in this calculation.
We restore it at the end.

Index norms on probe polynomials are the sums over all sets
of a given degree, with one ordering per set. Only degree
through four is used. Factor the common emitted numerical
exponential down to $b$ before either terminal reading, as in
[Moments §1](../mass_gap_u07_complete_source_rank_20261229/moments.md).
Denote by $A_i(j)$ the regular and exceptional nonscalar
costs at a root at level $i$, including the new numerical
terms at birth only, summed over the degree-$j$ label sets
and maximized over the roots. Denote by $B_i(j)$ the same
cost for exactly one normalized mass derivative and $j$
test labels. The derivative has a separate even name.
Unmarked packings and their support weights are as in
[Connected §§1–3](../overlap_adjoint_20261205/overlap_division_connected_dec24.md).
For all $b\le i\le t$ the claim is

$$
 \begin{aligned}
    B_i(0)&\le C_J a_i,\\
    A_i(j)&\le D_J M_{i,t}^{\lambda j},\\
    B_i(j)&\le D_J a_i M_{i,t}^{\lambda j}\qquad (1\le j\le4).
 \end{aligned}                                                       \tag{3}
$$

Here $D_J$ can change by fixed products of the per-input
costs and powers of $\log x$, with constants allowed to
depend on the prefix. Thus $D_J=x^{o(1)}$ at each plateau.
We use $\lambda=1/2+2\eta_J$ with
$0<\eta_J\le1/100$ tending to zero. The small fixed exponent
is paid at ratio choice as specified below.

For $B_i(0)$ use the actual one-mass column at an intermediate
level of the constant plateau. The [original sharp estimate](../mass_gap_d01_original_critical_log_source_and_borel_20261229/D01-actual-probe-sharp-unmarked-mass-and-Holder-height-concentration-dec28.md)
and its [intermediate form §1](../mass_gap_actual_local_first_inverse_native_noise_small_ball_and_massless_plateau_20261230/B1/U1-851-actual-sharp-fixed-level-polynomial-mass-analytic-disk-dec30.md)
give $C_J a_i\beta_N/(x\beta_i)\le C'_J a_i$.
One numerical mass-only term is absent by charge. This uses
the microscopic signed pair and the reference calculation
through $i$ before testing any row there. There is no count
of $V_i$ a second time inside this assertion.

For the other two lines use the following refinement of
Readings (3)–(4). The prescribed-child linear coefficients
in [Columns (2)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md)
are bounded by $C_J L^{-7/2}$ for odd degree and
$C_J L^{-3}$ for even degree after scalar extraction.
The mass label does not alter that parity. This is also
the even-singlet bound on the nonconstant mixed entries.
All profile values have been inserted and their supports
retained. The factor for the sum over children is $L^4$.
Choose $L$ large enough for the pre-ratio constants in the
finitely many orders through these five labels to satisfy
$C_J\le L^{\eta_J}$. Thus the linear factors at $j\ge1$
are bounded by $L^{1/2+\eta_J}$ for odd $j$ and
$L^{1+\eta_J}$ for even $j$. Both are at most
$L^{\lambda j}$. A $B_i$ normalized further by dividing
by $a_i$ gains one more $L^{-1}$ in this estimate.

For the nonlinear terms in
[Products (7)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
keep the crossed hit sums of Readings §2. At a join the
label sets carried by different marked occurrences are
disjoint. Dropping that restriction bounds the total
by a product of the corresponding degree sums. One
anchor is kept and the other entries are summed at
their hits before summing labels. For $A_i(j)$ this
gives the ordered positive compositions of $j$ into
at least two parts with one-step factors $p_i^{h-1}$
for $h$ occurrences, as in Readings (3).
For $B_i(j)$ there is exactly one occurrence of type
$B_{i+1}(j_0)$ with $0\le j_0<j$ and all the others
are $A_{i+1}(j_\nu)$ with $j_\nu>0$. The number of
placements is at most five. This includes the term
$B_{i+1}(0) A_{i+1}(j)$, for which $A(j)$ is estimated
first. There is no repeated use of a derivative mark.
At the birth at $t$ the same bounds apply to the left
action on the incoming vector by
[Birth §§1–2](../overlap_adjoint_20261205/overlap_division_birth_dec25.md).
A term differentiating that action hits the incoming
one-mass entry, since the unscaled test and its masks
are independent of $z$. The initial cost in the mixed
estimate is consequently at most $D_J a_t$. This also
covers a coincidence with the incoming ket.

To prove (3), first induct on $j$ for $A$, then on $j$
for $B$. Each forcing at $i$ costs at most
$D_J M_{i+1,t}^{\lambda j}$, with the extra $a_{i+1}$
in the mixed case. The local polynomials $p_i$ for
$i\le t$ are bounded by a fixed power of the per-input
cost by [Integration (3)–(4)](../overlap_adjoint_20261205/overlap_schedule_step_dec26.md).
After dividing by the right-hand scale, the linear
coefficient is at most one. Summing the normalized
forcings costs at most $1+t-b=O_J(1+\log x)$ at each
of the finitely many induction steps. This explains the
permitted powers of $\log x$. In particular a nonlinear
factor is never charged on every later propagation step.

## 3. Numerical exponent and two terminal evaluations

Let $C=\log\mathcal L$ in the finite label algebra, with the
vacuum functional normalized to constant term one.
Set $R_I=\mathcal L_I/\mathcal L$ in that algebra. We have

$$
 \begin{array}{ll}
   \|C_j\|_1\le x^{4\zeta+o(1)},&
   \|\dot C_j\|_1\le x^{3\zeta+o(1)},\\
   \|(R_I)_j\|_1+\|(\dot R_I)_j\|_1\le
                     x^{j\zeta/2+o(1)}, & j=2,4,\\
   \displaystyle\max_{|A|=2}|C(A)|\le x^{o(1)},&
   |\alpha_I|+|\dot\alpha_I|\le x^{o(1)},
             \quad\alpha_I=R_I(\varnothing).
 \end{array}                                                        \tag{4}
$$

The little-oh in (4) includes $O(\eta_J)$ in the exponent
on taking the selected sequence. At a fixed plateau keep
$\lambda j$ in place of $j/2$. Here are the counts.
The emitted scalar at a level is bounded by the number
of roots times (3). The two sums in the logarithm are
bounded by

$$
   D_J V_t\sum_{i=b}^t M_{i,t}^{\lambda j-4},\qquad
   D_J V_t a_t\sum_{i=b}^t M_{i,t}^{\lambda j-3}.
$$

Both geometric series are bounded since $4\lambda<3$.
The two output evaluations at $b$ can include the fixed
lower history through $s$ with its true unscaled complete
reading. The sums over roots at $b$, the unmarked normalized
evaluation and the triangular lower substitution have fixed
costs at this prefix. Expand products there by degree partitions
as in Moments §1. For a total degree $j$ their powers of
$M_{b,t}$ add to $\lambda j$. One dotted factor costs
an additional $a_b$, fixed here. A derivative in an unmarked
terminal component satisfies the $B_b(0)$ estimate. Logarithm
and inversion at the normalized empty evaluation have this
same bound for the residual terms, by the finite geometric
series at constant coefficient one and its derivative. The
numerical exponential cancels identically in the ratio
$R_I$ before any degree sum. This yields the second line
and the bound on $\alpha_I$ in (4). It also accounts for
the terminal terms in the first line. Finally the single
undotted pair maximum uses Readings §2, summing its two
prescribed singleton costs over roots with linear factor
$C_J L^{-3}<1/2$. There is no such maximum assumed for
the derivative.
