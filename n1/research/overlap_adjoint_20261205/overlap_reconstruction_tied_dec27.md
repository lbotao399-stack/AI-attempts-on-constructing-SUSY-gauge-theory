# A uniform estimate for a block of auxiliary fermion coordinates

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **39c19ddedf180105a3d7aa770bd7a7f7a1dfe9a5**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use November §§7.1, 11–12, 118–120 and 126–127 with the hypotheses of the following estimates.

* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Square (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Linear reading (1)–(3)](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Sites §§1–2](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Retained (1)–(7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Odd §1](overlap_equation_odd_dec27.md)
  **eb2617f87a52fc28c5c80def4ffeed5c94dbc218**.
* [Local §§1–2](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Restricted orders §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Integration (3)–(8)](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Bands (1)–(7)](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Rotation §4](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Regions (2)–(4)](overlap_occupied_regions_dec24.md)
  **12b8fbc35cb90ba60fa0fa61975948fdc33c61af**.
* [Integrand (1)](overlap_occupied_integrand_dec24.md)
  **2d7533f6e81eb64d8a9b608248764072445d4367**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Packing (1)–(2)](overlap_occupied_startup_dec24.md)
  **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
* [Probe §§2,4](overlap_coincident_marks_probes_dec26.md)
  **2d4b951246160c7775e13452f5ff34a7405d85ea**.
* [Connected (1)–(3)](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Scalar extraction (8)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Joint limits §1](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.


## 1. A block at a varying level

Work at fixed selected period $d$ and fixed sufficiently large output level
$t$ of Joint limits. Take the cutoff at level $N$. Use $s$ with
$t<s<N$, $a_s$ for its spacing, $m_s=a_0/a_s$,
$x_s=x+(11/(3\pi^2))\log m_s$, $b_s=\lceil(\log x_s)^2\rceil$,
$h_s$ the slot weight of Step and $L_s=a_{s-1}/a_s$.
Use $d\mu$ for the original positive gauge weight with all the
probability kernels, $\mathcal Z$ for the original vacuum integral.
The map $B_s$ of Retained is the actual wave-adjusted column from
$N$ to $s$. Write $B_{t,s}$ for the part below $s$, so that
$B_t=B_{t,s}B_s$. All three use the same history.

Take a finite connected cover by $n\ge1$ balls of radius $b_s$
in the periodic maximum metric at $s$. Prescribe $k$ individual
spin-color coordinates on the sites of the cover. Use the
corresponding rows of $B_s$ as centered letters $X$ of Words, in
the specified order, before all the output coordinates on $B_t$.
Write $T_{I,t}$ for the resulting exterior coefficient vector on
that output, with $I$ the ordered list at $s$.
For $\varepsilon=10^{-9}$, put $\lambda=3-\varepsilon$ as
in Retained. For any fixed $D_0>1$, taking the late ratios
sufficiently large before delay as below, we have for all
sufficiently large $s$
$$
 \boxed{\displaystyle
  \frac1{\mathcal Z}\int\|T_{I,t}\|\,d\mu
    \le C_{t,d} p_{s-1}\, e^{C n}
               (h_s/D_0)^k\,
         m_s^{-\lambda\mathbf1_{\{k\ {\rm odd}\}}/2}.}             \tag{1}
$$
Here $p_{s-1}$ is a fixed scale polynomial of Step (4), allowed
to increase by fixed powers in this proof. The numerical $C$
in the cover cost can be fixed before the ratios. A sufficiently
large pre-ratio constant depending on the index $J_s$ of Step,
specified in §3, is also allowed in place of $D_0$. No prefactor
of the form $p_{s-1}^k$ is used.

We need also the positive readings $P_t(A)$ of Retained §4 on
a sublist $A$ of $I$. These append each row and its partner
of Square, with the chirality sign, and evaluate the complete
lines on $B_t$. For every history,
$$
 \begin{aligned}
 P_t(A)&\ge0,\\
 \|T_{I,t}\|&\le
 \sum_{\substack{A\subseteq I\\\mathrm{paired\ assignments}}}
               \sqrt{P_t(A)P_t(I\setminus A)} .
 \end{aligned}                                                      \tag{2}
$$
Indeed append both slots of each pair and extract the indicated
first slots in Square (1), summing the output subsets as in
Linear reading (1). Dropping the coincidence constraints on
the two complementary output choices gives the two complete
sums by positivity. This is the argument of Retained §4, valid
for the composed real spin-blind columns. A repeated coordinate
in $I$ gives zero in (1). For the right side of (2) a repeated
line within a factor gives zero there. On each factor independently
enlarge each prescribed color to the sum over three colors
by positivity, retaining every spin and chirality. In particular
write
$$
 \mathcal P_t(A)=
     \text{the reading of the ordered product of the }
     |A|\text{ color singlets of Sites §1 at level }s .
$$
Then $0\le P_t(A)\le\mathcal P_t(A)$. This assertion is on
the original histories. In a nonzero choice one has at most
three complete pairs in one chirality at a site.

## 2. One variable for the whole product

We prove
$$
 \boxed{\displaystyle
 \frac1{\mathcal Z}\int \mathcal P_t(A)\,d\mu
    \le C_{t,d} p_{s-1} e^{C n}
     (h_s/(4D_0))^{2|A|}\,
       m_s^{-\lambda\mathbf1_{\{|A|\ {\rm odd}\}}}.}             \tag{3}
$$
For the empty sublist use Retained (1) and the fixed norm
of the complete-line evaluation at $t$. Otherwise, integrate
the unmarked ket exactly to $s$. **Insert the entire ordered
product with one commuting square-zero variable.** Its charge
is $2|A|$ modulo four. It is an even singlet supported on the
original cover. In each color choice either its canonical
coordinates in the raw list are distinct, or it is zero.
This is a single insertion of degree $2|A|$ in the raw list
of Birth §2. In particular, there is just one root in
Local (1), no independent source radius per site and no
sum over partitions of $A$ at a later step.

Here are the first-step estimates, including the dependence
on the degree. Put $L=L_s$, $j=J_s$, $k'=2|A|$. Use the
real estimates, two moments and six derivatives of Local,
Restricted orders and Integration, dominated for the unmarked inputs by Step.
On the raw list the argument projections are omitted but
the intervening graph and displacement are retained.
The forward open sum with moments costs $C_j L^{-3/2}$
per letter by Bands (7) and Birth §2. A contracted pair
uses the two-sided sum $b_L$ of Integration §4 including
the third list in the coordinate label. With the temporary
factor $\sqrt{b_L}/h_s$ at an acceptance, the combined
possibilities per letter relative to $h_s$ cost
$$
        C_j L^{-3/2}+2\sqrt{b_L}/h_s\le C'_j L^{-3/2}.             \tag{4}
$$
In (4) $C'_j$ can be fixed before $L$ since
$b_L/h_s^2\le L^{-j-3}$. A sender specifies the whole
target coordinate and list. Omitting the acceptor
constraint in the bound does not create a factorial.
A self contraction of a two-slot singlet is excluded
by charge, but contractions between its slots and
other singlets in the same product are all allowed.
The $3^{k'/2}$ color choices cost a fixed factor per slot.

An incoming cover of size $n$, with total kernel length
$l$, projects to at most
$C_j(1+n/L+k'+l/b_{s-1})$ balls by Integration (5).
Take the finite cover reserves of the two sums and the
restoration as in Local §2. Their cost on $n/L$ fits in
$e^n$ by the choice of $L$, that on $l$ in a decrease of
the kernel rate by delay, and that on $k'$ in a pre-ratio
factor per slot in (4). There is no need for an extra
cover for each pair on the old lattice. The input has
no link dependence and the second moment of its most
distant slot costs at most $C(1+n b_s)^2$. The Gaussian
marginal is on the actual union of reads with its crossing
rows. By Integration (3)–(4) at real parameter, the
modulus ratio is one and its differentiated integral has
one size polynomial. The powers of the cover, degree and
length from this polynomial, the derivative anchor and
the choices of at most six differentiated kernels are
paid by an additional $e^n$, a fixed factor per slot
and the spare kernel rate. At most six slots lose
(4), costing one scale polynomial after restoring their
relative factors. The comparison operations of Regions
(3) have the old cost on the changed sites. No change
of the raw slot weight in the unmarked construction is
required. The integrated bound includes every failure
test as in Sites §2, using the assigned seed or tail
gain only once.


Root both connected sums and the restoration at the
component carrying the one variable. With $B$ the other
hit, a vertex of cover $n'$ and $q$ children uses at most
$(2b_{s-1}+1)^{4q}(n')^q$ placements up to the fixed
enlargements of Integration. Use $e^{-n'}(n')^q\le q!$
and the exponential divisor as in Local §2. The series
in $4(2b_{s-1}+1)^4 B$ is bounded after delay in all
three uses. This proof keeps the full sum at the
distinguished occurrence and uses only unmarked hits
elsewhere. One may first scale the single variable small
and undo its radius on this coefficient. A disconnected
product of raw pairs is allowed as the payload of this
one vertex, also if two of its sites have no common read.
Use their given connected cover for the vertex.
The component integral and the disjoint factorization
remain valid since disjointness is now required from
the **union**. Merging components in this way retains
factorization between different components. The raw
mark has no indicator and no missing-site factor.

Consequently the total new scalar and nonscalar costs,
including the cover reserves, are bounded by
$$
           p_{s-1} e^{C n}
                  (C_j L_s^{-3/2} h_s)^{k'}.                       \tag{5}
$$
The constant $C_j$ here and below can increase from
one pre-ratio bound to another. Notice that this
argument uses the open gain even at arbitrarily high
degree. A bound for each fixed degree with an unspecified
degree-dependent constant would be insufficient.

After this first step use the linear bound Retained (3)
in the **total** sum, with no child count. There is no
second marked input. A scalar is extracted once and
kept outside. The scalar sum is bounded by the geometric
series in $3^{-\lambda}$. For $|A|$ odd, the charge-two
rule of Odd §1 excludes all such scalars, so the sum at
$t$ has instead the gain
$$
              M_{t,s-1}^{-\lambda}
               =(m_t L_s/m_s)^\lambda ,
                 \qquad M_{i,l}=a_i/a_l.
$$
The loss $L_s^\lambda$ fits in $p_{s-1}$.
At $t$ use the unmarked restoration cost of
Retained §4 and the fixed complete-line norm. Take
$C_j L_s^{-3/2}\le(4D_0)^{-1}$ for (5). This proves
(3). Use Cauchy–Schwarz in $d\mu$ in (2). For odd $k$
exactly one factor has odd input count. The $2^k$
choices are absorbed by the allowance in (3), proving (1).

## 3. Application to actual excitation operators

At $s$ write $P$ for the independent reference projection
of Integrand. Consider a monomial on $k$ distinct formal
particle and hole coordinates in one cover of size $n$.
By Rotation §4 its evaluation $E_P$ acts on the left by
the indicated creators projected by $1-P$ and removals
projected by $P$. Apply it directly to the ket of the
actual unmarked history at $s$, before substitution to
$t$. Denote the resulting exterior output by $T_{E_P,t}$.
A scalar coefficient depending on arbitrary gauge data
of modulus at most one may be used.

For odd $k$ we have
$$
 \frac1{\mathcal Z}\int \|T_{E_P,t}\|\,d\mu
   \le C_{t,d}p_{s-1}\, e^{C n} h_s^k m_s^{-\lambda/2}.            \tag{6}
$$
For even $k$ omit the last factor. The constant in the
cover exponent can be included in the finite reserves on
the input arrays. We detail two points about this bound.

* The entries of $P,1-P$ in either order have absolute
  **numerical** majorants of row sum at most $C_j$ even
  after paying $e^{C(1+l/b_s)}$ per displaced end of
  distance $l$. Indeed (5)–(6) of Bands and their strip
  proof give a pre-ratio exponential bound on the lifted
  free Fourier coefficients. Its transported sum has
  the same estimate by unitarity. In the square error
  used for the curved projection of Bands §4 and Integrand
  §2, each pair of paths of total length $l$ has an
  additional factor at most $C\eta(1+l)^2$ by the
  plaquette cap $\eta$ on the repaired field. Choose
  the shared cap at this level sufficiently small for the row and
  column sums of these numerical bounds at half the free
  rate to be below $1/2$. The binomial series at that
  norm and the original transported estimates give the
  asserted majorants. The cost on $l/b_s$ fits by delay.
  The powers of the centered filters on finer levels are
  already included in Bands (3)–(5). In particular there
  is no factor for the number of finer levels. A choice
  of $D_0$ larger than a fixed multiple of these pre-ratio
  bounds, also for the neighboring index, suffices in §2.
  The cap and the threshold on $b_s$ can be decreased and
  increased, respectively, in the order of Step.
* After expanding the projected coordinates, use the
  actual $X,X^\dagger$ of Words (1) at level $s$.
  Each definite particle or hole component is a signed
  coordinate of one of these columns. Group equal
  canonical coordinates, keeping the permutation sign
  for distinct ones. A nonzero word at one coordinate
  reduces to a single letter, the identity or a product
  of one of each kind in one order. Moving adjoints left
  thus costs at most $2^k$ terms by the canonical
  anticommutator. In each term every surviving $X^\dagger$
  produces an exterior multiplication on the output by
  its column of $B_{t,s}$, up to the source sign. In fact
  commute it through the output word to the bra, which
  it kills. Indeed at the filled plus ket $\Omega_+$, (1) of
  Words gives $X_i\Omega_+=0$, hence
  $\langle\Omega_+|X_i^\dagger=0$. Use the single anticommutator at each
  possible output position. For several adjoints this
  is the ordered wedge, so its norm is bounded by the
  product of the column norms. Each is at most
  $C_{\delta,t,d}m_s^{-5/2+\delta}$ by the argument of
  Retained (7) on the interval from $s$ to $t$.
  In particular each is a contraction. If the number
  of remaining $X$ is odd use (1). If it is even and
  $k$ was odd, at least one such column is present and
  gives the required gain. For small fixed $\delta>0$
  the spare decay of each column also gives a factor
  $D_0^{-1}$ at large $s$ by Step (3). Each internal
  deletion saves two factors of $h_s$, with
  $h_s\ge 4D_0$ allowed by Step (1).
  Cover the displaced coordinates by adjoining at most
  $C(1+l/b_s)$ balls for each. Take $D_0$ large enough
  also for the fixed per-letter sign, assignment and
  cover costs. This gives (6), including the scalar term.

In particular (6) does not require an interpretation
of the formal slots as unprojected coarse $X$'s. Acting
by $E_P$ on a history is a linear operation at the
given level and gauge arguments. It is well defined even
when that ket has zero empty coefficient. The operator at fixed links and tags commutes
with the previous integrations conditional on these
variables at $s$. An arbitrary multiplier need only be
dropped in the absolute estimate. It need not commute with a subsequent
change of reference.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
