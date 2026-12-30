# A summable marked recurrence for the 28 odd center backgrounds

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· Renko6626 · OpenAI Codex · 30 December 2026 UTC
· local supplier for D11 [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· original main 2132234d97c878a75827fbc268fe8642d228f42d.

**Result under the branch hypotheses below.** The critical linear
prices are $\sqrt L$ for a single centered ordinary insertion
and $L$ for degree two, up to a factor with product
$\exp(O_\epsilon((1+J)^{1/2+\epsilon}))$ through depth $J$.
The positive recurrence at the radii (5), (12) gives
$\sum_r D_r\le 2E$ independently of depth and side. It covers
unflagged regular connected products with no label cap or
minimum separation, including opposite chiralities. The
fixed-size loss at every step in Odd/marked (22) is removed.
The new bound permits a subexponential loss. It gives no
polynomial control of that product.

The main point is to evaluate a local Taylor reading of the
**whole** low-slot tensor at every child offset before taking
absolute values. Its exact leading map survives, while its
noise error involves a higher derivative that contracts. For
a neutral internal contraction the surviving constant goes
outside the active map. Charge alone would not remove it.
A second issue is that the mixed equation contact has no
raw fermion letter. Keeping the finite local physical
alphabet resolves the multiplicity problem. One centered
probe identifies its extensive scalar coefficient via an
exact signed relation.

1. [Linear (1)–(2)](linear.md) separates values, derivative
   orders, long or high-slot errors, and the outgoing Taylor
   test. It treats the two ends of a neutral pair jointly.
2. [Connected (3)–(9)](connected.md) includes cross-contractions,
   intersections and nonlinear terms, and proves the scale
   bound at the actual fitted parameters. The exponents are
   before the final pairing.
3. [Physical (10)–(12)](physical.md) keeps the physical powers
   of $a$, the mass derivative, equation subtraction, mixed and
   ordinary contacts and both chiralities at every placement.
4. [Restoration (13)–(23)](restore.md) gives conditional
   consequences at fixed physical side. With just the terminal
   upper inputs, $e^{-u_0^A}[m]Z_{B,m}\le L^{J+o(J)}$.
   With the quantitative lower input below the exponent is
   exactly one. For the original F/sources dictionary at fixed
   site radii, in units of $z_1$, the integrated massless
   coefficient norm has order $a^{5-o(1)}$, with lower bound
   $a^5$ at unit site radii. The linear mass reading differs
   from the exponential of the **actual mean** mixed contact
   by at most $a^{1-o(1)}$. A smeared mixed gauge contact
   has conditional variance at most $a^{4-o(1)}$ about its
   own sector mean. The estimates retain all source degrees
   in the finite algebra.
5. [Sources](sources.md), [pins](pins.json) and
   [receipt](receipt.md) give the interfaces, versions, exact
   tests, review scope and offline replay. The finite Lean
   proofs cover the recurrence and coefficient filters.
   Analytic results are mathematical arguments with explicit
   inputs.

## Original variables

Use periodic fundamental $SU(2)$ links, three real adjoint
colors, equal even sides $N$, four antiperiodic fermion seams,
zero vacuum angle and closed binary face field $B$ with
rank-four periods. Thus
$h=b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}=1\bmod 2$.
Exclude rank two and zero. The measure uses product probability
Haar, unnormalized fundamental trace and the A bump $f$ of
radius $1/240$,
$$
 d\mu_B=\prod_e dU_e\prod_p W_\beta((-1)^{B_p}U_p),\qquad
 W_\beta(G)=e^{\beta\operatorname{Tr}G/2}
                   \int f(V)f(G^{-1}V)dV .
$$
Central signs transport a representative and its insertions
only within a cohomology class. They cannot change adjoint
holonomies. No comparison of weights of inequivalent fluxes
is assumed. Use the height-one Hermitian Wilson kernel and
one Majorana with positive Berezin exponent in increasing
site, spin and real-color order,
$$
 D=(1+\Gamma\,{\rm sign} H_W)/2,\quad
 C=J_{\rm spin}^{-1}\Gamma,\quad D_m=D+m(1-D),\quad
 c_1=[m]\operatorname{Pf}(CD_m),\quad
 z_1=\int c_1\,d\mu_B=[m]Z_{B,m}.
$$
Use $\operatorname{Pf}C=1$ on the full torus. A09 and the
F/anchors transfer give odd zero-pair number on the admitted
support. The empty pairing vanishes. The cofactor is positive
on exactly one kernel line and vanishes with extra zeros.
Retain undivided higher words on every stratum. Positivity
$z_1>0$ at sufficiently large refinement uses F/anchors §2.
The formal coefficient introduces no sea mass or change in
the gauge law.

## Domain and conditional inputs

Take $d=aN=3^i$, $n_s=n_0dL^s$, $n_0=32\cdot3^{j_0}$,
$L=3^{k_0}$ and $a^{-1}=n_0 L^J$. Keep the common
untwisted A fit of AP target §1 at each depth and period,
$\beta=\beta_J^A-2\kappa_{\rm collar}\asymp x_J$,
including both kinetic tests, the stationary history, all
subtractions, the scalar compensation $u_0^A$ and fitted waves.
Use $x_s=x+11s\log L/(3\pi^2)$,
$b_s=\lceil(\log x_s)^2\rceil$,
$S_y=\exp((\log\log y)^2)$, $\tau_s=S_{x_s}/\sqrt{x_s}$,
$w_s=\tau_s/\sqrt{x_{s+1}}$. Keep the original displacement
$xz/[8(1+\log x)^{30}]$ with fixed predicates. Only real data
are needed for the normalized readings. Stop on the odd
charts at $s_*=\min\{s:n_0L^s\ge4\tau_0^{-1/2}\}$ and assume
$J\ge s_*+1$.

* **Branch data.** Use the actual unmarked extension and
  input hypotheses of Odd/charts through that stop, including
  its common lifted histories, full deciding supports,
  normalized channels, exact centered ket substitution at
  held output, $16w_s$ domain, ordinary small vertices and
  terminal absolute factors. Use the individual local bounds
  specified in [sources](sources.md) from N and A on these
  extensions. In particular use the guarded, compatible
  rectangular kernel estimates of Rows with the actual
  width, smooth stationary response and the separate
  analytic wave disk. Retain the ordered comparison
  construction and reduction on intact data. No bound on
  a final neutral pairing implies these hypotheses.
* **Complement.** The seed-free principal and unforced
  connected steps are proved here. To include the other
  components and iterate, require Hard (7)–(16) on the
  actual branch assignments, with all its prerequisites,
  startup, coverage, weighted input invariant, tilted seed
  and grouped tail gains, and failed-mask restoration.
  Require the regular and exceptional estimates with
  arbitrary fixed spare cover units used there. Apply them
  to the rescaled occurrence disk, retaining designated
  marked occurrences and all assignments. The local
  multiplicity extension for contacts is in physical §2.
  The exact Hard packet was pending separate parent review
  at delegation. Its results remain conditional here.
* **Margins.** Fix reserves, a smoothing order at least six
  for gauge rows, the original four-box auxiliary fermion
  column and a Hard exponent $1\le p<2$. Require
  $C_{J_{\rm smooth},p}L^{2p-4}\le1/2$, (1) with
  $\delta\le1/4$, and the large-$L$ margins in (4)–(9).
  Then take the prescribed repair constants, large slot
  weight, sufficient delay and side margins for every lift.
  These are tests on an existing fit. No tuning to the
  external law occurs.
* **Lower bound.** Only the normalized rates in restoration
  require Odd/normalization (18), including its separate
  unmarked holomorphic upper estimate, real comparison and
  reference hypotheses. Use the common targets of that
  result, with onset depending on side and target. An
  already specified target might be exceptional. For (22)
  also use the actual local moment bound of F/sources (15)
  at a sufficiently large fixed physical side. The estimates
  without that input or denominator are displayed separately.

Outstanding are verification of those unmarked, complementary
and normalization hypotheses for a given implementation, a
polynomial or bounded critical multiplier, and formalization
of the analytic estimates. No result here concerns unrestricted
joint growth of period and depth, absolute variation before
gauge integration, singular-value lists, arbitrary spectators,
coarse noisy probes, a physical gap, a continuum theory or
a score change.
