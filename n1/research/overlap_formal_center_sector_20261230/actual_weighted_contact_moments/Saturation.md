# Massless complementary products and the compact odd pair

This is a paper argument for #1655, in the notation of [Tail](Tail.md) and
[F §§1–4](../../overlap_d11_nonexact_center_flux_20261226/sources.md).
The main input is §§2–4 of F at §1's **pure open** good event. We use
the all-onset fitted choice identified in Tail §2, or more generally
$M_T s=o(\delta^4)$ in its logarithmic ranges. The constants may depend
on the fixed support and the orders. One physical tile with fixed positive
margin contains the entire compact region, including the extra cutoffs
below. Onset may depend on this region. Use the same gauge field for
every insertion. No normalization is needed in §§1–3.

## 1. Notation and the exceptional set

Write $z_j=\int c_j\,d\mu_B$ with $c_j=[m^j]p_m$, and $Z=Z_{0,0}$ in
the untwisted sector at **the same cutoff and coupling**. The subscript of
$z$ refers to a coefficient, not to a sector. Put
$\delta=\beta^{-1/60}$, $u=\beta^{-1/10}$, $v_0=\beta^{-1}$.
In particular $a\ll v_0<u<1/2$ eventually. The three spectral cutoffs
serve different purposes. No sea mass occurs.

Take the common bad event $F_T$ in F, enlarged within its quoted
construction to cover the support with margin. Outside it, for each
underlying column $v$ of F (14) we have
$$
 \|v\|\le C,\qquad \|\mathbf1_{[0,u]}(|D|)\bar v\|\le C\delta .        \tag{S1}
$$
We use F (21), lines 334–363, including the covariant low-mode form
bound, tree and Poincaré estimates. The norms count the actual spin and
color slots. Everywhere $\|v\|\le C\sqrt\beta$, including rank loss.
For any fixed collection of mixed minors take the nonnegative factor
$$
 R=\prod_b|\det M_b|^{p_b}\prod_i|\det M_i-\det M_i^*|^{r_i},
 \qquad r=\sum_i r_i
$$
with fixed nonnegative powers (omit zero powers). This permits repetitions,
different tag types and linear combinations by the triangle inequality.
By Tail §1, $R\le C\delta^r$ off $F_T$, and $R\le C\beta^D$
everywhere for a fixed $D$. The comparison matrices have precisely F's
spin pairing and clover factors. The result also applies to each scalar
matrix entry. A Borel spectator of modulus at most one costs nothing.

The exceptional comparison needed here is
$$
 \int_{F_T} C_0(v_0)\,d\mu_B\le Z\exp(-c n^4\delta^4),               \tag{S2}
$$
where $C_0(v_0)$ clips every singular value below $v_0$ before taking
the square root of their product. To isolate the input, use
[D pressure](../../overlap_d11_nonexact_center_flux_20261226/pressure.md)
lines 32–41 and (5) only, with the pure **untwisted** boundary gluing
in F lines 55–69. Explicitly
$$
 \int C_0(v_0)^2d\mu_B\le e^{CVs} Z^2/G_0,\qquad
 \mu_B(F_T)\le G_0 e^{C(1+\beta)V/n}P_{\rm op}(F_T).
$$
Here $G_0=\int d\mu_0$ is pure untwisted gauge mass. In the second
inequality drop joining weights in shifted units, integrate the independent
internal tiles, and use the heaviest reflected boundary bin to lower
bound the shifted $G_0$. Both shifts have $6V$ faces. The first inequality
uses the untwisted clipped second moment and $O((1+\beta)N^3)=O(Vs)$.
Apply Cauchy–Schwarz, $P_{\rm op}(F_T)\le e^{-c n^4\delta^4}$ and
$Vs=o(n^4\delta^4)$. This proves (S2) without a lower bound in sector
$B$. A polynomial factor in $\beta$ or $d$ is harmless after decreasing
$c$. The argument is **not** a fast-cube estimate.

We also use, at any fixed $j$,
$$
 \int_{F_T} c_j\,d\mu_B\le Z e^{-c n^4\delta^4}.                     \tag{S3}
$$
Indeed the even-side spectral polynomial is
$m^q\prod_b(s_b^2+(1-s_b^2)m^2)$ with $q$ the number of zero skew
pairs. There is one factor for each nonedge doublet of skew pairs.
If $q\le j$, each term of $c_j$ replaces the $q$ zeros and
$(j-q)/2$ doublets, costing at most $v_0^{-j} C_0(v_0)$ per term.
At most $(1+6V)^j$ terms occur. If $j<q$ or the parity is wrong
the coefficient vanishes. Since $\log V=O(\beta)=o(n^4\delta^4)$,
(S2) absorbs this cost at every fixed order. Consequently
$$
 \int R c_j\,d\mu_B\le C\delta^r z_j+Z e^{-c n^4\delta^4}.           \tag{S4}
$$
In particular this applies to products of errors in overlapping minors.
Using (S4) at $j=h$ as a *relative* estimate requires a comparison of
$z_h$ to the remainder. The needed scale and a separate pressure
hypothesis are made explicit below.

## 2. A smaller coefficient budget for unrestricted ordinary pairs

Let $\sigma_1\le\cdots\le\sigma_{6V}$ list the massless singular
values **once per skew pair**. They include $q$ zeros and possibly
ones. Nonedge positive values occur in doubles, as above. Let $H_t$
be the sum of absolute atoms of [bands (2)](../../overlap_adjoint_20261205/overlap_clover_bands_dec23.md)
for **one fixed** choice of $2t$ ordinary tags, before grouping identical
lists. Use a measurable skew basis on the multiplicity strata. Our
estimate holds for every such basis and bounds the basis-independent
grouped variation. At $t=0$, $H_0=c_0$. Define
$$
 A_0=c_0,\qquad
 A_l=\mathbf1_{\{\sigma_l\le a\}}\prod_{j>l}\sigma_j\quad(l\ge1),
 \qquad B_l=a^l\int A_l\,d\mu_B .                                    \tag{S5}
$$
Use zero beyond the end of the list. These are nonnegative, unnormalized
scalar budgets determined by the original operator. There is no inverse at
zero. A threshold tie is kept in full. We prove, for each fixed $t$,
$$
 \boxed{\displaystyle
 \int R H_t\,d\mu_B
 \le C_t\,\delta^{r+2t}\sum_{l=0}^t B_l+
            Z e^{-c n^4\delta^4}.}                                    \tag{S6}
$$
The $B_l$ can be bounded by the original mass coefficients as follows.
Set $U_j=a^j z_j$. For $1\le l\le t$,
$$
 B_l\le (1-a^2)^{-l/2}
       \big(U_l+\sqrt{U_{l-1}U_{l+1}}\big),\qquad B_0=U_0.           \tag{S7}
$$
This is a finite-degree bound in vacuum coefficient units for the
**entire** undivided ordinary variation, including every zero mode.
In particular with benchmark $Z+\sum_{j=0}^{t+1}U_j$ the relative cost
is $O_t(\delta^{r+2t})$. One can use the smaller, spectrally local
budget in (S5) directly. Neither estimate asserts that the benchmark
is comparable to $z_h$. For $t=1,2$ the available expressions beyond
$B_0$ cost at most
$$
 (1-a^2)^{-1/2}a(z_1+\sqrt{z_0z_2}),\qquad
 (1-a^2)^{-1}a^2(z_2+\sqrt{z_1z_3}),
$$
respectively. If the support parity $q\equiv h\pmod2$ is available,
only the first term in (S7) is needed at $l\equiv h$, and only the
geometric mean otherwise. For odd parity $B_0=0$ and $B_1=a z_1$.

**Proof of (S6).** In the unitary skew splitting $CD=Q(\oplus \sigma_jJ)Q^T$
the absolute atom for $I$, $|I|=t$, is
$$
 a^t|\det(V_o\bar Q_I)|\prod_{j\notin I}\sigma_j
$$
with $V_o$ the underlying $2t$-row stack. The original sign and phase
before absolute values are $(-1)^t\det Q$. Put $x_j$ equal to half
the sum of squared column lengths of the two associated columns of
$V_o\bar Q$. Hadamard and AM–GM give $|\det(V_o\bar Q_I)|\le\prod_{j\in I}x_j$.
Off $F_T$, (S1) gives
$$
 \sum_{\sigma_j\le a}x_j\le C t\delta^2,\qquad
 \sum_{\sigma_j>a}\frac a{\sigma_j}x_j
 \le C t(\delta^2+a/u)\le C't\delta^2.                              \tag{S8}
$$
Indeed $\bar Q$ diagonalizes $D^\dagger D$, so the squared row
contribution in a band is the squared projection of the conjugate
column. Use (S1) up to $u$, then the full norm above $u$.

When $I$ uses $l$ slots with $\sigma_j\le a$, restore its other
$t-l$ slots by using the factors $a/\sigma_j$ in (S8). The remaining
complementary product is maximized by deleting the first $l$ entries,
hence is at most $A_l$, also when it vanishes. This uses reciprocals
only for singular values **strictly above** $a$. Sum products of the
$x_j$ on the two disjoint sets using the elementary symmetric bounds
by powers of sums divided by factorials. The cost at fixed $l$ is at most
$$
 a^l A_l\frac{(Ct\delta^2)^t}{l!(t-l)!}.
$$
For $t=0$ read the factor as one. Multiply by the common $R$ and
integrate the good part, enlarging the nonnegative budgets to all fields.

On $F_T$ every complementary product is at most $v_0^{-t}C_0(v_0)$,
including fields on which $c_h=0$. Here $\sum_j x_j\le Ct\beta$.
The same elementary symmetric bound costs at most
$C_t(a\beta^2)^t C_0(v_0)$ for the variation. Apply (S2) with
$R\le C\beta^D$. This proves (S6).

**Proof of (S7).** We may suppose $A_l>0$, hence $q\le l$.
If $l-q=2p$, take the quadratic terms for the first $p$ nonedge
doublets in $c_l$ and constants for the rest. This gives
$c_l\ge (1-a^2)^p A_l$. If $l-q=2p+1$, the last removal takes
only half the next doublet. Completing that doublet is possible since
$\sigma_l\le a<1$. The products after $l-1$ and $l+1$ deletions have
geometric mean $A_l$, including threshold ties. The previous argument
gives $c_{l-1} c_{l+1}\ge (1-a^2)^{2p+1} A_l^2$.
Integrate and apply Cauchy–Schwarz **on this gauge law**. This proves
(S7). A sharper option in (S7) freezes factors for all doublets with
$s_b>a$ at their constants before extracting coefficients. It suppresses
all high spectral contributions to those budgets and still dominates
the same selected terms.

In particular a same-degree bound with no adjacent product is generally
false at the algebraic level. For slots $(0,1/3,1/3,1)$ and threshold
$1/3$, deleting the zero and one $1/3$ leaves $1/3$, while
$c_2=0$ and $(1-1/9)(1/3)^2=c_1c_3$. [Exact tests](skew_checks.py)
cover this case and unequal spectra. This example concerns skew algebra,
without a claim that this list alone is an overlap spectrum on a torus.

## 3. Localization of the actual zero pair

There is a stronger estimate for the two ordinary slots saturating
a single zero pair. This first applies on the stratum $q=1$ without
any parity premise. Write $P_0$ for the kernel projection. In source
order the coefficient on this stratum is
$$
 W_{ij}=a c_1 v_i^T P_0 C^{-1}v_j .                                  \tag{S9}
$$
Set $W_{ij}=0$ elsewhere for now. The sign agrees with F (18) after
the order change to left sources. We claim
$$
 \boxed{\int R |W_{ij}|\,d\mu_B
 \le C a\delta^{r+2}d^{-4} z_1 + a Z e^{-c n^4\delta^4}.}           \tag{S10}
$$
The $d^{-4}$ and $\delta^2$ gains multiply. Using only a global
low-band projection and, separately, a pointwise local kernel trace
would give the smaller of two bounds and lose this product.

Indeed let $K$ be the fixed compact support. Choose a real cutoff
$\chi$ equal to one on $K$, with a fixed physical Lipschitz constant
and support in a slightly larger compact set. Let $K'$ include the
support of $\chi$ with another fixed positive margin, all inside the
chart. Use sitewise multiplication, sampled at the fine spacing.
The signed kernel bound $\|D(x,y)\|\le C e^{-c\,{\rm dist}(x,y)}$
in lattice steps follows uniformly from the original Wilson gap and
[finite-range approximation](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md)
as used in D pressure lines 97–121. For distance $j$ use a polynomial
of range $<j$ and error $Ce^{-cj}$, and contraction at bounded distance.
A ball shell has at most $C(1+j)^3$ sites on the torus. Thus the row and
column sums in the commutator cost $Ca$ by the Lipschitz bound. For
columns outside $K'$ a nonzero entry must traverse distance $\ge c/a$,
and both sums there are at most $Ce^{-c'/a}$. Schur's bound gives,
for a unit kernel vector $z$,
$$
 \|D\chi z\|=\|[D,\chi]z\|
 \le Ca\|\Pi_{K'}z\|+C e^{-c'/a}.
$$
The component of $\chi z$ above $u$ has norm at most this right side
divided by $u$. Since $v$ is supported on $K$, (S1) on the other
component yields off $F_T$
$$
 |v^T z|=|\langle\bar v,\chi z\rangle|
 \le C(\delta+a/u)\|\Pi_{K'}z\|+Ce^{-c''/a}
 \le C\delta\|\Pi_{K'}z\|+Ce^{-c''/a}.                              \tag{S11}
$$
On $q=1$ put $T_{K'}=\operatorname{Tr}(\Pi_{K'}P_0)/2$, in $[0,1]$.
Squaring and summing over two orthonormal kernel vectors bounds
$\|P_0\bar v\|^2$ by $C\delta^2T_{K'}+Ce^{-c'''/a}$.
The antiunitary $C^{-1}$ followed on its input by conjugation preserves
the kernel by charge symmetry and normality. Hence
$\|P_0 C^{-1}v_j\|=\|P_0\bar v_j\|$. This proves the same bound for
$|v_i^TP_0 C^{-1}v_j|$ by Cauchy–Schwarz. It needs no assumption on
the chirality of the two test rows.

Only $q=1$ supports $c_1$, by the spectral polynomial. Signed translations
and the compensating central changes from F §§1,3 preserve both $c_1$
and $\mu_B$, and conjugate the kernel projection by the corresponding
slot permutation and signs. Each site's half trace therefore integrates
against $c_1\,d\mu_B$ to $z_1/V$. Consequently
$$
 \int c_1 T_{K'}\,d\mu_B=\frac{|K'_a|}{V}z_1\le C d^{-4}z_1
$$
with $K'_a$ the sampled sites, extending $T_{K'}$ by zero off $q=1$.
This is a weighted equality before division. The small exponential
term in (S11) is $o(\delta^2 d^{-4})$ in the stated geometry.
On $F_T$ use $|W_{ij}|\le Ca\beta c_1$ and (S3). This proves (S10).

For an odd label, **if** the support parity in D anchors holds, the
stratum $q=0$ is absent and all $q>1$ give zero with two ordinary
slots. Then (S9) is the full ordinary pair at zero mass. By F (16),
the actual coefficient with $k$ equations and $k+2$ ordinary labels
is a signed sum over the two ordinary labels left over, each term
a mixed minor times (S9). Thus (S10) bounds its absolute integral
with $r=0$ and the same $a\delta^2 d^{-4}$ leading factor, or with
$r=1$ and $a\delta^3d^{-4}$ for the error on replacing each mixed
minor by its F target. No value has been assigned to a divided
propagator on the kernel. Without support parity a $q=0$ ordinary
pair may also occur, and (S6) applies to the full coefficient.

There is also a bound requiring **no pressure comparison**. Let
$R$ be a product of absolute mixed minors, and let $\nu$ count all
$Y$ tags including the two ordinary rows in (S9), with multiplicity.
All fields satisfy $\|P_0\bar v\|^2\le\|v\|^2\operatorname{Tr}(\Pi_KP_0)$
for a row with support in $K$. Use the pointwise row powers of
[Witness](Witness.md) and translate the trace. This gives
$$
 \int R|W_{ij}|\,d\mu_B\le C a\beta^{\nu/2}d^{-4}z_1
$$
for $\beta\ge1$. In particular the compact all-polar bound is
uniform after normalization whenever $z_1>0$, with no lower rate.
For mixed clover labels one may take the minimum of this bound and
(S10). On the all-onset selection the latter replaces every
fixed power loss by a $\delta^2$ gain in the leading term.

## 4. Normalization and the connected two-pair test

Read (S2)–(S10) as unnormalized bounds, including when $z_h=0$.
For the relative conclusions below require $z_h>0$ and, to absorb
the exceptional remainder, the quantitative condition
$$
 \log_+(Z/z_h)=o(n^4\delta^4).                                       \tag{S12}
$$
This is weaker on these geometries than the full comparison (3) of
D pressure, which would imply it by $Vs=o(n^4\delta^4)$. When using
that imported claim, its lower-bound proof, including the sector
inputs, is a dependency. The finite Lean results in this packet
do not imply (S12). Finite qualitative positivity alone does not
give it either. In odd sectors neither a positive first coefficient
nor its asymptotic lower comparison is taken for granted.

Under (S12) one obtains $O(\delta^r)$ for the mixed products in (S4) at $j=h$
relative to $z_h$, and $O(a\delta^{r+2}d^{-4})$ in (S10) relative
to $z_1$ for $h=1$. Analogous $L^1$ estimates for mixed ordinary
coefficients follow from (S6) by summing over the finitely many
unpaired lists, for $k$ equations and $k+2t$ ordinary labels.
Using those estimates relative to $z_h$ still requires control of
the displayed $B_l/z_h$, or a bound specific to the surviving terms.
For example at $h=0$, $t=1$ the unresolved low part can be isolated
as $a\int_{\sigma_1\le a}\prod_{j>1}\sigma_j\,d\mu_B$.
No high-mode count by itself pays this low part. At every fixed
$t$, if all ordinary slots in (S6) have $\sigma>a$ (the sum over
such lists), only $B_0$ occurs. This last piece is thus controlled
in vacuum units without further spectral estimates.

For two pairs let $L_{ij}=\int c_h M_{ij}\,d\mu_B$ and
$T=-\int c_h\det M\,d\mu_B$ in **left-source** order. With
$E=M-M^*$, exact expansion gives the undivided identity
$$
 z_h T+\det L
 =\det\left(\int c_h E\,d\mu_B\right)
      -z_h\int c_h\det E\,d\mu_B .
$$
The terms linear in the error cancel. Put
$D_{ij}=\int c_h|E_{ij}|^2\,d\mu_B$. Cauchy–Schwarz on each product
gives
$$
 |z_h T+\det L|
 \le 2z_h(\sqrt{D_{11}D_{22}}+\sqrt{D_{12}D_{21}})
 \le C\delta^2z_h^2+z_h Z e^{-c n^4\delta^4}.                      \tag{S13}
$$
In the last inequality use (S4) with $r=2$. This quantifies exactly
what would be lost by computing the determinant after averaging.
The scalar-matrix example in the previous integration supplier shows
why the correction generally persists at finite cutoff. In particular
an $O(\delta^2)$ error in the normalized two-pair comparison to the
negative determinant of the one-pair means under (S12) is distinct from the
$O(\delta)$ comparison to F's prescribed target. No independence of
the entries or factorization of the gauge and fermionic laws is used.

## 5. A volume gain for every singular stratum

The cutoff argument in §3 also sharpens (S6) with **any** number of
ordinary pairs when the kernel is nonempty. For $t\ge1$ let
$B_l^{+}=a^l\int\mathbf1_{1\le q\le t} A_l\,d\mu_B$. Then
$$
 \boxed{\int_{\{q\ge1\}}R H_t\,d\mu_B
  \le C_t\delta^{r+2t}d^{-4}\sum_{l=1}^t B_l^+
       +Z e^{-c n^4\delta^4}.}                                     \tag{S14}
$$
With odd support parity this covers the whole integral. If $q>t$
there are too many zero slots for a nonzero complementary product.
On a stratum $1\le q\le t$ each surviving product selects all $q$
kernel slots. In particular one may mark any one of them and
upper bound by summing over all choices. Applying (S11) to each of
the $2q$ kernel columns and the $2t$ ordinary rows gives
$$
 \sum_{\sigma_j=0}x_j
   \le C_t\delta^2\operatorname{Tr}(\Pi_{K'}P_0)+C_t e^{-c/a}.
$$
For $l$ low slots the other $l-1$ low choices and all $t-l$ high
choices are bounded by (S8) as before, at cost $C_t\delta^{2(t-1)}$.
One may drop all exclusion constraints among these choices after
the complementary product is bounded by $A_l$ and the high slots
are paid for as in §2. Multiply by $R$ and remove the good-event
restriction on the resulting nonnegative majorants. On each stratum
the weight $A_l\mathbf1_{\{q=q_0\}}$ is translation invariant under
the signed compensation, exactly as for $c_1$. The full trace is
$2q_0$, so the integral with the restricted trace costs precisely
$2q_0|K'_a|/V$ times the stratum integral without it. This proves
(S14), using the same exceptional estimate as in (S6).
No product of $q_0$ independent site probabilities is used. There is
only one volume gain. A bound for the budgets $B_l^+/z_h$ with
$l>1$ is still needed for an all-order relative statement.
