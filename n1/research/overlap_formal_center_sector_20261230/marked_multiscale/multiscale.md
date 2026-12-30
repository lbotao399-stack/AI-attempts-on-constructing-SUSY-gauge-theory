# A localized bound and a terminal gain

Under the [unmarked inputs](README.md), use the [anchored step](step.md).
This argument strengthens the last part of W/moments for the 28 indicated
classes. First we control coefficients prior to the last pairing. A
lower bound on the compensated empty integral enters only in §4.

## 1. A finite dictionary giving the exact exponential

Fix the $k$-element subset of (W1). Use its $2k$ odd labels, each split
by original site as in local §1, with radius $\alpha$ per label.
At each site $v$ introduce **three** independent commuting square-zero
variables of radius $\gamma^2$, each multiplying the entire signed
color sum $M_{v,\tau}$. No site color is singled out. These products
are used on the left of the actual source ket.

After forming the full product, send a monomial using $j$ of the
three variables at $v$ to $z_v^j(3-j)!/6$. This linear map is a
contraction in the absolute coefficient norm with radius $\gamma^2$
on $z_v$. It is deliberately **not multiplicative**. In particular do
not apply it separately to a previous scalar and an active factor.
There are $\binom3j$ identical microscopic choices, giving precisely
$1/j!$ after this map. Since $M_{v,\tau}$ is a sum of three even
square-zero line words, $M_{v,\tau}^4=0$. Hence the mapped microscopic
product is $\prod_v\exp(z_v M_{v,\tau})$. The integrated ket expansion
is coefficientwise linear in that product. Identifying the $z_v$
recovers $M_\tau^q/q!$ exactly, at no extra cost. The formula still
works if some site powers vanish earlier. Likewise identify the odd
copies with their original labels, discard collisions, and restore
$(-1)^k\sigma^k$ as specified in README. All the projections preserve
external degree on nonzero terms.

## 2. Inflated costs and spatial information

For $J\ge1$, let $r$ count steps from the fine end, and take
$$
 R_r=a^{-1}L^{-3r/5},\qquad
 \alpha=(aQ(1+k))^{-1},\qquad \gamma=a/Q .
$$
Here $R_J=n_0 L^{2J/5}\ge1$. Multiply every marked term of degree
$m$ at step $r$ by $R_r^m$ in addition to its original radii.
This is multiplicative prior to specialization. Take
$E=C_0^{-1}(1+x_J)^{-M}$ with fixed $M>0,C_0\ge1$ sufficiently
large for $p_s E\le1/4$ at every step. The fine input per anchor
with first-step inflation costs at most
$C(2k a^2\alpha R_1+3\gamma^2 R_1^2)\le C'/Q$. The fixed stencil
functions and raw slots are in $P_{\rm raw}$. Take a single
$Q=C(1+\beta)^C\ge1$ large enough for $P_{\rm raw}C'/Q\le E/2$.
All these choices are independent of the side, label counts and
depth except for the displayed dependence on the bare parameters.
The first-step series sums to at most $E$.

The minimum positive degrees are one for odd, two for even.
With (S3) this gives an inflated multiplier at most
$C(L^{1/2-3/5}+L^{1-6/5})\le1/2$ by the choice of $L$.
The nonlinear sum may keep its old inflated radii. Thus if the
incoming active cost is $D\le E$, active plus fresh scalar cost is
$\le D/2+p_sD^2\le 3D/4$. Hence both costs after step $r$ are
bounded by $E_r=E(3/4)^{r-1}$. This induction applies to the uncompressed
algebra with all sites and labels present. Keep earlier extracted
scalars outside.

Let $S$ denote the sum of newly extracted scalar polynomials from
all steps at their **original** radii (radii refer to norms).
By charge every term has degree a positive multiple of four. There
are $N^4 L^{-4r}$ roots after $r$ steps. Thus the absolute norm,
even retaining the individual extraction records, satisfies
$$
 \|S\|\le s_0= d^4\sum_{r=1}^J E_r L^{-8r/5}
              \le E d^4/(L^{8/5}-1).                                \tag{M1}
$$

There is a spatial refinement. Measure the diameter of the original
insertion sites with the physical torus graph distance in **fine
lattice units**. For a scalar record at step $r$ on cover $n$, the
diameter is bounded by $C L^r b_{J-r}(1+n)$. To see this, project all its original
sites, use the connected cover in (S1), and lift a shortest path back
through cells including the two endpoint cell diameters. This argument
uses only physical positions and does not require a common gauge lift.
Spending one unit of the support exponent gives, for the sublist
of diameter at least $H$, writing $\nu=8/5+\log_L(4/3)<2$,
$$
 \|S_{\ge H}\|
 \le C E d^4 \sum_{r=1}^J L^{-\nu r}\exp(-c H/(b_J L^r))
 \le C_L E d^4(1+H/b_J)^{-\nu}.                                    \tag{M2}
$$
For $H/b_J>1$, split at $L^r=H/b_J$ and use $e^{-cu}\le C u^{-2}$
on the small-scale side. Both sums are geometric. For $H/b_J\le1$
use (M1). This is a bound on connected extraction records. Products
of several smaller records need not obey this diameter bound.

## 3. The first nontrivial degree and the all-order terminal bound

At the terminal level, including the scalar compensation $e^{-u_0^A}$,
write the exact density as
$$
                e^S(K_\emptyset+K_{\rm act}).                        \tag{M3}
$$
Here $K_\emptyset$ is the unmarked compensated density on that same
twisted box. $K_{\rm act}$ is the part with at least one active
increment, including all remaining missing-mask corrections.
For almost every terminal configuration on the assigned domains the absolute
coefficient sum in exterior Hilbert norm satisfies
$$
 \|K_\emptyset\|\le e^{C V_0},\qquad
 \|K_{\rm act}\|_{R_J}\le e^{C V_0}(e^{C V_0 E_J}-1)=:B_J .             \tag{M4}
$$
Use A/division_small (1) **at the level of its absolute factors**.
A projected unit slot has operator norm at most one. Sum the regular
log by the exponential series, and bound disjoint packings by ignoring
their exclusions in the positive sum. Group terms by the number of
marked increments. At order $l\ge1$ the two exponential series give
the binomial majorant $(C V_0 E_J)^l/l!$, by assigning marked costs
to roots. The cost of the empty absolute factors, including the
common compensation, is at most $e^{C V_0}$. This is the terminal
argument of division_scalar 247–258 with no application of its
local scalar replacement (6).

Let $\mathcal P$ retain positive degrees divisible by four.
In $\mathcal P(e^S K_{\rm act})$ the active factor has **positive**
degree, and this degree too is divisible by four. Consequently
$$
 \|\mathcal P(e^S K_{\rm act})\|\le e^{s_0} R_J^{-4}B_J,\qquad
 \|\mathcal P(e^S K_\emptyset)\|\le(e^{s_0}-1)\|K_\emptyset\| .        \tag{M5}
$$
The first inequality only spends inflation on the active factor.
One must not inflate all of $S$ to $R_J$ and use the resulting
extensive bound. The finite filter used here is proved in
[Marked.lean](Marked.lean). Both inequalities precede pairing and
hold before any label compression. For a nonintegral $R_J$, apply
the Lean one-term inequality to the integer $R_J^5=n_0^5 L^{2J}$
at unit cost, take the nonnegative fifth root, multiply by the real
cost and sum.

In **degree four**, the only possibilities are a single degree-four
scalar times $K_\emptyset$ or a degree-four active term times the
unit. Apply any diameter restriction $\ge H$ on these uncompressed
monomials, including any further selection of original labels and sites
fixed independently of links and tags. Thus at the
original radii we have the pre-pairing bound
$$
 C_L E d^4(1+H/b_J)^{-\nu}\|K_\emptyset\| + R_J^{-4} B_J .            \tag{M6}
$$
Linearity and the retained original site labels give the same
restriction on the actual microscopic coefficient after integration
and specialization. At a fixed positive physical separation
$H\ge \epsilon/a$ this gains $a^\nu$
at fixed side in the weighted coefficient. In fact there is
**no logarithmic loss** from the cover. Only short outputs are
extracted, so writing $s=J-r$ gives the necessary condition
$\epsilon n_0 L^s\le C_L b_s$. Since $b_s\le C b_0(1+s)^2$,
only finitely many $s$ independent of $J$ contribute. Substituting
$E_rL^{-8r/5}=(4E/3)(n_0a)^\nu L^{\nu s}$ in (M1) bounds the first term
by $C_{\epsilon,L,x} E d^4 a^\nu\|K_\emptyset\|$.
Also $R_J^{-4}=n_0^{-12/5}a^{8/5}$ and $B_J=O_{d,L,x}(E_J)$,
so their product is $O_{d,L,x}(E a^\nu)$. No positivity of spatially
restricted words is needed. For $k+q=2$ this covers the first
possible nonempty degrees, including $k=0$ or $q=0$ and exact kernel
saturations. The radii still have to be removed when reading an
individual unweighted coefficient.

**Separated clusters at any order.** On a selected uncompressed
monomial, join occurrences whose fine distances are strictly less
than $H>0$. Suppose some connected component has total degree nonzero
modulo four. In any realization by scalar records there must then
be a record of diameter at least $H$. Otherwise each record is
wholly in or out of this component, making its degree sum a multiple
of four. See the finite statement *crossing_record* in Marked.lean.
With $S=S_{<H}+S_{\ge H}$, that restriction removes all of
$\exp(S_{<H})$. The remaining exponential difference has norm at
most $e^{s_0}\|S_{\ge H}\|$, by marking one large record in its
series. Thus the corresponding sublist of $\mathcal P$ in (M3)
is bounded by
$$
       e^{s_0}\big(\|S_{\ge H}\|\|K_\emptyset\|+R_J^{-4} B_J\big).
                                                                    \tag{M6a}
$$
This includes an isolated pair or an isolated odd mark. At physical
separation it has the same $O_{d,L,x,\epsilon}(E a^\nu)$ gain.
Two distant individually neutral groups can be supplied entirely by
small records, which explains the extra condition compared to (M6).
The restriction is on selected label sets, before identification.

**A factor per residual degree.** At $H\ge\epsilon/a$ we can do
better. For a monomial let $f$ be the sum over its distance components
of the least nonnegative residues modulo four of their degrees.
For example, $4j$ mutually separated single odd labels give $f=4j$.
Restrict $\mathcal P$ to any such monomials with $f\ge F$ for a positive integer $F$.
Reinflate **only** the large scalar records and active terms to
$R_J$. Indeed the large records satisfy
$$
 \|S_{\ge H}\|_{R_J}
 \le V_0 \sum_{s:\,\epsilon n_0 L^s\le C_L b_s,\ s<J}
       E_{J-s} L^{4s}(R_J/R_{J-s})^4
 \le C_{\epsilon,L,x}V_0 E_J=:t_0 .
$$
This uses $R_J/R_{J-s}=L^{-3s/5}$, the short-support cutoff above,
and $E_{J-s}=E_J(4/3)^s$. In any product, within each component the
small scalar records contribute a multiple of four. Thus its residue
is at most the degree there carried by all the large records and active
terms together. Summing gives a minimum total inflated degree of $F$,
without requiring a lower bound on the number of large records.
For this finite step apply MarkedMultiscale.residue_sum and
residue_gain to the list of components in a surviving product,
with integer radius $R_J^5$, then take fifth roots as in (M5).
Consequently the pre-pairing cost on this sublist is at most
$$
 e^{s_0} R_J^{-F}
 \left[(e^{t_0}-1)\|K_\emptyset\|+e^{t_0} B_J\right].               \tag{M6b}
$$
The empty factor requires at least one large record here. This bound
is $O_{d,L,x,\epsilon}(E_J R_J^{-F})$ with no label-count dependence.
In particular $F=4j$ yields $R_J^{-4j}=n_0^{-12j/5}a^{8j/5}$.
Grouping by components is used only as a filter, never to estimate a
cardinality of partitions. At fixed $d,\epsilon$ the number of
components is itself at most $C(1+d/\epsilon)^4$ by packing
representatives. The gain depends on $f$, which can stay small
even at high external order.

## 4. Division only after integration

Let $D_B=e^{-u_0^A}z_0$ on the real fit. Integrate the exact
$K_\emptyset$ against the plus bra and remaining probability laws.
Since $S$ is a scalar polynomial independent of the terminal fields and tags by step §3,
this gives **exactly** $D_B e^S$. Therefore the original-radii
coefficient sum of the positive degree multiple-of-four part of
the compensated integral is at most
$$
             D_B(e^{s_0}-1)+ e^{s_0}R_J^{-4} B_J .                   \tag{M7}
$$
In (M6)–(M6b) one may likewise replace $\|K_\emptyset\|$ by $D_B$ after
integration. These inequalities concern absolute coefficients **of**
the integral. For unrestricted complete subsets their values with
the prescribed signs are nonnegative pointwise by (W2). For arbitrary
spatial restrictions there is no such assertion.

For $D_B>0$ only, divide (M7) by $D_B$. At each fixed $d$, the first
term after division tends to zero. The second tends to zero whenever
$D_B^{-1}=o(R_J^4/E_J)$ with fixed-side constants. In particular under
W/normalization (N4) this holds at almost every **common**
$t\in(0,1/8)$ at all sufficiently large $J$ for each side, simultaneously for the 28 twists, since
$J^{(1+\delta)m_d}L^{-8J/5}\to0$ for every fixed $m_d$.
Equivalently one can use any actual lower estimate satisfying this
condition for a specified $t$. The compensated empty contribution
cannot simply be replaced by its absolute packing bound if making
this inference.

Thus the divided sum is eventually at most one, simultaneously for
all the finite dictionaries in §1. Removing $\alpha^{2k}\gamma^{2q}$
and summing over subsets yields
$$
 I_{\sigma,k,q}\le \binom{n_\sigma}k
        (a Q(1+k))^{2k}(Q/a)^{2q}
 \le \binom{n_\sigma}k(Q'pa)^p(Q'q/a^2)^q/q!,\quad
       p=2k,\quad Q'=Q^2.                                           \tag{M8}
$$
Here $q!\le q^q$, $0^0=1$, $1+k\le2k$ for $k\ge1$, odd $k+q$
gives zero, and $(0,0)$ gives one. This pays (R8) on the stated
hypotheses with the same polynomial choice for each side even on
the full late-depth sequence. The **onset** can depend on $d,t$.
It gives no uniformity in arbitrary volumes. Earlier finite depths with
positive $D_B$ can retain the explicit (M7) multiplier. No inequality
between different sector partition functions is used.

### Optional uniform window from the same estimate

This corollary concerns (R8) only. Assume explicitly that the input
bounds above, the fitted $\beta\asymp J$ and W/normalization
(N1)–(N3), including holomorphy in the disk and real nonnegativity,
hold on the indicated family with their constants
uniform in $d,J$ and all 28 twists. Keep the common tests and tile
restrictions. Use $M>1$ in the choice of $E$. One can have a
**single onset** at a common generic target for
$$
                  d^4\log J\le\delta_* J                           \tag{M9}
$$
with a sufficiently small fixed $\delta_*>0$.

In fact W/normalization, in the proof preceding (N4), has at most
$C_{L,x} V_0$ relevant zeros counted with multiplicity per side,
depth and class. At depth $J\ge2$ exclude intervals of radius
$J^{-3}$ about their real parts simultaneously for all eligible $d^4\le J$ in this family.
Since $d=3^i$,
$\sum_{3^{4i}\le J}3^{4i}\le (81/80)J$.
The total excluded length is $O_{L,x}(J^{-2})$. Thus for almost
every common $t$, eventually at every such side and twist the
same Harnack and factor estimate gives
$D_B^{-1}\le\exp(C_{L,x}d^4\log J)$.
We have $s_0=O_{L,x}(J^{1-M})$ uniformly. From (M4),
$B_J\le C V_0 E_J e^{C' V_0}$ after enlarging the constants.
The normalized second term of (M7) is therefore bounded by
$$
 C J\exp(C''_{L,x}d^4\log J-\nu J\log L).
$$
Take $\delta_*$ with $C''_{L,x}\delta_*<\nu\log L$.
Both terms tend uniformly to zero. This uses the same $Q$ as (M8).
It neither covers unrestricted volume growth nor transfers other
fixed-period limits to this window.
