# What remains of the first quartet

Use R = low_rank_pressure/ranks.md at `757712ea760e6d794c32193f434b6d025916c9f9`
and the physical law of [README](README.md). Write $\lambda=a\rho^2$,
$x=A\lambda$ with $A>0$ fixed, $B_j=x^j/(j!)^{5/2}$,
$T_j=x j^{-5/2}$, $D_j=B_j Z_j/z_h$ and $r=h+2$.
The scale in this note is $u=\lambda^{r/2}$, with no $A$ in $u$.
Constants can depend on $A$, the chosen finite derivative menu
and the fixed physical side. Let $\sigma=\sigma_r$ and $s$ be the
kernel pair count, so $\sigma$ is called $s$ in local and averages.

## Actual weighted constraint

Use $q_e,a_e,k_u,v_m$ of [averages](averages.md), testing all three
axes and using its dyadic radii. The weights containing these variables
are extended by zero except on
$$
 \mathcal D=\{H_r>0,\ |\nu|=2h,\ \sigma<1/2,\ g_B>0\}.
$$
There use the minimum of $F$ even at ties. Put
$$
 \begin{aligned}
 A_*&=\sum_e a_e^2\min(1,q_e^2/u^2),\\
 W_m&=\sum_e a_e^2\min(1,q_e^2/u^2,\alpha^2 v_m^2/u^2),\\
 W_{\rm shell}&=\mathbf1_{\sigma\le u}\sum_{q_e\ge u}a_e^2/k_u,\\
 \mathcal R_m&=\min(1,\sigma^2/u^2)+W_{\rm shell}+W_m/m .
 \end{aligned}
$$
All are uniformly bounded. We have for every $m\ge1$
$$
 \boxed{\quad
 D_r\ \mathbb E_{\nu_r}\mathcal R_m\le C_A,\qquad
 \nu_r=H_r\,d\mu_B/Z_r .
 \quad}                                                             \tag{C1}
$$
Indeed $B_r/u^2=A^r/(r!)^{5/2}$, $H_r\sigma^2=c_h$ even at
rank loss and the two other terms are (L3) and (A6).
All projections, local inverses and jets are evaluated on the
*same* links as $H_r$. The constants need no lower bound on
an individual spectator. By (A7) one may replace $W_m/m$ with
$\sum_e a_e^2\sup_i w_i\min(1,q_e^2/u^2,\alpha^2v_i^2/u^2)$.

A falsifiable sufficient input for the full first quartet is thus,
for some fixed $\eta>0,m,p$ and all sufficiently fine cutoffs,
$$
                   \nu_r\{\mathcal R_m\ge\eta\}\ \ge\ \eta .       \tag{C2}
$$
One can test the analogous charge on disjoint subsets separately.
For instance (C1) bounds $B_r\int_{\mathcal R_m\ge\eta}H_r\,d\mu_B/z_h$
by $C_A/\eta$ without (C2). If $D_r$ diverges on a subsequence,
the corresponding $\mathcal R_m$ goes to zero in probability and
in every fixed finite positive moment. This conclusion is under the
deleted measure. A lower bound just under $c_h\,d\mu_B/z_h$ would
miss the required tilt.

## A recursion with the derivative cost untruncated by spectators

For each fixed $m\ge1$, at $r+2m\le K$,
$$
 D_r\,\mathbb E_{\nu_r} A_*
 \ \le\ C_{A,m}\left(1+
          (\lambda^{hm}D_{r+2m})^{1/(m+1)}\right).                 \tag{C3}
$$
On $\mathcal D$ the $i$-th hard singular value $v_i$ is
$\sigma_{r+2i}$ by (L1), with the unit convention for the end.
In particular $H_r=H_{r+2m}\prod_{i\le m}v_i^2$ for fixed $m$
at fine cutoffs. By (C1) the part with $v_m\ge u$ costs at most
a constant, since $W_m\ge\alpha^2 A_*$ there ($0<\alpha<1$).
On $v_m<u$,
$$
 H_r A_*\le
 (H_r A_* v_m^2/u^2)^{m/(m+1)}
 (H_{r+2m} A_* u^{2m})^{1/(m+1)} .
$$
Apply Hölder. In $B_r/z_h$ units the first base integrates
to at most $C_{A,m}$ by $W_m\ge \alpha^2 A_*v_m^2/u^2$.
The second costs $C B_r u^{2m}D_{r+2m}/B_{r+2m}$.
The power here is $\lambda^{rm-2m}=\lambda^{hm}$, proving (C3).
In particular a divergence with $\mathbb E_{\nu_r} A_*\ge\eta$
forces $D_{r+2m}\ge c_{A,\eta,m}\lambda^{-hm}D_r^{m+1}$ for
**every fixed** $m$ eventually along it. The constants depend on
$m$. One cannot send $m$ to an extensive rank by this argument.

There is a version without a fixed-$m$ constant. If
$\mathbb E_{\nu_r} A_*\ge\eta$, (C1) implies
$\mathbb E_{\nu_r}[A_*;\ v_m>\delta u]\le C_A m/(\delta^2 D_r)$
for $0<\delta\le1$ (always restrict to $\mathcal D$).
Taking $\delta^2=2C_A m/(\eta D_r)\le1$ forces
$$
 \frac{D_{r+2m}}{D_r}
 \ \ge\ \frac{\eta}{2\|A_*\|_\infty}
 \left(\frac{\eta A^2D_r}{2C_A m\lambda^h}\right)^m
 \left(\frac{r!}{(r+2m)!}\right)^{5/2}.                            \tag{C4}
$$
Indeed on $\mathcal D\cap\{v_m\le\delta u\}$ the $A_*$-weighted
probability is at least $\eta/2$, giving probability at least
$\eta/(2\|A_*\|_\infty)$. There $H_r\le(\delta u)^{2m}H_{r+2m}$.
This holds through $r+2m\le K$ by the duplicate slots. It
makes explicit why a bound only on an extensive tail does not
automatically pay for a slowly growing first-rank defect.

## The last clipped index

On the event $E_r$ of (Q1) one has $v_1>T_{r+1}$ on $\mathcal D$.
Since $T_{r+1}/u=A(r+1)^{-5/2}\lambda^{-h/2}$, (C1) gives
$$
 \frac1{z_h}\int_{E_r}\mathcal C(x)
 \left[\min(1,\sigma^2/u^2)+A_*\right]\,d\mu_B\le C_A .             \tag{C5}
$$
Here $\mathcal C(x)=B_r H_r$ on $E_r$. The same bound applies
within the corresponding term of (Q1), up to $e^{5/2}$, by its
pointwise proof. Thus on this shell a fixed positive sum of
local opening weights suffices with **no** crowding hypothesis.
At $E_{h+1}$ the two equal slots give $\sigma>T_r$ and
$B_{h+1}H_{h+1}\le (B_{h+1}/T_r)c_h$. The $E_h$ term is
$B_h c_h$, and there is no smaller index. Their combined cost
is $O_A(\lambda^h)$. The $E_r$ estimate is distinct from the
full $D_r$ estimate since the latter also integrates $H_r$ at
other last indices. The constant-floor count identity (R9)
alone does not quantify $A_*$ or $\mathcal R_m$ conditionally.

## Two real obstructions to upgrading the local argument

1. By [block](block.md) (B12) and P/degree (3) at $k=1$,
   under the indicated smooth index inputs, every flux has open
   sets with $s=r$ and $|\nu|=2r$ for fine enough even tori.
   They have positive $\nu_r$ mass. This entire stratum has
   $\mathcal R_m=0$ and no index-preserving small link change
   can supply a nonzero $c_h$. Its actual contribution is the
   zero-mass integrated insertion $\int\Phi J_r\,d\mu_B$.
   To bound it in isolation requires
   $B_r\int\Phi J_r\,d\mu_B\le C z_h$. On the minimal-index
   stratum the locus $s>h$ has Haar measure zero in every connected
   positive component containing a point with $c_h>0$. Indeed
   the Wilson projection and the Pfaffian coefficient are
   real analytic there by the gap. An identically zero component
   would have to be counted separately. No connectedness of this
   support is used.

2. Even at **minimal** index there is an actual open-set loss
   of the one-link coverage condition. Use F/anchors §1 wraps
   $(I,I,J,J)$, with the cross signs corrected by $B$.
   Color 3 has trivial combined character on every cycle. Only
   its zero momentum gives a kernel. On that constant block $H_W=-\Gamma$,
   $\nu=0$ and $s=r=2$ with $H_2>0$. The two lines $S,T$ of
   (L1) are the two constant color-3 chiral doublets. Therefore
   $a_e,b_e\le C V^{-1/2}$ uniformly since the squared weights
   sum to a constant per mark. In fact $Y_1=0$ since the derivative
   of the represented rotation sends color 3 into its orthogonal
   plane, and the unperturbed projection resolvents preserve color.
   For **every** fixed finite derivative menu, (A2)–(A3) give
   $q_e\le C_p a_e b_e/R\le C_p/(V\sqrt\beta)$, hence
   $A_*\le C_p/(V^2\beta u^2)=o(1)$, although this field has
   exactly one zero quartet and the next gap is of order $1/N$.
   That gap follows from the flat symbol in F/anchors, using
   $b\ge0$ or the smallest nonzero momentum component for $b<0$.
   Color 3 has a witness $p=(2\pi/N,0,0,0)$ with height $\sin(\pi/N)$.
   For every fixed $\eta>0$ and sufficiently fine $N$ there
   is an open neighborhood of positive $\nu_r$ mass with
   $\sigma<u\sqrt{\eta}/2$ and all $q_e/u$ arbitrarily small
   in terms of $\eta$. Use the continuous isolated soft projections,
   the same bound $q_e\le C_p a_e b_e/\sqrt\beta$ and positivity
   of $g_B H_r$. Thus $\mathcal R_m<\eta$ there for small
   $\eta$, simultaneously for all $m$. The example rules out
   pointwise or almost-everywhere lower coverage by this local
   test. It gives no cutoff-independent lower rate for the mass
   of these neighborhoods. In fact this obstruction works in seven
   labels. Take $I$ wraps on any nonempty proper set of axes and
   $J$ wraps on the complement, modulo exchange. Exactly the cross
   periods are one. The two other colors have negative combined
   characters on the set and its complement respectively. All
   seven forms have $h=0$ and the same color-3 calculation.

Consequently (C2) remains open. In particular the obstructions
do not refute the requested average. [signed](signed.md) and
[twist](twist.md) give a separate necessary and sufficient physical
test at this degree. Its upper bound also remains open.

## A bound by an observable of the original minimal law alone

The rank cost can be put entirely on the original normalized
coefficient law $d\nu_h=c_h\,d\mu_B/z_h$. In fact
$$
 \boxed{\quad
 D_r\,\mathbb E_{\nu_r}A_*
 \le C_A\left(1+\mathbb E_{\nu_h}[n(Lu)-h]\right)
 \le C'_A(1+V\beta^{-4-1/100000}).
 \quad}                                                            \tag{C6}
$$
The first inequality is independent of the pressure supplier.
Use (A4)–(A5) with $u_e=\min(u,q_e)$, including the annulus
$[u_e/L,Lu_e]$ in the single **endpoint** projection onto all
right lines of $F$ below or at $Lu$. Use zero outside minimal
index and put $b'_e=\|K_e\Pi_{\le Lu}\|_{\rm HS}^2$, with no
rank divisor. The proof of (A1) before the last endpoint bound
gives $8\int\sum_e b'_e\,d\nu_h$ in $z_h$ units. The sum is
at most $C(n(Lu)-h)$ by the double slots in (L1), since $Lu<1$.
For $\sigma>u_e$ pay by $c_h$ as in (A6). This proves the first
bound without a dyadic loss. To get the last bound, use R (R1)
at rank $h$ and $w'=\sqrt a>Lu$. Jensen yields
$\mathbb E_{\nu_h}[n(Lu)-h]\le M/\log(b/\sqrt a)$ with
$M=V\beta^{-3-1/100000}$ and $b$ of R (P2). Here
$\log(b/\sqrt a)\asymp\log N\asymp\beta$.
This use of the already supplied pressure requires its stated
analytic inputs. It replaces an exponential loss by a polynomial
one **only for the weighted integral**.

For the stronger threshold $A_u=\sum_{q_e\ge u}a_e^2$,
keep instead the endpoint projection onto $[u/L,Lu]$.
Pay directly on $\sigma>u$. Then
$$
 D_r\,\mathbb E_{\nu_r}A_u
 \le C_A(1+\mathbb E_{\nu_h}\#\{i:\sigma_i\in[u/L,Lu]\}).          \tag{C7}
$$
One can even read this as an annular count comparison between
the *same coefficient law* at the start and endpoint, with the
start singular value restored as a weight. At minimal index and
$\sigma>0$, $d\nu_r=(z_h/Z_r)\sigma^{-2}d\nu_h$.
No division is made on $\sigma=0$, where the original left-hand
measure must be used. In particular a positive deleted fraction
with $A_u$ bounded below, together with a bounded ordinary annulus
mean, would suffice. The latter estimate does not follow from
the per-site version of R (R6).

## A geometric limit of one-link tests

There is a quantitative obstruction even when the opposite singular
subspace $T$ is free to concentrate. On $\mathcal D$ let
$P_S(x)=\operatorname{tr} S_{xx}$ for the right soft projection
in the physical site basis. Then
$$
 A_*\le C_p\left(\frac{\sum_x P_S(x)^2}{u\sqrt\beta}\right)^{2/3}.
                                                                    \tag{C8}
$$
Indeed $q_e\le C_p a_e b_e/\sqrt\beta$ by (A2)–(A3).
Use $\min(1,t^2)\le t^{2/3}$ and Hölder to bound $A_*$ by
$C_p (\sum_e a_e^4/(u\sqrt\beta))^{2/3}(\sum_e b_e^2)^{1/3}$.
The last sum is bounded. Each $a_e^2$ is the average of $P_S$
with the unnormalized kernel $K_e^2$ whose row and column sums
are uniformly bounded. Weighted Cauchy–Schwarz gives
$\sum_e a_e^4\le C\sum_x P_S(x)^2$.
Thus if this inverse participation ratio is $o(u\sqrt\beta)$,
all these local weights vanish. This threshold concerns only the
sufficient local criterion. The original scalar could still be
bounded through the value of $\sigma$ itself or by other means.
