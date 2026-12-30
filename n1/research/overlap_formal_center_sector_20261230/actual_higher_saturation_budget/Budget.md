# Removing hard modes from the next deletion

This note uses the definitions and pins in [README](README.md). The
source called F is [D11 sources](../../overlap_d11_nonexact_center_flux_20261226/sources.md).
M denotes the prior standalone input
`actual_weighted_contact_moments` at
`7ee01532cbae1dd07158ccf0e82a0d19b193ae15`.
Use M/Saturation (S5), writing $H_j=\prod_{i>j}\sigma_i$ for the
ordered complementary product as in [Opening](Opening.md). We use
$\mathcal V_t$ for the variation of the grouped $2t$-row ordinary
coefficient of F. In M/Saturation lines 90–95 the symbol $H_t^{\rm M}$
counts absolute atoms **before** grouping, so
$\mathcal V_t\le H_t^{\rm M}$. All budgets below are undivided.

## 1. Subtracting the hard contribution on the actual links

Put $G=D^\dagger D$, $A=I-G$, $q=\dim_{\mathbb C}\ker D/2$,
$c_j=[m^j]\operatorname{Pf}(CD_m)$ and $z_j=\int c_j\,d\mu_B$.
Keep the positive exponent and the orientation $\operatorname{Pf}C=1$.
For $h\in\{0,1\}$ set
$$
 R_L=c_{h+2}-c_h\sum_{k=1}^L\frac{\operatorname{Tr} A^k-2h}{4},
 \qquad J_L=\int R_L\,d\mu_B .                                      \tag{1}
$$
These are continuous at finite cutoff on the corrected closed support.
In particular $R_0=c_{h+2}$. The integral of the second term is a
**joint** integral. On $q=h$, each interior quartet has two skew pairs
of the same height $\sqrt{s_i}$ with $0<s_i<1$. The leading
coefficient is $\prod_i s_i$ and
$$
 R_L=c_h\sum_i (1-s_i)^{L+1}/s_i.
$$
At $q\ne h$, $c_h=0$ and $R_L=c_{h+2}$. In either case
$0\le R_{L+1}\le R_L$. These assertions hold **without** invoking
the topological parity theorem. See `Higher1655.residual_lead`
and `HigherLaw.lean`, both using namespace `Higher1655`. The first
coefficient and trace identities use the actual four-AP operator.
The integral uses the corrected supported Haar law. No inverses occur
in (1). At fixed cutoff dominated convergence gives
$$
 J_\infty=\int_{q=h+2}c_{h+2}\,d\mu_B
$$
because $c_{h+2}$ vanishes off $q=h,h+2$ by parity of the polynomial.
Thus $J_L-J_\infty$ is the contribution supported at $q=h$.
There is no assertion of a uniform rate for this limit.

For the following **ordered deletion** statements assume the support
parity $q\equiv h\bmod 2$ of [D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md).
Equivalently restrict both sides to these strata. Set $r=h+2$,
$x=\sigma_{h+1}=\sigma_r$. Then $c_h=x^2H_r$ and
$H_{h+1}=x H_r$ including at $x=0$. Append the excess zero
quartets to the list $s_i$ and ignore unit factors. With this convention
$$
 R_L=\sum_i(1-s_i)^{L+1}\prod_{j\ne i}s_j .                          \tag{2}
$$
For $0<w\le a$, $a\le1/2$, put $L+1=\lfloor1/(2w^2)\rfloor$.
On $x\le w$ the term deleting the smallest quartet is at least
$H_r/2$ by Bernoulli. The Lean theorem `low_pair` gives the equivalent
$ c_h\le 2s_i R_L$ on the leading stratum for **any** selected
interior quartet at $s_i\le w^2$. At $q=r$ equation (2)
keeps $H_r$ exactly. At $q>r$ both are zero.
Writing $B_j(w)=a^j\int_{\sigma_j\le w}H_j\,d\mu_B$ gives
$$
 \begin{aligned}
 B_r(w)&\le2a^rJ_L,\\
 B_{h+1}(w)&\le a^{h+1}
 \sqrt{2\left(\int_{x\le w}c_h\,d\mu_B\right)(J_L-J_\infty)} .
 \end{aligned}                                                       \tag{3}
$$
Use $H_{h+1}^2=c_h H_r$ and Cauchy–Schwarz on $q=h$.
In particular $B_j(a)=B_j$ of M. Dropping the low event in the first
integral and using $J_L$ in place of the difference gives the finite
`filtered_bound` application with $f=g_B\mathbf1_{x\le w}H_{h+1}/\sqrt2$
and $g_B=d\mu_B/dU$. Measurability follows by ordering singular values
of a continuous matrix. Boundedness at each cutoff follows from
$0\le H_j\le1$ and compact support. The application identifying these
ordered lists with the pointwise hypothesis is a paper step.

A choice **smaller** than $a$ can suffice. Since
$a^j H_j\le c_h$ above $w_{h+1}=a^{h+1}$ or $w_r=a^{r/2}$
respectively, $0\le B_j-B_j(w_j)\le z_h$. At $h=1$ these two new
thresholds are different. For either $w$ the summands with
$\sqrt{s_i}\ge y>0$ in (2) cost at most
$$
 3V e^{-(L+1)y^2} c_h/y^2 .
$$
At $y=w\sqrt{16\log V}$ this is at most $3V^{-3}c_h/y^2$
because $L+1\ge1/(4w^2)$. In particular the hard interval in [UV](UV.md)
costs at most $192V\exp[-1/(256w^2)]c_h$ in (1), whereas the same
interval costs at least $V c_h/16$ at $L=0$. This eliminates a proven
divergence in the unfiltered **method**. It supplies no upper bound for
the true low integral by itself. In particular low multiplicities still
cost in (2).

## 2. A trace test using only the leading law

For the first additional pair one can eliminate the multiplicity loss
and even the next coefficient. Set $w=a^{h+1}$, $m_*=\lceil\log(12V)\rceil$,
$T_i=4^i/w^2$ (integers for the fitted spacing). Use the following
finite nonnegative integral, for any integer $K\ge0$,
$$
 F_i=\left(\frac{(\operatorname{Tr} A^{m_* T_i}-2h)_+}{4}
        \right)^{1/m_*},\qquad
 P_K=\int c_h\sum_{i=0}^K2^i F_i\,d\mu_B .
$$
The positive part is redundant with support parity. Matrix powers,
a scalar root and addition suffice. In particular no singular vectors,
division by a vacuum, or choice of a kernel frame is needed. The root
is taken before integration. The following comparison has universal
constants, with $w\le1/2$:
$$
 \boxed{\begin{aligned}
 P_K&\le C\,(z_h+B_{h+1}),\\
 B_{h+1}&\le z_h+2e^2 P_K+2^{-K} w^2\int H_r\,d\mu_B .
 \end{aligned}}                                                     \tag{4}
$$
This differs from the fieldwise mass-polynomial transform in
`low_list/coefficients.md` (13)–(14). It needs only $c_h\,d\mu_B$
and positive powers of the massless heat matrix. The necessary price
is the tail in (4). The maximum matrix exponent can be very large.
The comparison is a finite criterion, with no efficiency claim.

To prove it work on $q=h$ since $H_{h+1}$ and $c_h$ vanish elsewhere.
The spectral formula gives
$$
 (1-x^2)^{T_i}\le F_i\le e(1-x^2)^{T_i}.
$$
At $x=1$ both sides vanish. Each nonzero interior height occurs at
least four times in the trace, and there are at most $3V$ quartets.
For $u=x/w>0$, $\sum_i2^i e^{-4^iu^2}\le C/u$ by summing $2^i u$
up to one and then bounding $v e^{-v^2}\le1/v$ above one. Thus
$c_h\sum_i2^iF_i\le C w x H_r$. Use this on $x\le w$, and the bound
$C c_h$ above $w$. Conversely for $2^{-K}w\le x\le w$ take
$i=\lfloor\log_2(w/x)\rfloor$. Then $2^i\ge w/(2x)$,
$T_i x^2\le1$ and $F_i\ge e^{-2}$ by $\log(1-t)\ge-2t$ for
$0\le t\le1/4$. Below this interval use $wx\le2^{-K}w^2$.
The part $w<x\le a$ costs at most $z_h$. This proves (4).
In fact the last integral in (4) can be restricted to
$0<x<2^{-K}w$. Applying §1 at $w$ bounds the whole tail by
$2^{1-K}w^2(J_L-J_\infty)$. At fixed cutoff $H_r\le1$ and Haar
mass with the smooth weights is finite. Monotone convergence therefore
gives (4) with $P_\infty$ and zero tail, without any pressure assumption.

There are two explicit choices which remove this tail in **untwisted**
vacuum units $Z=Z_{0,0}$ at the common coupling.

* With $\beta\asymp\log N$, take $K=\lceil V\beta^2\rceil$.
  Directly $\int H_r\,d\mu_B\le e^{C(1+\beta)V}$ for the original
  collar. For the lower bound on $Z$ take all untwisted links within
  $c/N$ of identity in operator norm. Their product Haar volume is
  at least $(c'/N)^{12V}$ by the smooth three-dimensional chart at
  identity. Each face weight is bounded below by a fixed positive
  constant at sufficiently large $N$ by collar positivity and $\beta>0$.
  At the free AP field the singular values of the half overlap have
  squares $(1+b/E)/2$ where
  $b=\sum_\mu(1-\cos p_\mu)-1$ and
  $E^2=b^2+\sum_\mu\sin^2p_\mu$. For $b<0$ these squares are at least
  $\sum_\mu\sin^2p_\mu/(4E^2)\ge c_1/N^2$ by even side and all AP
  momenta. For $b\ge0$ use $1/2$. The Wilson stencil changes in
  operator norm by $O(c/N)$ and the uniform gap implies the same
  for the sign and $D$ by the sign resolvent. Choose $c$ small.
  Thus $c_0\ge(c''/N)^{6V}$ throughout this patch and
  $Z\ge e^{-CV\log N}$. The tail is $\le e^{-c_2V\beta^2} Z$.
* Using only the untwisted clip upper and sheet comparison in
  [pressure §1 and (5)](../../overlap_d11_nonexact_center_flux_20261226/pressure.md),
  one may take $K=\lceil V\beta^{-1/15}\rceil$.
  Indeed $H_r\le\beta^r C_0(1/\beta)$ where this capital $C_0$ is
  the clipped product per skew pair. M/Saturation (S2)'s first
  input $\int C_0^2\,d\mu_B\le e^{CVs}Z^2/G_0$ and
  $G_B\le e^{CVs}G_0$ give $\int H_r\,d\mu_B\le\beta^r e^{CVs} Z$,
  where $s=(1+\log\beta)^{33}\beta^{-3/2}$. Hence the tail is
  $\le e^{-c_3 K} Z$. No twisted lower estimate is used for this.

Consequently in the untwisted law $P_K=O(z_0)$ is equivalent to
$B_1=O(z_0)$. In any label with $z_h>0$ the same equivalence in
$z_h$ units holds under $\log_+(Z/z_h)=o(K)$, in particular under
M's (S12) with either choice. This is a reduction to correlations
of positive finite traces under the leading law. No such uniform
correlation bound is assumed or proved. It is crucial here that
$H_{h+1}=0$ on $q=h+2$. An analogous $c_h$-only density cannot
pointwise dominate $H_r>0$ there. The protected term in (1) survives
even as $L\to\infty$.

## 3. A localized physical bound for the same deletion

Use F (14),(16),(21) and M/Saturation (S1)–(S4),(S8),(S11)
on the fitted geometry specified in [README](README.md).
Let $t=h+1$, and let $R$ be a fixed product of absolute mixed minors
or errors of mixed minors, as in M, with total error power $b$.
Set $\delta=\beta^{-1/60}$, $\varepsilon=\exp(-c n^4\delta^4)$ and
take $K'$ to be a fixed enlargement of the profile support with a
positive margin, as in (S11). Here $K'$ is a region, unrelated to
the integer in §2. Let $\alpha=|K'_a|/V\le C_K d^{-4}$.
The estimates below require support parity for the full coefficient.
Equivalently one may retain just the minimal stratum $q=h$. At $q>h$
with parity there are too many zero pairs to contribute.

### 3.1. No inverse cost for an even number of rows of each chirality

Take rows of definite chirality with both counts even **among the
$2t$ ordinary rows left after the mixed contractions**. This includes
all rows of one chirality. Denote by $\mathcal V_t$ variation over
the lists in F (16), grouping equal heights before taking absolute
values. Then
$$
 \boxed{\int R\mathcal V_t\,d\mu_B
 \le C a^{h+1}\big(\delta^{b+2h} d^{-4h}z_h +\varepsilon Z\big).}    \tag{5}
$$
If the positive height is restricted to $(0,a]$, the power of
$\delta$ in the first term improves by two. Independently of the
tile and pressure inputs, for products of actual minors,
$$
 \int R\mathcal V_t\,d\mu_B
 \le C a^{h+1}\beta^{\nu_Y/2}d^{-4h} z_h                           \tag{6}
$$
where $\nu_Y$ counts all $Y$ tags with multiplicity, including the
ordinary rows. In particular, after division where allowed, the
all-polar estimate costs $O(a^{h+1}d^{-4h})$ with no lower rate on
$z_h$. This conclusion is specific to the indicated rows.

Here is the argument. In the notation of
`low_list/words.md` §1 and the
[occupied word decomposition](../../overlap_adjoint_20261205/overlap_occupied_words_dec24.md)
lines 92–148, the $h=1$ kernel pair has one chirality. Both slots
must be used. After expanding the compulsory kernel pair, or directly
when $h=0$, only one positive pair remains and it has the same
chirality on both legs. For each height $\sigma>0$ its source-order
matrix, without the factor $a$, is
$$
 P_\sigma D^+C^{-1}\quad\text{on the positive subspace},\qquad
 (P_\sigma D^+C^{-1})_{\rm same}=(P_\sigma C^{-1})_{\rm same}.
$$
Here $D^+$ in this argument uses only inverses on positive heights,
extended by zero on the kernel. Indeed $D^{-1}+(D^{-1})^\dagger=2I$
on the positive space, and conjugation by $\Gamma$ sends $D^{-1}$
to its adjoint. $P_\sigma$ commutes with chirality and $C^{-1}$
preserves its two blocks in the pinned basis. Alternatively obtain
the identity by taking the constant term of the **undivided**
massive polynomial, keeping each height marked. The kernel contributes
the compulsory exterior pair with matrix $P_0 C^{-1}$ and the empty
positive product is exactly $c_h$. The contact here is the ordinary
same-chirality part. F's prescribed **equation-equation** correction
is unchanged.

Summing $|v_i^T P_\sigma C^{-1}v_j|$ over positive heights costs at
most $\|v_i\|\|v_j\|$ by orthogonality and Cauchy–Schwarz.
For the low restriction project both rows first, gaining $\delta^2$
on the good event from (S1) and the charge antiunitary. For $h=1$
the remaining kernel contraction is bounded as in (S11) by
$C\delta^2\operatorname{Tr}(\Pi_{K'}P_0)+C e^{-c/a}$ on that event.
Translate this trace under $c_h\,d\mu_B$ after applying the uniform
bounds to the other factors. (S3) absorbs the exceptional cost.
This proves (5). For (6) use the deterministic row powers,
$\|v\|\le C$ for polar and $C\sqrt\beta$ for $Y$, and use the
same translation on the crude kernel trace restricted to the support.
A nonzero mixed contraction also consumes two slots of the same
chirality. Therefore an entire F coefficient with even total
counts of each chirality, including equations, satisfies these
bounds termwise at the given surplus.

The grouping in (5)–(6) is essential. In the mixed four-slot
block of the occupied word decomposition let $c\in(0,1)$ be its
height and $s=\sqrt{1-c^2}$. For the two plus rows, the ordinary
source-order pair uses
$$
 c^2D^{-1}C^{-1}
 =c\begin{pmatrix}c&s\\s&-c\end{pmatrix}\otimes J .
$$
The real symmetric two-by-two factor has eigenvalues $\pm1$ and
the plus coordinate has projected squared lengths $(1\pm c)/2$.
The two skew-pair atoms are $ac(1+c)/2$ and $-ac(1-c)/2$.
The grouped absolute value is $ac^2$ while the ungrouped value is
$ac$. This algebraic block demonstrates the loss at small $c$.
It does not assert a particular physical tag realizes these two
basis vectors or a law gives a positive density at the endpoint.

### 3.2. General spin and translated concentration

For this part replace the sharp cutoff of $K'$ by
$W(x)=\exp(-\gamma\operatorname{dist}_{\rm lat}(x,K'_a))$,
a site multiplier with small fixed $\gamma>0$. Write $W_y$ for
its translate and from now on set $\alpha=\sum_x W(x)/V$.
This still satisfies $\alpha\le C_K d^{-4}$ by shell summation.
On $q=h$ define $T_0(y)=\operatorname{Tr}(W_y P_0)/2$
for lattice translates $y$ and use $T_0^0=1$. For a level $u\ge0$,
let $P(u)$ project onto heights $0<\sigma\le a$ with $a/\sigma>u$.
Write $T(u,y)=\operatorname{Tr}(W_y P(u))/2$ and
$k(u)=\operatorname{Tr}P(u)/2$ (skew-pair count). Define
$$
 \begin{aligned}
 D_h(u)&=\frac1V\sum_y T_0(y)^h\min(1,T(u,y)),\\
 \mathcal L_h&=\int_{q=h}c_h\int_0^\infty D_h(u)\,du\,d\mu_B .
 \end{aligned}
$$
For arbitrary spin profiles the full variation satisfies
$$
 \boxed{\int R\mathcal V_{h+1}\,d\mu_B
 \le C\delta^{b+2h+2}a^h
       \left(\alpha^h z_h+\mathcal L_h\right)+\varepsilon Z.}       \tag{7}
$$
The product of the two traces is retained for $h=1$.
It measures the local mass of the positive band where the kernel has
mass. In particular $\mathcal L_1$ can be much smaller than the
worst-case estimate $\alpha B_2/a$ if their concentrations separate.
No such separation is assumed or established for the actual law.

To verify (7) use the skew splitting and weights $x_j$ of M (S6)–(S8).
The weights are half the squared column norms of the selected row
stack on skew pair $j$. On the good event all low $x_j$ together cost
$C\delta^2$. For a complete low band of positive heights one also has
$$
 \sum_{j\ {\rm in\ band}}x_j
 \le C\delta^2\operatorname{Tr}(W P_{\rm band}).
                                                                    \tag{8}
$$
Indeed sum the projected row masses in an orthonormal **eigenbasis
of $D$** on this band. The cutoff $\chi$ in M (S11) has
$\|D\chi z\|\le C a\|W^{1/2} z\|$ for each such eigenvector $z$,
including kernel vectors. Indeed $\|\chi Dz\|\le a\|W^{1/2}z\|$
and $\|[D,\chi]W^{-1/2}\|\le Ca$. To see the latter bound, a nonzero
commutator entry at sites $v,w$ needs one site in $K'_a$, hence
$W(w)^{-1/2}\le e^{\gamma\operatorname{dist}_{\rm lat}(v,w)/2}$.
The kernel bound in M (S11) and the physical Lipschitz bound on
$\chi$ give row and column sums at most
$Ca\sum_{j\ge0}(1+j)^4e^{-(c-\gamma/2)j}$ for $\gamma<2c$.
The same proof as (S11), with $\|\chi z\|\le\|W^{1/2}z\|$, splitting at
$\beta^{-1/10}$, now applies to each vector. The sum of squares does
not depend on the chosen basis. We use complete bands including all
ties. A bound on $\|\chi Dz\|$ localized in this manner for an
arbitrary superposition was unnecessary.

At $q=h$ all nonzero terms select the compulsory kernel slots and one
positive slot. For the latter the remaining product is $c_h/\sigma_j$,
an equality only at $\sigma_j>0$. The high slots $\sigma_j>a$ cost
$C\delta^2$ in $\sum(a/\sigma_j)x_j$ by (S8). The low slots cost
$\int_0^\infty\sum_{j\in P(u)}x_j\,du$. Use the minimum of (8) and
the total $C\delta^2$ at each level. Multiply by the kernel estimate
from (8) at zero for $h=1$, then by $R\le C\delta^b$ and $a^h c_h$.
Now remove the good-event restriction on these positive majorants.
Signed translation with the center compensation preserves the operator
up to unitary equivalence and preserves $c_h\,d\mu_B$. The kernel
and positive spectral projections are transported by the **same**
slot map. Average over all translations, obtaining $\alpha^h$ for
the high contribution and $D_h$ for the low one. The bad-event
integral uses M (S2) with at most polynomial factors in $\beta,V$,
since each original complementary product is bounded by
$\beta^{h+1} C_0(1/\beta)$ before division. This proves (7).
The weighted commutator in (8) is important here. A small additive
kernel error times an uncontrolled low budget cannot be dropped.

The gain over the scalar budget can be quantified. At a field on
$q=h$ list $v_j=(a/\sigma_j)\mathbf1_{\sigma_j\le a}$ over the
positive skew pairs in decreasing order, padding by zeros, and set
$\theta_j=\min(1,j\alpha)-\min(1,(j-1)\alpha)$.
Then
$$
 \begin{aligned}
 \int D_0(u)\,du&\le\sum_{j\ge1}\theta_j v_j
          \le\min(v_1,\sqrt{\alpha\sum_j v_j^2}),\\
 \int D_1(u)\,du&\le\alpha v_1 .
 \end{aligned}                                                       \tag{9}
$$
Indeed the mean of $T(u,y)$ is $\alpha k(u)$, and the mean of
$T_0(y)$ for $h=1$ is $\alpha$. Integrate
$D_0(u)\le\min(1,\alpha k(u))$ by levels and use
$\sum\theta_j=1$, $0\le\theta_j\le\alpha$.
Thus for $h=0$ only the first $\lceil1/\alpha\rceil$ low slots
enter this estimate. A whole group of multiplicity $k$
receives at most weight $\min(1,k\alpha)$. The actual kernel-band
overlap in (7) can be used directly for $h=1$, without replacing it
by the upper bound in (9).

With $w=a$ and $L$ as in §1, the two skew pairs in each quartet and
Bernoulli give $c_h\sum_j v_j^2\le4a^2 R_L$ on $q=h$. Consequently
$$
 \mathcal L_0\le\min\left(B_1,\quad
         2a\sqrt{\alpha z_0(J_L-J_\infty)}\right),\qquad
 \mathcal L_1\le\alpha B_2/a\le\alpha a\sqrt{2z_1(J_L-J_\infty)} .                                      \tag{10}
$$
These are bounds in the corresponding law separately.
For example along an expanding all-onset trajectory the even
$2$-ordinary surplus would be controlled in vacuum units under (S12)
and $a^2(J_L-J_\infty)=O(d^4\delta^{-4}z_0)$.
The latter hypothesis is **open**. Localization alone does not pay
for arbitrarily many near-zero modes or their approach to zero.
There is no independence assumption on eigenvector intensities at
different sites, no independent gauge law and no equality among
inequivalent fluxes.
