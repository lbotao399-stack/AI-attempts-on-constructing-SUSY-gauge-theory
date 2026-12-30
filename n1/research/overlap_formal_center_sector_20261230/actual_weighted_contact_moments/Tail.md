# Weighted contact minors from tile energy and auxiliary mass

OpenAI Codex, independent calculation for Renko6626, [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655).
This is an analytic argument for the original adjoint overlap route. It uses the
results and hypotheses cited below, including their analytic inputs. It has no
status as a Lean proof or a separate milestone review.

All line numbers refer to main `2132234d97c878a75827fbc268fe8642d228f42d`.
Paths in **D** are relative to
[the external D11 packet](../../overlap_d11_nonexact_center_flux_20261226/README.md)
of [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907).
Paths in **A** are relative to
[`overlap_adjoint_20261205`](../../overlap_adjoint_20261205/).
We address the cost of exceptional fields when a balanced response contains
several unbounded clovers. Sections 1–2 give estimates relative to the
sector's own integrated coefficient. Section 3 gives a two-term undivided
bound at every fixed order, including on the faster cubes. Section 4 removes
the second term for the 23 labels with an unused coordinate.

**Status of the inputs.** The statements below are conditional deductions
from the cited source estimates on their stated domains. In particular
the A09 flux-index parity with its four-AP transfer, the D pressure
lower bound and second moment, the pure tile estimates and (C1) are
imported analytic inputs. This packet does not verify those inputs.
Section 2 uses the full sector pressure at the first allowed power.
Section 3 only needs the untwisted pressure comparison on a doubled
tile and the untwisted (C1), besides the pure tile and local matrix
inputs. The extra relative conclusion in §4 uses the indicated lower
comparison for spatial periods. All fitted-sequence identifications
retain the source hypotheses of the fit.

## 1. Measure, rows and pointwise estimates

Use [D anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
lines 3–52 and [D sources](../../overlap_d11_nonexact_center_flux_20261226/sources.md)
lines 3–42, 91–154 and 176–248. Work at zero angle, on equal even sides
$N=32\cdot3^i$, $V=N^4$, with four AP spin seams and periodic fundamental
$SU(2)$ links. Use
$$
 d\mu_B=\prod_f W_\beta((-1)^{B_f}U_f)\,dH,\qquad
 p_m=\operatorname{Pf}(CD_m),\qquad D_m=m+(1-m)D,\qquad
 D=(1+\Gamma\operatorname{sign}H_W)/2
$$
with the original smooth convolution collar, product probability Haar,
$C=\mathrm{spinJ}^{-1}\Gamma$, positive Berezin exponent and
$\operatorname{Pf}(C)=1$. For a closed binary background with periods $b$ let
$$
 h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2,\quad
 c_h=[m^h]p_m,\qquad A_B=\int c_h\,d\mu_B,\qquad Z=Z_{0,0}.
$$
Here $Z$ denotes the massless **untwisted** vacuum. On support the A09
index and quaternionic multiplicities give $\dim\ker D/2=h+2j'$.
The spectral mass factors give nonnegative coefficients and $p_1=1$,
so $0\le c_h\le1$ and $v^h c_h\le p_v$ for $0<v\le1$.
For $h=1$ the actual zero-mass vacuum vanishes. The coefficient $A_B$
then belongs to the first power of mass. If $A_B=0$ all integrals below
with weight $c_h$ vanish. No step divides by a fieldwise Pfaffian.

Take $a^{-1}=32\cdot3^j$, $d=aN$, $n=16\cdot3^{j+c_0}$ with fixed $c_0$
large enough for the compact support to have a positive physical margin
inside an open tile, $i\ge j+c_0$. Write $M_T=(N/n)^4\asymp d^4$ for the
number of tiles. Each direction has an even number. Throughout,
$a\to0$ with both $\beta/\log N$ and $\beta/\log n$ in fixed compact
subintervals of $(0,\infty)$. These hold on the families considered below.
Use the outgoing double-wrap sheets on tile walls, transporting all
observations by pullback if the representative changes. The tiles use
ordinary internal faces. Interior observations in other charts use the
corrected plaquettes, including in their leaves.

For $k$ equation and $k$ ordinary labels take D sources (14) and (16).
Each underlying column is $v_i(x)=a^2 h_{I_i,p_i}(x)\otimes f_i(ax)$
in the prescribed component order, with compactly supported unit $C^1$
profiles and an increasing plane. The color column is either a column of
$Y=F/g$, $g=2/\sqrt\beta$, or of
$P=(YY^T)^{-1/2}Y$ at full row rank and zero otherwise.
Use the mixed block $M_{ij}=v_i^T C^{-1}v_j$ between the two lists and
the deterministic block
$$
 M^*_{ij}=G_{I_i I_j}\mathbf1_{p_i=p_j}
              \int f_i^T C_{\rm spin}^{-1} f_j\,d^4x
$$
with the exact Gaussian $G$ in D sources lines 105–120. Put
$\Delta=\det M-\det M^*$, and let $\nu$ count the raw $Y$ labels in
**both** lists combined. The equation-first balanced left-source
coefficient at $[m^h]$ is $(-1)^{k(k-1)/2}c_h\det M$.
In field order replace $M$ by $-M$. The equation and ordinary powers
of $a$ cancel. These formulas take the prescribed contact correction and
the moving equations inside mass extraction, including at odd parity.
Bounds on $\int c_h|\Delta|\,d\mu_B$ allow any measurable spectator of
modulus at most one inside the same integral.

Let $E_T$ be the sum of internal deficits $1-\operatorname{Tr}U_f/2$,
$X=\beta E_T/n^4$. For a corrected oriented leaf write
$U=q_0+2\sum q_a T_a$, $T_a=-i\sigma_a/2$. By
[A current](../../overlap_adjoint_20261205/ward20_current_and_defect.md)
lines 34–44 and 62–74, $F=\sum_{\rm leaves}(U-U^{-1})/8$.
Consequently
$$
 |Y_p|^2=\frac{\beta}{16}\left|\sum_{\rm leaves}q\right|^2
 \le\frac\beta4\sum_{\rm leaves}|q|^2
 \le\frac\beta2\sum_{\rm leaves}(1-q_0).
$$
Conjugating or reversing a face preserves the deficit. Every internal
face occurs at most four times in the sum over interior centers and
planes. Since $an$ is fixed and $PP^T\le I$, the row norms are bounded
by $C\sqrt{1+X}$ for $Y$ and $C$ for $P$. The exterior-power pairing
of the two lists bounds $|\det M|$ by the product of the row norms
($C^{-1}$ is unitary, conjugate the left columns for the Hermitian
pairing). In particular for fixed $r\ge1$, $q=r\nu/2$,
$$
 |\Delta|^r\le C_{k,r}(1+X)^q,\qquad 0\le X\le12\beta .             \tag{T1}
$$
Repeated rows and zero columns require no inverse.

Use $\delta=\beta^{-1/60}$ and $s=(1+\log\beta)^{33}\beta^{-3/2}$.
By D sources lines 135–154 there is a common internal event $F_T$ with
pure open probability $P_{\rm op}(F_T)\le e^{-cn^4\delta^4}$. Off
$F_T$, $X\le C$ and all entry errors are $O(\delta)$, uniformly over the
profiles. This uses the pure open results in
[six planes](../../november_majorana_transfer_20261201/wilson_clover_planes_dec23.md)
lines 63–134 and §§2–3 with this collar, and no fermionic change of
regulator. Multilinearity gives $|\Delta|\le C_k\delta$ there.

## 2. Truncating the entropy estimate

Write $P_B=c_h\mu_B/A_B$ when $A_B>0$. For the uniform asymptotic
comparison here use [D pressure](../../overlap_d11_nonexact_center_flux_20261226/pressure.md)
lines 5–27 and 305–333, including the lower estimate proved there.
Let $Q$ be the product of pure open tiles and independent Haar joining
links. By D sources lines 44–89,
$$
 \operatorname{Ent}((P_B)_T\mid P_{\rm op})\le Cn^4s,\qquad
 P_B(E)\le e^{CVs}Q(E)^{1/2}.                                      \tag{T2}
$$
Indeed the pure full density relative to $Q$ is bounded by $e^{CVs}$.
Cauchy–Schwarz uses the second moment in D pressure (3).
For entropy add the log density upper bound to (12), then use the chain
rule relative to the product to bound the sum over internal marginals.
All marginals agree by translation through whole tiles. Moving an axis
cut changes it by the coboundary of a strip. For a two-cut sheet
perform these moves successively, with compensating bond signs on the
other cut, always a joining wall. The AP seam moves by site signs of
determinant one and $c_h$ is unchanged. This uses neither independence
of physical tiles nor equality between inequivalent periods.

Binary entropy yields $P_B(F_T)\le C(s+n^{-4})\delta^{-4}$. The pure
energy tilt
$\log\mathbb E_{\rm op}e^{n^4 X/2}\le C n^4$
is [A slice Gaussian](../../overlap_adjoint_20261205/overlap_slice_gaussian_dec23.md)
lines 88–104. For sufficiently large fixed $y_0\ge1$ this gives
$P_{\rm op}(X>y)\le e^{-n^4y/4}$ for $y\ge y_0$. Moreover
$$
 \mathbb E_{P_B}[X\mathbf1_{X>y_0}]\le C(s+n^{-4}).                 \tag{T3}
$$
Apply the entropy inequality $\int f\,dP\le\operatorname{Ent}(P\mid Q)
+\log\int e^f dQ$ on one tile with $f=n^4X\mathbf1_{X>y_0}/8$.
The integral of $e^f$ is at most $1+e^{-3n^4y_0/8+Cn^4}\le2$.
This avoids a logarithmic loss at the first moment.

By (T2), $P_B(X>y)\le\exp(CVs-cn^4 y)$ for $y\ge y_0$. Choose
$H=C_1(1+M_Ts)$ large enough that the right side is at most
$e^{-c'n^4 y}$ above $H$. Put
$L=1+\min(\beta,M_Ts)$. Up to $\min(12\beta,H)$ the part above $y_0$
costs at most $C_q L^{(q-1)_+}(s+n^{-4})$ by (T3). Above $H$ the
exponential tail contributes $O_q(e^{-c''n^4})$ by tail integration.
On $F_T$ below $y_0$ use its binary entropy bound. Together with (T1),
$$
 \boxed{\int c_h |\Delta|^r\,d\mu_B
 \le C_{k,r} A_B\big[\delta^r+
     (s+n^{-4})(\delta^{-4}+L^{(q-1)_+})\big].}                    \tag{T4}
$$
Constants may depend on the support, fixed geometry bounds and the
stated orders. In particular the faster cubes permit $r\nu<5$ for
convergence, with $O(\delta)$ at $r=1$, $\nu\le4$, regardless of the
number of additional fixed polar labels. At $r\nu=5$ the unrestricted
upper bound contains a nondecaying logarithmic power. This is a
limitation of the estimate. For $q>1$ and $d=O(\beta^\alpha)$,
$\alpha<3q/[8(q-1)]$ suffices for convergence. All fixed orders
converge for $d\le\beta^{3/8+o(1)}$. When $M_T s=o(\delta^4)$, (T2)
itself gives $P_B(F_T)\le e^{-c'n^4\delta^4}$ and (T1) gives the full
$O(\delta^r)A_B$ bound for every fixed order. This includes
$d=o(\beta^{43/120}(1+\log\beta)^{-33/4})$.

### Which fitted sequence has the required delay?

Use the original four-sign common fit
[A common](../../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md)
lines 49–78, with its stated hypotheses. Write $J$ for **depth** to
distinguish it from the fine side $N$. The geometric data and actual
$\beta=\beta_J-2\kappa_{\rm collar}$ use
[A trajectory](../../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md)
lines 17–31, 117–145 and 318–334. Thus $a^{-1}=n_0 L_0^J$ with $L_0$
the fixed power of three there, $y=x+J\ell_0\asymp\beta$ with
$\ell_0$ its fixed increment. The fit depends on both depth and period.
The external sectors use exactly these values without refitting.
For fixed sufficiently large $d$ first, see
[A periods](../../overlap_adjoint_20261205/overlap_joint_covariance_periods_dec27.md)
lines 52–80 and 276–307. The delay $d^3\le\beta$ holds eventually
at each fixed side.

For an expanding sequence distinguish the **specific all-onset D02.1
choice** of [A spin limits](../../overlap_adjoint_20261205/overlap_spin_limits_dec25.md)
lines 237–260 and 272–279. It requires the comparison onsets of
[A expanding](../../overlap_adjoint_20261205/overlap_mixed_expanding_dec25.md)
lines 15–35 and 122–123. Already
[A profiles](../../overlap_adjoint_20261205/overlap_division_profiles_dec24.md)
lines 17–36 impose
$e^{C_0(n_0d)^4}(1+d)^4(1+y)^{10}\le a^{-10^{-9}}$, hence
$d^4=O(\beta)$. More sharply, the explicit
$d^4 K'_t\le y^{1/1000}$ onset in A spin limits uses
$$
 t=\lfloor(\log_{L_0}\log y)/8\rfloor,\quad
 K'_t=\exp(C(1+x_t+w_0)V_t),\quad V_t=(n_0d)^4 L_0^{4t}.
$$
See [A Fourier](../../overlap_adjoint_20261205/overlap_division_fourier_dec25.md)
lines 17–45, [A retained](../../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
lines 179–195 and [A target](../../overlap_adjoint_20261205/overlap_division_target_dec24.md)
lines 74–99. Since $L_0^{4t}\asymp\sqrt{\log y}$ and
$x_t=x+t\ell_0\asymp\log\log y$, this implies
$d^4=O(\sqrt{\log\beta}/\log\log\beta)$. These are numerical conditions
on the selection. The older thermal spin measure is never used here.
Thus the specific four-AP all-onset selection satisfies $M_Ts=o(\delta^4)$
without a further change to its cutoffs.

The slope $\beta/\log N\to3/\pi^2$ alone does not imply a delay.
D sources lines 15–35 deliberately leave a general earlier diagonal
unclassified. Its faster family $i=2j$, $d=3^j$,
$\beta=3\log(1/a)/\pi^2$ has slope $3/(2\pi^2)$ and has no such
delay. The next argument includes this geometry.

## 3. Auxiliary mass and a two-term bound for every label

There is an alternative to using the full pressure loss $CVs$ in
(T2). The estimate here involves $Z$ as well as $A_B$. Define
$$
 t=(n\log n)^{1/3},\qquad v=e^{-t},\qquad T=t+\log N,\qquad
 \sigma=\frac{T^2}{n}+\frac1N+\frac{1+\log t}{t}+\frac tV .
$$
Then $\sigma\asymp n^{-1/3}(\log n)^{2/3}$, by the assumed logarithmic
ranges. In particular $\beta^b\sigma\to0$ for every fixed $b$.
The comparison mass $v$ is used only in positive upper estimates.
The physical coupling, cutoff and rows never move.

### The open tile determinant and the two comparisons

Divide every gauge weight by $e^\beta w(1)$, and denote full integrals
in these units by bars. There are $6V$ factors on the original cube.
Every shifted weight is at most one. For an internal tile configuration
reflect independently in its four link walls to form a $2n$ cube
with identity crossing links. Put the four AP seams on the outer
wraps. Let $D^T_v$ denote the principal compression to the tile of
the massive half-overlap on the reflected cube, and put
$$
 p_T=|\det D^T_v|^{1/2},\qquad
 J_j=\int p_T^j\prod_{f\text{ internal}}\bar W_\beta(U_f)\,dH_T,
 \qquad j=0,1,2.
$$
Here $j$ in $J_j$ indexes moments only, and $H_T$ is product Haar on internal
links. The open measure with density proportional to the $J_1$
integrand will be denoted $Q_{v,T}$. Its product over the tiles, with
independent Haar on joining links, is $Q_v$.

We give details for the bounded tile-count case as well as growing
counts. The ingredients are [D folds](../../overlap_d11_nonexact_center_flux_20261226/sheet/folds.md)
lines 18–53, [A regulator](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md)
lines 44–65 and D pressure lines 95–110, 124–150. For side
$S=N$ or $S=2n$ let $m_S=(S/n)^4$ and on the corresponding full
supported field write $p_{v,S}$ for its original vacuum. Put any
sheets on joins so the internal faces are unmodified. The following
uses only the block argument of (F2), without the small-tile hypothesis
used for the separate sheet construction (F1). We will show
$$
 \left|\log p_{v,S}-\sum_{T'}\log p_{T'}\right|
       \le C S^4 T^2/n.                                              \tag{T5}
$$
Indeed the reflected crossing faces are identity and the interiors
are reflected copies of admitted faces. All the Wilson operators
therefore have the uniform represented gap. Both the full matrix
and every compression have operator norm at most one and real part
at least $vI$, since $2D-1$ is unitary. All singular values are at
least $v$. Use the same polynomial approximation in each signed Wilson
operator, with range $O(T)$ and operator error $\le vN^{-6}$ from
A regulator. This also works for $S=2n\le N$. The perturbed singular
values are in $[v/2,2]$ for large $N$. The error in each summed
half log determinant is $O(S^4 N^{-6})$ by the singular-value norm
bound. Away from the tile walls by the polynomial range, the rows
of the two approximants agree by equality of signed paths, with zero
padding of the compressed blocks. Thus their difference has rank
$O(S^4 T/n)$. By min–max on the kernel of a rank-$R$ difference,
their counts above any singular threshold differ by at most $R$.
Integration against $ds/(2s)$ on $[v/2,2]$ gives (T5). Here the
positive-mass orientation gives $p_{v,S}=|\det D_{v,S}|^{1/2}$.
In particular the log comparison is never applied to $c_h$.

For the **untwisted** full moments
$I_{j,S}=\int p_{v,S}^j\,d\bar\mu_{0,S}$ one has
$$
 \left|\log I_{j,S}-m_S\log J_j\right|\le C S^4 T^2/n.              \tag{T6}
$$
The upper bound drops joining weights after (T5). For the lower
bound partition the internal tangential links of every boundary wall
into bins of small fixed chord diameter $\eta$ as in D pressure lines
137–147. There are at most $e^{Cn^3}$ joint bins per tile. Use one
heaviest bin under the $J_j$ law. Its unnormalized integral is at least
$e^{-Cn^3}J_j$. Reflect copies in alternate tiles along each axis,
possible also for two tiles per direction. Reflections preserve $p_T$:
on the doubled configuration a reflected direction acts by the site
reflection and spin change $\Gamma\gamma_\mu$, moving the AP cut back
by site signs. The Wilson Hermitian operator gains an overall minus
under this conjugation, as does $\Gamma$, so the sign product in $D$
is conjugated. The compression is carried to the reflected tile.
Gauge weights and product Haar are likewise preserved.

Independently constrain joining links to an $\eta$-ball about one.
Tangential links of adjacent tiles match to $\eta$ after reflection,
and a face crossing two walls uses only joining links. Hence every
crossing face is within $4\eta$ of identity and each shifted weight is
at least $e^{-C(1+\beta)}$ for small enough fixed $\eta$. This costs
$O((1+\beta)S^4/n)$ in negative log including the Haar balls and bins.
Apply (T5) in reverse. Since $1+\beta=O(T^2)$, this proves (T6).
Only untwisted tiles are glued in this lower bound.

On the $2n$ cube the untwisted D pressure (3) applies since
$2n=32\cdot3^{j+c_0}$ in the geometric notation and $\beta/\log(2n)$
is in the required range. It is uniform for $v\in[0,1]$. Hence
$$
 \log\mathbb E_{\rm op}
       \left(\frac{dQ_{v,T}}{dP_{\rm op}}\right)^2
   =\log\frac{J_2J_0}{J_1^2}
   \le \tfrac1{16}\log\frac{I_{2,2n} I_{0,2n}}{I_{1,2n}^2}
                + C n^3 T^2
   \le C n^4(s+T^2/n).
$$
By Cauchy–Schwarz, since $s+T^2/n=o(\delta^4)$,
$$
                       Q_{v,T}(F_T)\le e^{-c n^4\delta^4}.           \tag{T7}
$$

### From the product of tilted tiles to the actual coefficient

The other input is [D cuts](../../overlap_d11_nonexact_center_flux_20261226/sheet/cuts.md)
lines 5–25, 117–139, specifically the first inequality of (C1) only
for the **untwisted** vacuum. It gives
$\log(Z_{0,v}/Z)\le C[N^3+V(1+\log t)/t]$ since $t\ge1$, $\beta\le N$
eventually. For any nonnegative gauge test $f$, by coefficient
nonnegativity, (T5), dropping crossings, then (T6),
$$
 \begin{aligned}
 \int c_h f\,d\bar\mu_B
 &\le e^{ht+CVT^2/n} J_1^{M_T}\int f\,dQ_v\\
 &\le e^{ht+C'VT^2/n}\bar Z_{0,v}\int f\,dQ_v .
 \end{aligned}
$$
Undoing the common full-volume shift on both sides gives
$$
                  c_h\,d\mu_B\le e^{C_0 V\sigma} Z\,dQ_v .          \tag{T8}
$$
No ratio with the gauge measure in a distinct flux sector is used.
In particular the small mass in the upper comparison does not imply
that an odd massless vacuum is positive.

Translate $F_T$ to all tiles and set $R=M_T^{-1}\sum_{T'}\mathbf1_{F_{T'}}$.
Translation as in (T2) gives
$\int c_h\mathbf1_{F_T}d\mu_B=\int c_h R\,d\mu_B$.
For $0<b<1$ independence **under $Q_v$** and (T7) imply
$$
 Q_v(R>b)\le 2^{M_T}e^{-c n^4\delta^4 b M_T}.
$$
This union bound also works if $bM_T<1$. On $R\le b$ integrate the
deterministic bound $b$ directly with the physical coefficient. On
$R>b$ use (T8). Thus
$$
 \int c_h\mathbf1_{F_T}\,d\mu_B
 \le b A_B+
 Z\exp\big[V(C_0\sigma+n^{-4}\log 2-c b\delta^4)\big].             \tag{T9}
$$
For $C_1\sigma\delta^{-4}\le b<1$, $C_1$ sufficiently large, the
exponent is at most $-c' V b\delta^4$. We have proved
$$
 \boxed{\int c_h |\Delta|^r\,d\mu_B
  \le C_{k,r}\left[(\delta^r+\beta^q b)A_B+
               \beta^q e^{-c' V b\delta^4} Z\right].}              \tag{T10}
$$
Indeed the error is pointwise $O(\delta^r)$ off $F_T$ and $O(\beta^q)$
everywhere. For example take $b=\beta^{-q}\delta^r$. Then the first
term is $O(\delta^r)A_B$ and the second is
$O(\beta^q \exp[-c' V\beta^{-q-(r+4)/60}])Z$ at every fixed order.
This proves an absolute bound in units $A_B+Z$ for **all 64** periods
even on the faster cubes. The term with $Z$ may dominate $A_B$ for
a sufficiently depleted sector. The conclusion does not require that
the latter be bounded below.

### Addendum on any fixed vacuum power

Fix an integer $j\ge0$ independent of cutoff, now denoting a vacuum
mass power. Set $c_j=[m^j]p_m$ and $A_{B,j}=\int c_j\,d\mu_B$.
Equations (T8)–(T10) hold with $c_j,A_{B,j}$ throughout in place
of $c_h,A_B$, with constants allowed to depend on $j$. Indeed the
spectral mass polynomial alone gives $0\le v^j c_j\le p_v$.
The cost in (T8) is then $jt$ in place of $ht$, absorbed by
$C_j V\sigma$ because $\sigma\ge t/V$. Translation acts on the
whole vacuum polynomial, hence also on this coefficient. All other
steps of §3 are unchanged. For balanced rows this still extracts the
same mixed minor from the complete moving polynomial. No flux parity
input is needed for this generalization, and if the chosen power is
absent the left side is zero. We infer no lower bound on $A_{B,j}$
from this extension. Statements (T2)–(T4) and (T11) keep their
original $h$ and their respective hypotheses.

## 4. Removing the additive error when a coordinate is unused

Write the six bits as edges of a graph on the four axes. An unused
axis is an isolated vertex. Inclusion-exclusion gives
$4\cdot 2^3-6\cdot 2+4-1=23$ such graphs, all with $h=0$.
An enumeration of the $2^6$ bit strings in order
$12,13,14,23,24,34$ gives counts $1,6,16,13$ for even graphs using
$0,2,3,4$ vertices respectively and 28 odd graphs using four.
No change of binary basis can substitute for a literal unused axis
in the following estimate.

For these 23, [D folds](../../overlap_d11_nonexact_center_flux_20261226/sheet/folds.md)
lines 5–16 and 193–225 give (F6),
$$
                    A_B=Z_{B,0}\ge Z\exp(-C V\eta_N),\qquad
             \eta_N=N^{-1/4}(\log N)^{5/8}.
$$
To check applicability beyond the fixed-physical-side summary in the
sheet packet, the proof needs only the following finite inputs.
Take the unused coordinate as time in (C1) of D cuts, with its three
spatial periods copied through every time slice. Put
$t_*=N^{1/4}(\log N)^{3/8}$ and take a power of three
$l\asymp N^{3/4}(\log N)^{1/8}$, with $2l\mid N$. Then
$T_*=t_*+\log N\le N$, $l\to\infty$, $l/N\to0$ and
$\beta\le K_0\log N$. Raising $Z_{B,0}$ to $Z_{B,e^{-t_*}}$
costs at most $C[N^3+V(1+\log t_*)/t_*]$ in log by (C1). Comparing
to $Z_{0,e^{-t_*}}$ by (F1) costs at most
$C[VT_*^2/l+N^2 l^2 T_*]$. Both are $O(V\eta_N)$, and
$Z_{0,e^{-t_*}}\ge Z$. No fit or growing-side bound on $d$ enters
this calculation.

Since $\eta_N$ decays faster than every inverse power of $\beta$,
(T10) at $b=\beta^{-q}\delta^r$ yields
$$
                   \int c_h |\Delta|^r\,d\mu_B
                       \le C_{k,r}\delta^r A_B                     \tag{T11}
$$
for every fixed $k,r$ on both the slower and faster families.
For the other 13 even and 28 odd labels, the same inference from
(T10) would need control of the negative log of $A_B/Z$ at the
relevant scale. D pressure (3) alone has per-site cost $O(s)$.
The estimates (T4) and (T10) still apply, and §2 already yields
(T11) for every label on the specified all-onset fitted selection.

These estimates concern balanced minors weighted by the original
vacuum coefficient. They neither replace the low ordinary lists of
D sources (20) nor control arbitrary higher saturated cofactors on
fields where $c_h=0$. No independence of mixed factors, equality of
flux partitions, joint volume limit of all sources or physical Ward
normalization is inferred.
