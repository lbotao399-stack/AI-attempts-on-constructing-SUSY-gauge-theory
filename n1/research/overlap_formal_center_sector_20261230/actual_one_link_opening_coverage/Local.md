# Arbitrary sparse endpoints in the untwisted law

Independent paper argument for [#1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655),
Renko6626 and OpenAI Codex (subagent /root/gf2). The results below concern **pointwise**
coverage on a positive-measure region. They do not disprove averaged
coverage on the full law.

Use main `2132234d97c878a75827fbc268fe8642d228f42d`,
[regulator](../../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md)
19–65, [Wilson hops](../../overlap_adjoint_20261205/marked_locality.md)
18–51, [weight](../../overlap_adjoint_20261205/gauge_weight.md) §1 and
[D11 anchors](../../overlap_d11_nonexact_center_flux_20261226/anchors.md)
3–52, 68–89. Q denotes `first_quartet_integral` at
`4f99f0a73f2802cf541fdeafbdfb56ce7f72b9bf`, O denotes
`actual_higher_saturation_budget/Opening.md` at
`16d3c3388c4ee82517a573a7b65eded3f7df2d18` in the same research family.
Q/consequence.md 140–172,225–245 treats seven nontrivial fluxes and
the participation obstruction for local derivative tests. Here we use
**zero flux**, a different resonance with two charged colors, and
compare arbitrary endpoints directly.

Use $N$ equal and even, $V=N^4$, four AP signs and real adjoint hops,
$D=(1+\Gamma\operatorname{sign}H)/2$ for Hermitian mass-one Wilson $H$.
Count ordered heights $\sigma_i$ once per skew pair, $H_j=\prod_{i>j}\sigma_i$.
Write $g$ for the original product of corrected face weights,
$d\mu=g\,dU$ with probability Haar, and
$c_0=\operatorname{Pf}(CD)=|\det D|^{1/2}$ with the positive exponent,
$C=\mathrm{spinJ}^{-1}\Gamma$ and $\operatorname{Pf}C=1$.
Only the original scalar opening budgets are tested. No change to
[D11 sources](../../overlap_d11_nonexact_center_flux_20261226/sources.md)
176–207, their mixed factors or undivided kernel saturation is made.

## 1. An endpoint bound without a path

For two fields $U,E$ on the closed support put
$\delta_e=\|E_e-U_e\|_{\rm op}$ on each positive fundamental link.
Use site Euclidean norms on all twelve slots. For a subspace with
orthogonal projection $Z$ of complex rank $2j$, let
$$
 M_e=\|K_e Z\|_{\rm HS}^2,\qquad
 K_e(x)=e^{-\kappa\operatorname{dist}(x,e)}
$$
with periodic graph distance to the nearer endpoint and small fixed
$\kappa>0$. Then
$$
 \sigma_j(E)\le\|D(U)Z\|+
           C\Big(\sum_e\delta_e^2 M_e\Big)^{1/2}.                    \tag{L1}
$$
There is no admissible interpolation requirement. In particular the
endpoint can be selected after seeing the entire field.

Indeed write $R_X(t)=(H_X-it)^{-1}$,
$f(t)=(1/2+t^2)^{-1/2}$ and $B=H_E-H_U$. The Wilson gap gives
$\|R_X(t)\|\le f(t)$ and
$$
 D(E)-D(U)=-\frac{\Gamma}{2\pi}
          \int_{\mathbb R}R_E(t) B R_U(t)\,dt .                      \tag{L2}
$$
This follows by symmetric integration for the sign and absolute
convergence of the difference. The two resolvents can also be
interchanged. Conjugating the stencil by $e^{\kappa\operatorname{dist}(x,y)}$
for fixed $y$ changes its norm by at most $8(e^\kappa-1)$ in the
sense of the norm of the difference. Taking this below $1/(2\sqrt2)$
bounds the conjugated resolvent by $2f(t)$. Thus the block from $y$
to $x$ costs $2f(t)e^{-\kappa\operatorname{dist}(x,y)}$ and
$\|R_X(t)\|_{\infty\to\infty}\le C f(t)$ by shell summation.
With a smaller exponent in $K_e$, each endpoint value of $R_U(t)z$
costs $Cf(t)\|K_e z\|_2$ by Cauchy–Schwarz. Each oriented hop in
$B$ costs at most $2\delta_e$, with at most eight per output site.
Summing squares, integrating (L2) and using min-max gives (L1).
We also have
$$
 \|(D(E)-D(U))z\|_2\le C\|\delta\|_2\|z\|_\infty.                \tag{L3}
$$

For arbitrary events choose $Z$ from the first $2j$ singular vectors
with a measurable choice at ties. Let $M^\downarrow$ be the decreasing
rearrangement over links and $p_x=\operatorname{tr} Z_{xx}$.
On $\sigma_j(U)\le w/2$, existence of any supported endpoint moving
at most $k$ links and having $\sigma_j(E)\ge w$ requires
$$
 c w^2\le\sum_{i\le k}M_i^\downarrow
   \le C\min\{k\max_x p_x,\sqrt{k\sum_x p_x^2}\}.                \tag{L4}
$$
Indeed $\delta_e\le2$ and $K_e^2(x)$ has bounded row and column
sums. For any nonnegative measurable weight $A$, the $A\,d\mu$
mass of **any measurable subset** with this response is bounded
by $Ck w^{-4}\int_{\sigma_j\le w/2} A\sum_x p_x^2\,d\mu$.
One can use $A=H_i$, including on strata with vanishing vacuum.
The implication concerns a height threshold. A Schur amplitude on
one line alone does not imply a lower bound on the smallest height.

## 2. A spread charged doublet and a tube

At zero background take a commuting flat field $F$ with outgoing
wraps $\exp[-i(\pi+\theta_\mu)\sigma_3/2]$ in the fundamental and
identity elsewhere. Here $\sigma_3$ in the exponential is the Pauli
matrix. Put $\theta=\max_\mu |\theta_\mu|\le\tau$ for sufficiently
small fixed $\tau$. See [Flat](Flat.md) §1 for the equivalent constant links.
The two charged characters including AP are
$e^{\pm i\theta_\mu}$, the neutral character is $-1$. In D11's symbol
$$
 b=-1+\sum_\mu(1-\cos p_\mu),\quad
 r^2=b^2+\sum_\mu\sin^2p_\mu\ge1,\qquad s(p)^2=(1+b/r)/2 ,
$$
the waves $p=\pm\theta_{\rm vec}/N$ have common height
$s_F\asymp\theta/N$ (zero when $\theta=0$). For $b<0$ use
$s(p)^2=\sum\sin^2p_\mu/[2r(r-b)]$. Each wave has four spin
slots, hence their projection $P$ has complex rank **eight** and
site trace $8/V$. There are four soft skew pairs. The other heights
are $\ge 1/N$ for $N\ge4$, as proved below. The exact resonance
has $H_2=0$, so a positive deleted-weight example will use detuning.

Suppose $\|U-F\|_{\ell^2(\text{link chords})}\le R$ with $R$ small.
A ball in link logarithms of radius $R$ also satisfies this condition.
For large $N$, all changes of at most $k$ links from $U$ ending in
the corrected support satisfy
$$
 \boxed{\ \sigma_4(E)\le s_F+C(R+\sqrt k)/\sqrt V.\ }             \tag{L5}
$$
This is (L3) on the flat subspace. If each chord is at most
$\varepsilon\le N^{-6}$ one may take $R=2\sqrt V\varepsilon$,
yielding $O(\theta/N+\varepsilon+\sqrt{k/V})$.
It applies at every step of any sequence with the indicated total
number of distinct changed links. All bounds transport by site gauge
changes, spin cut moves and simultaneous center changes of lifts and
background. For site gauge copies the charged plane waves in the
proof are transported too. This does not identify inequivalent fluxes.

Here is a stronger control of the **actual** soft subspace.
Write $T_F=(D(F)|_{P^\perp})^{-1}(1-P)$ using only the hard inverse. For each
color separately the mean over the full momentum grid of
$\mathbf1_{\rm hard}s(p)^{-2}$ is at most 17. Here the summand on the excluded wave is defined as zero even at
exact resonance. Indeed $b\ge0$
costs at most 2. When $b<0$, each principal $|p_\mu|<\pi/2$,
and $s(p)\ge |\sin p_\mu|/2\ge |p_\mu|/\pi$.
For this inequality write $u=1-\cos p_\mu$,
$v=\sum_{i\ne\mu}(1-\cos p_i)$.
Since $-b=1-u-v\le\cos p_\mu$ and $r\ge1$,
$s(p)^2\ge(1-\cos p_\mu)/2\ge\sin^2p_\mu/4$.

For a charged hard wave $(2\pi m\pm\theta_{\rm vec})/N$ use
$\ell=\max_i|m_i|\ge1$ in principal coordinates. Then $s\ge\ell/N$
for $b<0$ and at most $64\ell^3+16\ell\le80\ell^3$ momenta
occur per shell. Thus the mean costs at most
$2+80 N^{-2}\sum_{\ell=1}^{N/2}\ell\le17$.
For the neutral grid use odd $j=\max_i|2m_i+1|$ up to $N-1$.
Here $s\ge j/N$ when $b<0$, the shell count is
$8j^3+8j\le16j^3$ and the mean costs at most $2+4=6$.
These estimates also prove the hard gap. By Fourier Cauchy–Schwarz,
$$
 \|T_F\|_{2\to\infty},\ \|T_F\|_{1\to2}\le\sqrt{17}.
$$
At each site the three colors are orthogonal and the spin matrix
on each hard momentum is $1/s$ times unitary. For $|\zeta|\le1/(2N)$
the reduced inverse of $D(F)-\zeta$ costs at most twice this.

Take an eigenvector $z$ of $D(U)$ with $|\zeta|\le1/(2N)$.
By the reduced inverse and (L3),
$$
 \|(1-P)z\|_\infty\le C R\|z\|_\infty,\quad
 \|z\|_\infty\le C\|z\|_2/\sqrt V,\quad
 \|(1-P)z\|_2\le C R\|z\|_2/N .                               \tag{L6}
$$
The second follows by absorption and the last by the hard gap.
There are at least eight such eigenvectors by (L5) at $k=0$ and
normality. There are at most eight by summing their squared projected
norms against $\operatorname{Tr}P=8$. Let $P_U$ project on them.
Then $\|P_U-P\|\le C R/N$ by summing the leakage squares and equal
ranks. Projecting the eigenvalue equation onto $P$, where
$D(F)$ is $s_F$ times an isometry, also gives
$$
 |\sigma_i(U)-s_F|\le C R/\sqrt V\quad(1\le i\le4).               \tag{L7}
$$
The index is zero along this tube by contracting the link errors
inside the collar for sufficiently small $R$ and using continuity
of the Wilson sign trace. At the flat field each momentum block
has zero Wilson sign trace.

On the domain of O §2 both the selected right and left soft lines
lie in $P_U$. Indeed $D^\dagger D=DD^\dagger$ restricts on the
Wilson positive and chiral positive spaces respectively to the two
squares of Q/local (L1)'s restriction. Thus by (L6), including at ties,
$a_e,b_e\le C/\sqrt V$ for every mark. Q/averages (A2)–(A3) gives
$$
 q_e\le C_p a_e b_e/(1+\sqrt\beta)\le C_p/[V(1+\sqrt\beta)] .        \tag{L8}
$$
For every fixed derivative menu the score $B_{M,L'}(w)$ in O (O9)
is identically zero here when $V(1+\sqrt\beta)w\to\infty$,
for every $M$ and $L'\ge1$, eventually. Outside its domain the score
is zero by definition. This includes the two-sided variant.

## 3. Linear cost in the changed volume

Here $R$ is sufficiently small and $N$ sufficiently large. Put
$P_*=P_U$, $J=1-P_*$, $T=(D(U)|_{\operatorname{ran} J})^{-1}J$ (only hard slots) and
$s_*=\sigma_4(U)$. We first prove, for the injection $\iota_y$
of a single site,
$$
 \|T\Gamma R_U(t)\iota_y\|\le5f(t).                                \tag{L9}
$$
For unit $x$ write $v=T^\dagger x$. Then $\|v\|_2\le2N$,
$\|Pv\|_\infty\le 2N\sqrt{8/V}$, and
$$
 (1-P)v=T_F^\dagger[Jx-(D(U)-D(F))^\dagger v].
$$
The adjoint difference satisfies (L3) by $\Gamma$-hermiticity.
Hence $\|v\|_\infty\le 2N\sqrt{8/V}+\sqrt{17}(1+CR\|v\|_\infty)$
is bounded. Fourier Cauchy–Schwarz gives
$\|R_F(t)^\dagger\Gamma T_F^\dagger\|_{2\to\infty}\le\sqrt{17} f(t)$
by the same shell sum, and $R_F(t)^\dagger\Gamma$ preserves $P$.
The resolvent identity and the row bounds above give
$\|R_U(t)-R_F(t)\|_{\infty\to\infty}\le C R f(t)^2$.
Consequently $\|R_U(t)^\dagger\Gamma v\|_\infty
\le(\sqrt{17}+O(R+N^{-1})) f(t)$, proving (L9) by duality.

For the change $U\to E$ denote $d_i=\|\delta\|_i$, $i=1,2$, and
$A=D(E)-D(U)$. We claim
$$
 \begin{aligned}
 \|TA\|&\le 20 d_2,&
 \|TA\|_{\rm tr}&\le C d_1,\\
 \|AP_*\|+\|P_*A\|&\le C d_2/\sqrt V,&
 \|TA P_*\|&\le C d_1/\sqrt V,\\
 \|P_* A P_*\|&\le C d_1/V . &&
 \end{aligned}                                                       \tag{L10}
$$
Here $\|\cdot\|_{\rm tr}$ is trace norm. In fact
$\|Bz\|_1\le 2\sum_{e=(x,y)}\delta_e(|z_x|+|z_y|)
\le 8d_2\|z\|_2$ by incidence eight. For the first bound use
the complementary spin projections in each pair of opposite hops.
The sum over directed hops of the squared norms of the input after
its spin projection is $4\|z\|_2^2$, since each axis contributes
both complementary projections at each site. Thus
$\|Bz\|_1\le 4\sqrt2 d_2\|z\|_2$.
Use (L9) with $R_U$ on the left and
$5\cdot4\sqrt2\int f^2/(2\pi)=20$.
For trace norm sum over individual hops of rank at most twelve
in (L2) with $R_U$ on the left and use (L9). The second row follows
from (L3),(L6) and, for $TAP_*$, from (L9) with
$\|Bz\|_1\le4 d_1\|z\|_\infty$. Here $R_E P_*$ costs
$C f(t)/\sqrt V$ into the site supremum norm. For the last row
use this estimate also at the other end with $R_U^\dagger\Gamma P_*$.

For $d_2\le1/40$, $J D(E) J$ is invertible on the hard space by
(L10). Given $z\in P_*$, take the trial vector
$z-(1+TAJ)^{-1}TAz$. Its hard output vanishes and its norm is at
least $\|z\|$. Its soft output is bounded by
$(s_*+Cd_1/V+C d_2 d_1/V)\|z\|$ by (L10). Hence
$$
                  \sigma_4(E)\le s_*+C d_1/V.                      \tag{L11}
$$
In particular this applies to **arbitrary supported changes of up to
six links** from the tube. Each changed link has six incident faces,
and any other link shares at most one of these for $N\ge4$.
There is a face with just that changed link. Its fundamental corrected
holonomy at $E$ differs from the one at $U$ by precisely that link
chord. The two distances to identity are at most $1/120$ and $4R$.
Thus $d_2\le\sqrt6(1/120+4R)<1/40$ for sufficiently small $R$.
For $k$ changed links one always has $d_1\le 2k$. The same $k/V$
gain holds for larger clusters satisfying the displayed smallness
condition. We do not assume a uniform hard inverse for arbitrary
clusters.

## 4. Even a large endpoint in a bounded cluster

There is a different bound **without** any smallness requirement on
the endpoint changes. For $k\ge1$ put $b_*=s_*+k/V$. Then
$$
 \boxed{\quad c_0(E)\le e^{C(1+k)} b_*^4 H_4(U).\quad}            \tag{L12}
$$
Multiply $D(E)$ on the left by $b_*^{-1/2}P_*+T$ and on the right
by $b_*^{-1/2}P_*+J$. For $D(U)$ the result is identity on $J$
and a contraction on eight complex slots. In the difference the
hard block has trace norm $O(k)$ by (L10). The two cross blocks
have rank at most eight and norms bounded by
$C d_2/\sqrt{V b_*}$ and $C d_1/\sqrt{V b_*}$, respectively.
The soft block has norm at most $C d_1/(V b_*)$. Thus the resulting
matrix differs from identity in trace norm by $O(1+k)$, since
$d_2\le2\sqrt k$, $d_1\le2k$. Use
$|\det(1+X)|\le e^{\|X\|_{\rm tr}}$ (expand in exterior powers and
bound their trace norms by the elementary symmetric functions of the
singular values). Undo the two multipliers. Their absolute determinant
product is $b_*^{-8}/H_4(U)^2$. Taking the square root proves (L12),
even if $D(E)$ has a kernel. This determinant estimate needs no
lower bound on the final hard singular values.

The true gauge factor obeys $g(E)\le e^{C(1+\beta)R^2}g(U)$.
Indeed every face weight is maximal at identity by Cauchy–Schwarz
for the bump convolution and the trace inequality. Near identity
the logarithm drops by at most $C(1+\beta)$ times squared chord
by smoothness and the maximum property. The sum of squared chords
at $U$ is $O(R^2)$ by telescoping and bounded incidence.

For a concrete example take all four $\theta_\mu=1/N$,
$R\le\kappa_0/\sqrt\beta$ with $\kappa_0$ fixed,
$\beta\asymp\log N$, and a target $w$ with $N^{-2}=o(w)$.
Then (L7) gives $\sigma_i(U)\asymp N^{-2}$ for $i\le4$
uniformly. This is an open ball of positive Haar and
$H_j\,d\mu$ mass for $j=1,2$ when $0<R$ and strict radius is used.
For each fixed $k$, simultaneously for **all** such endpoints,
$$
 \frac{g(E)c_0(E)}{g(U)H_j(U)w^j}
       \le C_k (N^{-2}/w)^j=o(1),\qquad j=1,2 .                    \tag{L13}
$$
Indeed $H_j(U)\asymp (N^{-2})^{4-j}H_4(U)$ on this ball.
In particular no choice of a bounded cluster, axes, derivative order
or amplitude can force an endpoint lower bound of O (O3)'s size
$g(U)H_2(U)w^2$ here. The same conclusion persists for
$k=o(\log N)$ when $w=N^{-1+o(1)}$, by (L12).
For the height threshold alone (L5) rules out
$k=o(Vw^2)$ in the same example. This last assertion about heights
does not extend the determinant estimate to that range.

Both $w=a$ and O's even target
$w=a(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$ satisfy these
conditions at fixed $d=aN>0$ and also for $d$ bounded below with
$d^4=O(\beta)$ on the logarithmic fitted selection
(O's companion README, geometry section). No independent sector
tuning is involved. The direct value $\sigma_2(U)/w$ and every
fixed-menu $q_e/w$ tend uniformly to zero there. In (O9) restricted
to this ball the left side is zero and the right side is positive.
A comparison using transport multiplicities, a different weight or
a separate estimate on the missed mass is outside this negative
conclusion. None of these arguments supplies a uniform probability
lower bound on the example or decides global (O9).

## 5. Exact finite checks

Running `python3 -I -B local_checks.py` here gave

```text
Max shared faces (N=2,4,6) (2, 1, 1)
Shell majorants checked for seven even sides
N=4 charged blocks and soft skew pairs (512, 4)
Six-link constants and 3 block rescalings passed
```

The charged test uses $\theta_\mu=8\arctan(1/200)$ at $N=4$,
with rational sines and cosines and exact squaring after the sign
test. The block tests include a singular hard block with invertible
full matrix, a singular full matrix by Schur cancellation and a
nonsingular case. These are algebra checks of the rescaling, without
any assertion that such blocks are realized as gauge fields.
