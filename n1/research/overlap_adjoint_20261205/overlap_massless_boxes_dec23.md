# Local boxes in the original overlap law down to zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01,
D02, D04 and D10. Li Botao, operator. OpenAI Codex GPT-6 /root,
23 December 2026 UTC. Output [adjoint overlap](./).
Input main **97abf2286b9a81a786469ead47b1e5a128b775ad**,
map 1.10.0, ledger **50548c95a75b0d77e6e10754851c40175723cd47**,
assessment **91c3949c33e68249382b01a0407102ee55e66b70**.
All earlier repository references in this packet use that main.

[Physical box comparison (1)](overlap_thermal_boxes_pressure_dec23.md),
blob **681984e1395e9c77b0456c6ec167b14705ea6397**, uses a positive
lower bound for the singular values. [Slabs §3](overlap_thermal_boxes_slabs_dec23.md)
uses a positive mass again on arbitrarily distant cuts. Remove
both restrictions for compact physical observations, in particular
when taking the four-volume to infinity **first** at $m=0$.
Test the actual path laws, low-mode projections and mixed source
coefficients under a common vacuum. Require distinct technical
and scope review. The separate ordinary excess at zero mass
requires bounds on undivided minors.

## 1. The comparison on all tori

Use [the thermal action and spin signs](overlap_thermal_rows_target_dec23.md),
blob **59e8a561bb12c6d94d86b729ec840b5f7800ff8b**, with
$$
 \begin{aligned}
 a&=(32\cdot3^j)^{-1},\qquad
 \beta=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8},\qquad
 N=32\cdot3^i,\quad i\ge j,\quad 0\le m\le1,\\
 A&=N^3,\quad V=N^4,\quad
 \ell=1+\log\beta,\quad s=\ell^{33}\beta^{-3/2},\quad \omega=s^{1/4}.
 \end{aligned}                                                       \tag{1}
$$
Keep its allowed $\xi$, $g^2=4/\beta$, [smooth gauge product](gauge_weight.md),
periodic spatial spin, antiperiodic time and periodic gauge links.
For the Hermitian Wilson kernel $H$, chirality $\Gamma$ and
[Majorana charge $C$](measure_and_chiral.md) the exponent is
$+\lambda^T C D_m\lambda/2$. The [November Safe.polar_square,
Safe.polar_star and WilsonFrame.overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64)
at **87963f7dd352d0ef4ef29b075298251b2d95ad86** apply since
[the support bound (2)](plaquette_low_mode_count.md) gives $H^2\ge1/2$.
Thus $2D-1$ is unitary and the singular slots satisfy
$$
 \begin{aligned}
 D&=(1+\Gamma\,\mathrm{sign}(H))/2,\qquad D_m=m+(1-m)D,\qquad
 |D_m|^2=m^2+(1-m^2)|D|^2,\\
 p_m&=\operatorname{Pf}(CD_m)=|\det D_m|^{1/2},\quad
 Z_m=\int p_m\,d\mu_\beta,\quad
 d\mathbb P_m=p_m\,d\mu_\beta/Z_m .
 \end{aligned}
$$
Use $Z_{\rm g},\mathbb P_{\rm g}$ for the corresponding pure
gauge quantities with $p_m$ replaced by one. For $t\ge1$ and
$v=\max(m,e^{-t})$ we have
$$
  p_m\le p_v,\qquad
  \log\|d\mathbb P_m/d\mathbb P_v\|_\infty
       \le\log(Z_v/Z_m)\le C[A+V(1+\log t)/t] .                       \tag{2}
$$
Indeed for $m<e^{-t}$ use $Z_m\ge Z_0$ and [frequency comparison (1)](overlap_frequency_mass_dec20.md),
blob **622b5962f8e7c1cddd9e8e9f16b39b91a42c1dd1**. Its two
periods here are $N,N$, both even, and $\beta\le N$ eventually.
The common shift of the gauge action cancels. This one-sided
comparison allows zeros of $p_m$.

Use a fixed nonnegative integer $c_0$ and tile side
$n=16\cdot3^{j+c_0}$ when $i\ge j+c_0$. Set
$t=n^{1/3}$ for now. For any mass $v\in[e^{-t},1]$ use the
open integrals of physical box comparison §§1–2 with $v$
in place of $m$ and $k=\lceil C_1t\rceil$ in place of
$\lceil\beta^2\rceil$, for sufficiently large fixed
$C_1$. In particular truncate the sign after $k$ terms, remove
a margin $3k$ and use the even function of the remaining
Hermitian matrix
$$
 h(x)=\tfrac q2\log\max(v/2,\min(|x|,2))+\theta f(x),\qquad
 f(x)=\omega^6/(x^2+\omega^2)^3,\quad 0\le q\le2,\quad 0\le\theta\le1.
$$
The pure case is $q=\theta=0$. With the shifted weights and
$M_v=\Gamma D_v$, write $Z_N(q,\theta)$ for the integral of
$p_v^q e^{\theta\operatorname{Tr}f(M_v)}$ and $Z_{\rm box}(q,\theta)$
for this open integral. Then
$$
 \left|\frac{\log Z_N(q,\theta)}V-
          \frac{\log Z_{\rm box}(q,\theta)}{n^4}\right|
       \le C[(e^t+\omega^{-1})e^{-ck}
                   +(1+t)k/n+(1+\beta)/n]\le C n^{-1/3}.            \tag{3}
$$
In detail, the sign error is at most $Ce^{-ck}$ by
$0\le1-H^2/64\le127/128$. Choose $ck\ge3t$. The Lipschitz
constant of $h$ is at most $C(e^t+\omega^{-1})$ and its
variation plus supremum is at most $C(1+t)$. Thus singular
perturbation before compression and eigenvalue interlacing
at the $C Vk/n$ deleted slots give the first two costs. The
clip is inactive on the original spectrum. On the compression
of the truncation of a supported field, the real part after
left multiplication by $\Gamma$ is at least $v-Ce^{-ck}\ge v/2$.
The retained entries are internal to each tile. They have
the same reflection covariance for every $k$. The even
number $N/n$ of tiles in each direction permits the repeated
reflection and common tangential bins of physical box comparison
§2. Keeping the heaviest bin costs $C n^3$ per tile. Its
reflections and seam links near one put the crossing faces
where the collar is bounded below. Their cost and the
seam link cost give the last term of (3). Dropping the
shifted seam factors gives the other inequality. The estimate
holds on $2n$ with **the very same** open integral.

## 2. Trace event and local probability

For the actual $m$ in (1) choose $v=\max(m,e^{-n^{1/3}})$.
Write $\mathbb P_{{\rm box},v}$ for the open law at $q=1,\theta=0$
and $\mathbb P_{{\rm g},{\rm box}}$ for the pure open law. Then
$$
 \boxed{\begin{aligned}
 Z_m/Z_{\rm g}&\ge e^{-CV},\qquad
        Z_{\max(m,\beta^{-1})}/Z_m\le e^{CVs},\\
 \log\mathbb E_{\rm g}(Z_{\rm g}p_m/Z_m)^2&\le CVs,\qquad
 \log\mathbb E_{{\rm g},{\rm box}}
       (d\mathbb P_{{\rm box},v}/d\mathbb P_{{\rm g},{\rm box}})^2
                         \le C n^4 s,\\
 \mathbb P_m\{\operatorname{Tr} f(\Gamma D_m)>C Vs\}
                 &\le e^{-cV\beta^{-2}s},\qquad
                         \mathbb E_m E_p\le C/\beta .
 \end{aligned}}                                                       \tag{4}
$$
Here $E_p$ is the original plaquette deficit. For conclusions
without a specified box choose $c_0=0$ so every $N$ is covered.

Indeed on $2n$, $\beta/\log(2n)$ stays in a compact positive
interval. At $v$ the vacuum lower bound and second moment follow
from [corner (1)–(2)](overlap_corner_pressure_dec19.md)
as in physical box comparison §3. For the mass ratio use
the same estimate at $\beta^{-1}$ when $v<\beta^{-1}$.
Use (3) on the two tori with $q=0,1,2$ and $\theta=0$.
Since $n^{-1/3}$ and the per-site error in (2) are smaller
than every fixed inverse power of $\beta$, the conclusions
for $m$ follow by $p_m\le p_v$ and (2).

On $2n$, [the matched trace bound §1](overlap_thermal_rows_gauge_dec23.md),
blob **2decb415dbfb49fcade8038dcfcde7b4dcac35b5**, bounds the
trace by $C(2n)^4s$ outside probability
$\exp(-(2n)^4\beta^{-1-1/440})$. On that exceptional set
use $12(2n)^4$. At $\theta=\beta^{-2}$ the log moment per
site under $\mathbb P_v$ is at most $C\theta s$. Transfer by
(3) at this tilt and zero tilt. The slot identity gives
$\||D_v|-|D_m|\|\le e^{-t}$ if $v>m$, so the trace changes by
at most $CV e^{-t}/\omega$ even if the massless determinant
vanishes. Apply (2) to the moment and use exponential Markov.
For the face estimate the pure energy exponential at tilt
$\beta/4$ costs $CV$ by physical box comparison §3. The
relative entropy to pure gauge is bounded by the log second
moment by Jensen. Apply the entropy inequality, positivity
and translation in each face orientation.

For a specified tile $Q$ use the marginal on all internal
links. We claim
$$
 \boxed{\displaystyle
 D_{\rm KL}(\mathbb P_m|_Q\Vert\mathbb P_{{\rm box},v})
                          \le C n^4(1+\log n)n^{-1/3}.}              \tag{5}
$$
Relative to the product of the open laws with independent
seam Haar the full log density of $\mathbb P_v$ is bounded
above by $C V n^{-1/3}$ by the upper integrand comparison
and (3). Add the log cost in (2) **before** taking expectation
in $\mathbb P_m$. The joint divergence dominates the sum
of tile marginal divergences by the chain rule. They coincide
by translations, restoring the time seam with diagonal site
signs on the spinors. Divide by $V/n^4$. No triangle inequality
for entropy is required.

## 3. Physical singular counts on arbitrarily large volumes

Write $\kappa=1/100000$ as in [scale pressure (2)](overlap_scale_pressure_dec22.md),
blob **6bcb68896687e1d882c454ce7c9a367022818555**. For each
fixed $\delta>0$ and $0\le m\le a^\delta$, let $n_\delta(D)$
here count the singular slots through **$a^\delta$**, including
zeros, with complex multiplicity. Then
$$
 \boxed{\begin{aligned}
  0\le V^{-1}\log(Z_m/Z_0)&\le C_\delta\ell^2\beta^{-2-\kappa},\\
  V^{-1}\log\mathbb E_m
        \exp\left(\tfrac18\delta\log(1/a)n_\delta(D)\right)
                &\le C_\delta\ell^2\beta^{-2-\kappa}.
 \end{aligned}}                                                       \tag{6}
$$
Use $c_0=0$, $2n=1/a$. Apply (3) at the two floored masses
$\max(m,e^{-t})$ and $e^{-t}$ on both tori, then (2) at zero
on the large torus. On $2n$ use monotonicity and scale
pressure at $a^\delta$. This proves the first line since
the two per-site errors are smaller than its right side.
Raise the actual mass to $a^{\delta/2}$. On each counted
slot the ratio of singular values is at least
$a^{-\delta/2}/\sqrt2$ and on the others at least one.
Taking half powers proves the second line by integration
with (6) at $\delta/2$. At $m=0$ the comparison holds
directly after multiplication by $p_0$.

For any fixed fine site $x$ let the subscript $xx$ mean the
diagonal twelve-slot block. Translation and Jensen imply
$$
   \mathbb E_m\operatorname{Tr}
   [\mathbf1_{[0,a^\delta]}(|D|)]_{xx}
                          \le C_\delta\ell^2\beta^{-3-\kappa}.        \tag{7}
$$
This bound on expected local trace does not bound an inverse
on a transported physical row.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
