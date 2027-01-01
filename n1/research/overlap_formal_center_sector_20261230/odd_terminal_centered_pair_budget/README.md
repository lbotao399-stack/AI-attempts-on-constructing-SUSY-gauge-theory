# How much of the odd mass coefficient reaches the terminal pair?

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· independent D11 [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907) supplier
· Renko6626 · OpenAI Codex · 30 December 2026 UTC
· original main `2132234d97c878a75827fbc268fe8642d228f42d`.

**At fixed stop, the rescaled share tends to zero.**
The full centered pair test after the unmarked substitution
retains $c_1\|R_{s:J}u\|^2$ at nullity two and zero on
higher strata. Let $T_s$ be its integral and $z_1=T_J$
the microscopic first mass coefficient. Remove the known
column dilation and the actual A wave. For real normalized
transitions and $z_1>0$ the remaining share satisfies
$$
 F_s=L^{J-s}e^{-\sum_{j=s}^{J-1}\zeta_j}T_s/z_1
       \ \le\ P_{s:J}\ \le\ C_{L,x,\alpha,s}(1+J)^{-\gamma},
 \qquad \gamma=\frac{(23/48)^8}{16\alpha\ell}>0 .
$$
Here $\alpha$ is the fixed positive stiffness in N (118.11)
and $\ell=11\log L/(3\pi^2)$. The first bound is the
explicit two-step product in [loss (7)](loss.md). The
second uses only the A upper band on the inverse couplings.
The constants are uniform in the side, the 28 odd labels
and the incoming vectors. No weak-field predicate, gauge
concentration estimate or unmarked comparison is needed.
A fixed positive retained fraction would contradict the
actual process.

The direction is useful. A **lower** estimate on the
compensated terminal reading $D_s=e^{-u_0^A}T_s$ yields
$$
       e^{-u_0^A}z_1\ge
           L^{J-s}e^{-\sum\zeta_j}P_{s:J}^{-1}D_s .
$$
We give a second result providing such an estimate at
the **prescribed real target**, conditional on the
terminal regular representation and smooth reference
inputs below. At the original odd stop of side $n$ a
sufficient criterion is $C_{L,h_*} n\eta\le1$, with
$\eta$ the regular anchored norm. This replaces the
condition of small **total** correction $n^4\eta$.
In particular with $\eta\le w_s/500$ it covers physical
sides up to $c_{L,h_*}x^{3/4}/\sqrt{S_x}$, at fixed
sufficient delay. The window remains finite. This is
a lower bound derived on a gauge ball at the stop,
with its Haar and scalar costs retained.

## What is needed for each use

1. **Finite transition.** [Loss (1)–(8)](loss.md) uses
   the actual raw-tree auxiliary column, four-box averaging,
   the normalized chronological gauge and tag kernels,
   centered substitution, the cofactor identity and real
   data. Two successive variances can be read as one
   variance. The inner paths within their cells use no
   middle data. An outer tree edge is exactly the raw
   noisy bond. Both statements survive arbitrary clipping
   elsewhere. Integrate the future draws before using
   the noise bound. No bound after conditioning on
   a fixed final link is claimed. Equation (8) also applies
   before dividing by $z_1$.
2. **Terminal input.** For [row (9)–(12b)](row.md) use
   just the smooth reference ball and Odd/bands inputs
   there, including the gap off the mandatory line,
   the stationary displacement, site bounds and common
   analytic strip. The proof controls an absolute row
   of the regular inverse by $C_L n$ using a fixed-order
   truncated parametrix. A weighted supremum in the
   column coordinate has the same cost. No physical
   inverse is assumed on other fields.
3. **Real lower comparison.** [Terminal (13)–(18)](terminal.md)
   additionally needs the exact held formula on that
   ball, actual scalar bound and the **labelwise** regular
   norm with the cover and slot moments, $h_*>G$.
   The initialized Inherited theorem is one conditional
   source of that norm, with all its hypotheses. The
   tree expansion tests one paired bra, preserving the
   signed Wick sum. It works with an extensive scalar
   and with no lower assumption on $z_1$. The most
   local sufficient test uses the actual slot sums and
   covariance in (13a) and (15).
4. **Physical restoration.** [Physical (19)–(23)](physical.md)
   uses these conclusions with the independent Seed
   upper estimates. In the window they imply
   $e^{-C_{d,\epsilon}(1+J)^{1/2+\epsilon}}\le F_s$
   for $0<\epsilon<1/2$. With the independent source
   and moment inputs the massless integrated site norm
   in units of $z_1$ is bounded by $a^{5-o(1)}$.
   The signed block (22) keeps the original clover
   and polar rows and the microscopic kernel.
   An auxiliary pair cannot replace this insertion.

## Fixed conventions

Use periodic fundamental $SU(2)$ links on equal even sides,
a closed binary face field $B$ with periods $b_{ij}$ and
$b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}=1\bmod 2$.
There are 28 such classes. The trivial flux and all 35
rank-two cases including the seven resonant ones are excluded.
Take vacuum angle zero, the A bump $f$ of radius $1/240$,
unnormalized fundamental trace and probability Haar. Using
$\beta=\beta_{\rm bare}$ only in this display, the microscopic law is
$$
 d\mu_B=\prod_e dV_e\prod_p W_\beta((-1)^{B_p}V_p),\qquad
 W_\beta(G)=e^{\beta\operatorname{Tr}G/2}
                   \int f(W)f(G^{-1}W)dW .
$$
Face chords use the same correction. A representative shift
also moves its insertions. Center-link changes preserve
adjoint transports and do not compare inequivalent flux
integrals. Retain the actual rooted tags, separate slice
and repair trees, winding conventions and every negative
decision.

Use three real adjoint colors, all four antiperiodic spin
seams along every path, height-one Hermitian Wilson kernel
and one Majorana in increasing site, spin, color order with
positive Berezin exponent. Write
$$
 D=(1+\Gamma\,{\rm sign}H_W)/2,\quad
 C=J_{\rm spin}^{-1}\Gamma,\quad
 D_m=D+m(1-D),\quad
 c_1=[m]\operatorname{Pf}(C D_m),\quad
 z_1=[m]Z_{B,m}=\int c_1 d\mu_B .
$$
Keep $\operatorname{Pf}C=1$ and the exact unmarked centered
ket substitution at fixed held output of Odd/cofactor.
A09 with F/anchors gives odd zero-pair count on the admitted
cell. The empty pairing is zero. $c_1$ is positive at nullity
two and zero on the higher strata. Keep all higher source
words undivided there. There is no positive sea mass.
Use $z_1>0$ only for normalized readings, whether supplied
separately at finite cutoff with the hypotheses of
F/anchors §2 or implied in the real comparison window.
No uniform support estimate follows from finite positivity.

Fix $d=3^i=aN$, $i\ge0$, $a^{-1}=n_0L^J$,
$n_0=32\cdot3^{j_0}$, $L=3^{k_0}$, $n_s=n_0dL^s$.
Take the same fitted trajectory of A/AP target §1, both
kinetic tests, compensation, stationary history, wave and
subtractions. At the microscopic end
$\beta_{\rm bare}=\beta_J^A-2\kappa_{\rm collar}$. At a step use
$$
 x_s=x+11s\log L/(3\pi^2),\quad y=x_{s+1},\quad
 g=y^{-1/2},\quad S=S_y=e^{(\log\log y)^2},\quad
 t=g S,\quad t'=\tau_s=x_s^{-1/2}S_{x_s},
 \quad w_s=gt',\quad b=\lceil(\log x_s)^2\rceil .
$$
Require $x_k/2\le\beta_k^A\le2x_k$ on real steps.
The symbol $t$ in loss §3 instead denotes the noise
tilt $\alpha\beta^A_{j+2}$. Take the same common target
with displacement $xz/[8(1+\log x)^{30}]$ when used,
without selecting a new displacement for a sector.
Fix the original reserves, large $L$, slot weight and
sufficient delay with $n_0\asymp_L(\log x)^2$. Keep the
actual odd stop
$$
         s_*=\min\{s:n_0L^s\ge4\tau_0^{-1/2}\},
                    \qquad J\ge s_*+1 .
$$

## Unresolved

Verification of the common A fit and the complete
initialized representation with all local bounds is
external. So are the smooth field inputs of Odd/bands
and the marked, contact and guard estimates under the
individual hypotheses listed in [sources](sources.md).
No fixed-target comparison for all physical sides,
leading asymptotic for $[m]Z$, full support floor,
sector-weight comparison, unrestricted joint limit,
R8 closure, continuum construction, physical spectral
gap or score change follows. In particular no argument
varies the common fit with side to enforce (17).

Run `python3 -I -B replay.py` here with the pinned tools.
The [receipt](receipt.md), [source pins](pins.json) and
[log](replay419.log) record the checks. Lean covers
finite parts. The analytic proofs are written arguments.
