# Comparing the two conditioned excess counts

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· adjoint overlap D11/A09 · 30 December 2026 UTC
· Renko6626, operator · OpenAI Codex
· [source pins](pins.json) · [proof scope and replay](receipt.md)

**The order-one upper bound on the signed integral is still open.**
We transfer both signed and positive-part integrals to one matrix
on the width-three cell roots with vanishing absolute error, keeping
the hard determinant in both conditional laws. We also reduce the
comparison to correlations measured at one height, with explicit
sufficient inequalities. On actual common exteriors the conditional
comparison can fail by a logarithm even with bounded counts.
Those particular exteriors have negligible integrated weight.

## Question

Fix a flux and a sign $\chi=\pm1$. Put $h=\operatorname{Pf}(b)\bmod2$,
$r=h+2$, $t=(a\rho^2)^{r/2}$,
$\mathcal I=\{|\nu|=2h\}$ and
$\mathcal A=\{\nu=2\chi r\}$ with the chosen removal below.
For each $T=\mathcal I,\mathcal A$ use $k=h,r$, respectively.
In increasing order count the $6V$ singular values $\sigma_i$ of
$D$ **once per skew pair**. Define
$$
 C(y)=\prod_i\max(y,\sigma_i),\qquad
 n(y)=\#\{i:\sigma_i\le y\},\qquad H_k=\prod_{i>k}\sigma_i,
$$
$$
 Q_T(y)=\int_T \prod_{i>k}\max(y,\sigma_i)\,d\mu_B,\qquad
 dP^T_y=\frac{\mathbf1_T\prod_{i>k}\max(y,\sigma_i)}{Q_T(y)}d\mu_B .
$$
For $y>0$ the product is $C(y)y^{-k}$ on $T$, so $P_y^T$
is the original common floor conditioned on $T$. The endpoints
are $Q_{\mathcal I}(0)=z_h$ and $Q_{\mathcal A}(0)=Z_\chi(\mathcal A)$
in PI/odds. Work past their positive onset. The same events are
used for every $0\le y\le t$. In particular no extra zero modes
are removed. Put
$$
 m_T(y)=\mathbb E_{P_y^T}(n(y)-k),\quad
 D(t)=\int_0^t(m_{\mathcal I}-m_{\mathcal A})\,dy/y,\qquad
 D_+(t)=\int_0^t(m_{\mathcal I}-m_{\mathcal A})_+\,dy/y.
$$
PI/odds (O1) says
$$
 (a\rho^2)^r Z_\chi(\mathcal A)/z_h
   =\exp[L(t)+D(t)],\qquad
 L(t)=\log[t^2 Q_{\mathcal A}(t)/Q_{\mathcal I}(t)] .
$$
This is the surviving index-protected contribution of Q/block
(B12) in the sector's own minimal unit. Here $D(t)$ denotes the
integral, while the unadorned matrix $D$ denotes the overlap.
An upper bound on $D_+$ would suffice for the count part of
this test. A separate upper bound on $L$ would still be needed
unless one controls the sum directly.

For the residual, remove the unions specified by PI/repair
(R1)–(R3) in both possible minimal signs. In particular one can
use its connected masks through $10\log N/\log\log N$ links and
translated interior Dirichlet boxes with $o(\beta)$ links, with
$\theta=0$, the prescribed vanishing tolerances and the original
fitted slope. These removed pieces have a decaying scaled upper
bound on the assumptions of PI. The whole tube of PI/diffuse (F1)
remains by PI/boundary (F6). One may instead make no removal.
The new estimates also apply with any fixed measurable restriction
having the indicated endpoint and tube conditions, subject to the
explicit translation, gauge invariance and mask conditions in each
note. No selection depends on the spectral threshold being swept.

## Results and missing estimates

1. **Matrix transport.** [Pencil](pencil.md) (P1)–(P8) computes
   both the count and the clip by a threshold-dependent Schur
   complement. It then constructs an alternative fixed matrix
   $E_p$ with $6V/81$ complex coordinates, using the actual
   coisometry $Q$ on one Weyl space. The hard space is
   $(MD^\dagger DM)^p\ker Q$ on that space. The hard determinant
   is retained explicitly, all gauge variables remain, and the
   nullspace is exact. At $p=1$ the signed error is $O(Vt^4)$.
   At $p=2$ the error integrated in absolute value for each
   sector mean is $O(V^2 t^8)=o(1)$, hence the positive-part
   integral also transfers. Increasing $p$ here keeps the
   dimension fixed. This is a spectral calculation on the
   first physical block.
2. **A single height.** [Defects](defects.md) (C1)–(C5) uses
   only $P^{\mathcal I}_t$ and $P^{\mathcal A}_t$ to reconstruct
   the two readings to error $\exp[-(r-o(1))M]$ with
   $M=V\beta^{-3-1/100000}$. It takes joint occupations through
   $\lceil M/\log N\rceil$ orders under the pressure and tube
   inputs. This rank is subextensive and still grows. At a
   squared height $a_i$ on the opposite Weyl space the variable
   is $d_i(x)=\min(x,(1-a_i/t^2)_+)$.
3. **Cancellation test.** At radius $R=\beta$, (C7) and (C9)
   suffice for $D_+=O(1)$. (C7) is a separate bound through
   $\lceil\beta M/\log N\rceil$ orders on the connected
   coefficients from (C6). Subject to it, comparison of the
   sectors is required only through $\lceil5\log N/\log\beta\rceil$
   orders. In particular the second coefficient is half the
   difference between the variance of $\sum d_i$ and the mean
   of $\sum d_i^2$. [Spatial](spatial.md) (S3)–(S7) gives
   sufficient bounds by spatial correlations of paired minors
   with no eigenvector labeling. **Neither high-order control
   nor the required matching is proved.** The individual
   one-point smallness per site follows from existing inputs.
4. **Matched gauge observations.** [History](history.md)
   (H1)–(H5) compares the signed reading to one on a shared
   pure gauge disintegration. For example measure conditional
   rank variables on $m$ separated parallel links as in §2.
   With $\eta=m(1+\log\beta)^{33}\beta^{-3/2}=o(1)$, a median
   of the matched conditional readings differs from $D$ by
   $O(\sqrt\eta)$. The weighted common mean costs $O(\eta)$.
   An upper bound on a fixed positive fraction of these
   histories would suffice, including arbitrarily high
   measurement resolution. These observations reveal limited
   gauge information. They do not include a whole exterior.
5. **Obstruction and its size.** [Obstruction](obstruction.md)
   (X1)–(X7) constructs open sets of common exteriors off a
   fixed-size box in every class. The integrated conditional
   difference there is at least $(4-r-o(1))\log N$, even with
   a uniform bound on the number of lines below $t$. There
   the conditional version of (C7) fails. The same histories
   have log probability $-9V\log N+O(V\log\beta)$ under both
   top laws, and deleting them changes even $D_+$ by at most
   $\exp[-9V\log N+O(V\log\beta)]$. A uniform comparison on
   every exterior is false. This example leaves the full
   mean undecided.

## Source conventions

Use all four equal even axes $N=32\cdot3^i$, $V=N^4$,
$a^{-1}=32\cdot3^j$, $d=aN=3^{i-j}$ fixed sufficiently
large, with $i\ge1$ for the block. Refine first.
Use the fitted bare trajectory where applicable, assuming
$\beta/\log N$ in a compact subset of $(0,\infty)$.
Set $\rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$.
No new target or subtraction is chosen.

On periodic fundamental $SU(2)$ links and closed binary $B$,
with binary periods $b_{ij}$, take
$$
 h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2,\qquad
 d\mu_B=\prod_p W_\beta((-1)^{B_p}U_p)\,dU,
$$
$$
 W_\beta(X)=\exp(\beta\operatorname{Tr}X/2)
      \int f(Y)f(X^{-1}Y)\,dY,\qquad
 f(Y)=\mathbf1_{v<1}\exp[-1/(1-v)],\qquad v=240^2(2-\operatorname{Tr}Y)
$$
with zero extension at and beyond one, fundamental trace and
probability Haar. Use all components at zero angle, separately
for 36 even and 28 odd flux labels. Link signs with compensating
coboundary changes preserve the corrected faces and the adjoint
operator with spectators pulled back. Fundamental holonomies
and fluxes remain distinct. A spin cut move acts by site signs
on spinors and rows.

The four AP seams enter the signed adjoint shifts **before**
forming the mass-one Wilson sign. Use
$$
 D=(1+\Gamma\operatorname{sign}H_W)/2,\quad
 \nu=\operatorname{Tr}\Gamma(1-D),\quad C=J_{\rm spin}^{-1}\Gamma,\quad
 c_j=[m^j]\operatorname{Pf}(C[D+m(1-D)]).
$$
The charge form $C$ has positive Pfaffian in site, spin, real
adjoint color order and the Berezin exponent has positive sign.
The notation $C(y)$ above always means the floor product.
For one Majorana, $2s=\dim_{\mathbb C}\ker D$ with
$s\equiv\nu/2\equiv h\bmod2$. There are $s$ zero powers and
one factor $\sigma^2+(1-\sigma^2)m^2$ for each nontrivial
quartet, hence $c_h=H_h$ and $z_h=\int c_h\,d\mu_B$.
The odd vacuum at zero mass is identically zero. No sea mass
or fieldwise division by $c_h$ enters. The original ordinary
sources are on the left with factors $\sqrt a$ on base rows,
equation rows first with the prescribed subtraction. Q/block's
index selector multiplies the undivided bilinear insertion,
including equal sites. The comparison here does not replace
these rows or impose a new sign convention. It concerns the
scalar protected estimate alone.

In the proof files A and F denote the pinned main directories
`n1/research/overlap_adjoint_20261205` and
`n1/research/overlap_d11_nonexact_center_flux_20261226`.
PI is protected_index_weight, Q is first_quartet_integral,
R is low_rank_pressure, and P is pfaffian. See
[receipt](receipt.md) for the exact inputs, assumptions and
review. The finite checks run independently in this folder
with `python3 -I -B -W error replay.py`, using Lean 4.19.0 or
4.32.0 and Python with SymPy 1.14.0.
