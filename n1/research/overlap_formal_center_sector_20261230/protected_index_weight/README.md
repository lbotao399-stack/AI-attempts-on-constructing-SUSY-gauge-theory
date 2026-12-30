# The protected first quartet in the original gauge integral

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· adjoint overlap D11 and A09 · 30 December 2026 UTC
· Renko6626, operator · OpenAI Codex
· [verification and inputs](receipt.md) · [immutable pins](pins.json)

**The uniform protected bound remains open.** A polynomial upper
bound with decay holds on a union of actual gauge fibers that
admit a low-energy minimal completion of controlled local spectral
cost. There is also an obstruction to covering the rest by such
fibers. At the resolution of the available pressure estimates, a
neighborhood missed by the comparison carries the same leading log
weight as the whole protected integral. This remains true on a
signed test inside a prescribed physical tile. The resolution is
too coarse to infer even a polynomial lower rate.

## The exact target

In a fixed flux class let $h$ be its Pontryagin parity, $r=h+2$,
$\lambda=a\rho^2$ and $H_j$ the product of the singular values
of $D$ in increasing order after skipping the first $j$, counted
once per skew pair. Use the positive leading unit $z_h=\int H_h\,d\mu_B$.
With $\chi=\pm1$, put
$$
 Z_\chi(T)=\int_T\mathbf1_{\nu=2\chi r}H_r\,d\mu_B,\qquad
 W_\chi(T)=\lambda^r Z_\chi(T)/z_h .
$$
Use precisely the selector and bilinear of Q/block (B12),
$$
 q_x=\operatorname{tr}[\Gamma(1-D)]_{xx},\quad
 \Phi=\frac{\sum_{x,y}q_xq_y-4h^2}{4(r^2-h^2)},\qquad
 J_j=\int d\psi\ e^{\psi^T CD\psi/2}\frac{(\psi^T C\psi/2)^j}{j!}.
$$
Include $x=y$. With $2s=\dim_{\mathbb C}\ker D$, on $s<r$ one
has $s=h$, $|\nu|=2h$ and $\Phi=0$. On $s>r$ both $J_r$ and
$H_r$ vanish. At $s=r$ the leading oriented insertion is $H_r$,
and $\Phi$ selects just $|\nu|=2r$. Consequently
$$
 \lambda^r\int\Phi J_r\,d\mu_B/z_h
      =W_+(\mathrm{all})+W_-(\mathrm{all}).
$$
The question here is boundedness of each nonnegative term at
fixed physical side as the cutoff is removed. This is necessary
for the first **scalar** deletion estimate. It does not exhaust
that estimate or follow as a necessary condition for all physical
sources. No compensating sign between the two index strata exists
in this selector.

## What the estimates give

* **Upper bound inside a concrete set.** Call the links allowed
  to vary a mask. In [repair](repair.md) (R1) require just one
  minimal completion of the exterior with regional energy
  $\le\eta_N=o(1)$ and local directional determinant price
  $\le N^{\theta+o(1)}$. This is a condition on the exterior.
  The protected links themselves are integrated with their true
  weight. On the fitted slope $3/\pi^2$, at $\theta=0$ the
  entire union over connected masks of up to
  $10\log N/\log\log N$ links contributes at most
  $N^{-1/100+o(1)}$ to $W_\chi$. For translated interior boxes
  with $o(\beta)$ links the bound is $N^{-94/25+o(1)}$.
  See (R2)–(R3) for both odd signs, arbitrary supported slope and
  the allowed polynomial loss. The conditional Haar volume and
  the number of placements are both paid. For an odd flip the
  kernel weight at the minimal endpoint pays the entire translation
  count.
* **Local inputs.** [Geometry](geometry.md) proves the corrected
  cubical action constant $2\pi^2/(1+5\delta)$ at chord cap
  $\delta\le0.0084$ and additivity for components sharing no
  square. [Determinant](determinant.md) compares the actual
  one-Majorana products across changing index by a weighted list of
  local inverse singular values, including the real-ray denominator
  with a kernel insertion. No uniform next eigenvalue is assumed.
  [Islands](islands.md) constructs eligible open sets in both
  directions of sign and shows the small-chord limiting action
  constant cannot increase. This gives no typicality estimate.
* **Outside the union.** Write $V=N^4$, $\ell=1+\log\beta$,
  $M=V\beta^{-3-1/100000}$. With the pressure and smooth inputs
  of [diffuse](diffuse.md), there is a tube $\mathcal T_\chi$
  around a smooth protected orbit with
  $e^{-o(M)}\le W_\chi(\mathcal T_\chi)\le W_\chi(\mathrm{all})
  \le e^{o(M)}$. By [boundary](boundary.md) (F6), it misses
  **both** unions above. A deletion of this remainder as
  $O(e^{-cM})$ for any fixed $c>0$ is impossible. For
  $\eta_N\le1/N$ the number of exposed three-faces required
  for a subvolume repair is at least $c(\beta/\ell)^{3/2}$.
  (F7) gives actual open sets with this order of boundary
  and exact kernel ranks, without a spectral price guarantee.
* **Physical measurement.** [Visibility](visibility.md) and
  (F4)–(F5) of [diffuse](diffuse.md) give a finite fixed
  dictionary of polar Weyl pairs inside one prescribed tile.
  The largest sign-corrected centered response from the tube
  has log divided by $M$ tending to zero. Even different pairs
  can have disjoint prescribed open supports. Each partner
  shares its own row's support. The separate frequency and
  localization upper bounds retain kernel data. There is no
  nonzero continuum lower bound.
* **What is missing.** On the complement of the controlled union,
  [odds](odds.md) (O1) uses a floor on the **same** spectrum.
  At $t=\lambda^{r/2}$ one needs an upper bound of order one
  on the clipped log index odds plus the integral through $t$
  of the difference of two conditional excess counts in $dy/y$.
  Sufficient separate inequalities are stated there. An
  $o(M)$ log error is much larger than this precision. The
  alternatives using prescribed physical rows in (V3)–(V4)
  also lack the required weighted kernel estimates.

## Fixed conventions

Use periodic fundamental $SU(2)$ links and one adjoint Majorana
on four equal even axes $N=32\cdot3^i$, $a^{-1}=32\cdot3^j$,
$d=aN=3^{i-j}$ fixed sufficiently large for the chosen compact
physical support. Take the cutoff limit first. Use
$\beta/\log N$ in a compact subinterval of $(0,\infty)$.
The numerical fitted exponents use the original trajectory
slope input identified in [receipt](receipt.md). No new fit
is made. Put $\rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$
and low-list height $w=a\beta^{-1/40}$.

At zero angle, with a closed binary face field $B$ of periods
$b_{ij}$, use probability product Haar $dU$ and
$$
 h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod2,\quad
 d\mu_B=\prod_p W_\beta((-1)^{B_p}U_p)\,dU,
$$
$$
 W_\beta(X)=e^{\beta\operatorname{Tr}X/2}
       \int f(Y)f(X^{-1}Y)dY,\qquad
 f(Y)=\begin{cases}e^{-1/(1-t)}&t<1,\\0&t\ge1,\end{cases}
 \qquad t=240^2(2-\operatorname{Tr}Y).
$$
Trace is fundamental. Use all components in each class, 36 even
and 28 odd classes. Link signs with a compensating coboundary
change preserve the corrected faces and the adjoint hops. Pull
back fundamental spectators. This gives no equality between
different periods or fundamental holonomies. Spin cut moves act
on fields and rows by site signs.

With four AP seams and the dimensionless mass-one Hermitian
Wilson matrix $H_W$ use
$$
 D=(1+\Gamma\operatorname{sign} H_W)/2,\quad
 C=J_{\rm spin}^{-1}\Gamma,\quad D_m=D+m(1-D),\quad
 \nu=\operatorname{Tr}\Gamma(1-D),\quad c_j=[m^j]\operatorname{Pf}(CD_m).
$$
The exponent is positive and slots are in site, spin, real
adjoint color order with $\operatorname{Pf}C=1$.
A09 gives $s\equiv\nu/2\equiv h\bmod2$. There are $6V$ skew
slots. Apart from the zero powers $m^s$ the mass polynomial
has one factor $\sigma^2+(1-\sigma^2)m^2$ per nontrivial
quartet. Thus $c_s=H_s$ and $c_h=H_h$ everywhere. At odd parity
the vacuum at zero mass vanishes identically. Work past the
positivity onset of $z_h$ from F/anchors. Integrate undivided
coefficients against $d\mu_B/z_h$. No positive sea mass enters.

Use the six corrected clover columns $Y=F_p^i/g$, $g^2=4/\beta$,
or $P=(YY^T)^{-1/2}Y$ at full rank and zero elsewhere.
The base row is $v_{x,\alpha,c}=a^2 f_\alpha(ax)h_{I,p,c}(x)$
using such a column and a physical unit $C^1$ spin profile.
With sources on the left, equation rows $F_iD_m=a^{-1/2}v_i^TD_m$
come before ordinary $\sqrt a\,v_j^T$. Keep the prescribed
$\exp(-\xi^TFD_m C^{-1}F^T\xi/2)$ and common mixed exponential
with entries $v_i^T C^{-1}v_j$. This lane tests the ordinary
factor alone. For $CD=Q_0(\bigoplus_j\sigma_j J)Q_0^T$ with
$J_{12}=1=-J_{21}$, selecting $r$ pairs $I$ contributes
$(-a)^r\det Q_0\det(T\bar Q_{0,I})\prod_{j\notin I}\sigma_j$
in source order for the base row stack $T$. Group equal heights
before taking variation. On the protected stratum all these
selected pairs must span the kernel. A matched stack of Weyl
pairs has the source-order sign $\chi^r$ as in Q/signed.
Changing to field order costs another $(-1)^r$.

## Reading the sources

A denotes `n1/research/overlap_adjoint_20261205` and F denotes
`n1/research/overlap_d11_nonexact_center_flux_20261226` at
`2132234d97c878a75827fbc268fe8642d228f42d`. P, L, W, R and Q
denote the pinned independent packets pfaffian, low_list,
positive_words, low_rank_pressure and first_quartet_integral.
See [receipt](receipt.md) for the exact interface, review and
commands. The mathematical estimates are paper proofs. To
repeat the finite proofs and exact tests offline in this
directory use `python3 -I -B -W error replay.py` with Lean
4.19.0 or 4.32.0 on `PATH` and SymPy 1.14.0.
