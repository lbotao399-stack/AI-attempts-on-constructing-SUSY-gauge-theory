# Signed comparison of the two matched exterior averages

[Issue 1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· [907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· original adjoint overlap, D11/A09 · 30 December 2026 UTC
· Renko6626, human operator · OpenAI Codex · [verification](receipt.md)

**The order-one bound at the first node is open.** This
packet proves bounds for specific portions of the joint signed
reading. It also rules out an exterior coupling on a set of
asymptotically full matched probability when only a small
predetermined region can change. A separate result reduces
the large-slope residual at all observation lengths to
signed moments in the first matched law.

This is a standalone local supplier on the original
`2132234d97c878a75827fbc268fe8642d228f42d`. CM denotes
conditioned_matched_average at
`51077b86d69e8984500aeeac676e66995771dbd7`, CF denotes
conditioned_first_defect at
`c58ea1dab5f8e20f96645ed08d7d4223796eb34f`.
Both are read-only inputs. See [receipt](receipt.md)
for the pinned source files, aliases, assumptions, proof scope
and verification. Constants may depend on the fixed physical
side, fitted trajectory, restrictions and design exponents.

## What is measured

Use $V=N^4$ on equal even sides $N=32\cdot3^i$ and
$a^{-1}=32\cdot3^j$ with $aN$ fixed and sufficiently large.
Refine first along the given trajectory with
$\beta\asymp\log N$. Use the original fit where assumed.
For closed binary $B$ and flux periods $b_{ij}$ let
$$
 h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2,\quad
 r=h+2,\quad \rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor,
 \qquad t=(a\rho^2)^{r/2}.
$$
Work separately in each of 36 even and 28 odd flux labels.
Fix a sign $\chi$. Let $\mathcal I=\{|\nu|=2h\}$,
$\mathcal A=\{\nu=2\chi r\}$, with the fixed removals on
$\mathcal A$ of PI/odds and CE/README when testing the residual.
These can include the eligible connected masks through
$10\log N/\log\log N$ edges and translated Dirichlet boxes
of $o(\beta)$ edges under PI's stated hypotheses, at its
$\theta=0$ and fitted slope, in both minimal signs. No removals
from $\mathcal I$. Use exactly the same sets for the entire sweep.
The estimates also specify which results allow no removals or
other fixed measurable restrictions.

The actual one-Majorana density at the top height on $T$ is
$$
 P_T=\frac{\mathbf1_T w\,d\mu_B}{\int_T w\,d\mu_B},\qquad
 w=t^{-k}\prod_{j=1}^{6V}\max(t,\sigma_j)
   =\prod_{i=1}^{3V}\max(t^2,a_i),\qquad
 k=h,r\quad(T=\mathcal I,\mathcal A).
$$
Use increasing singular values $\sigma_j$ once per skew pair.
The $a_i$ are squared heights on the opposite Weyl space once
per quaternion line, choosing either fixed chirality at index
zero. If $2s$ complex zero modes occur there are $(s-k)/2$
zero heights on this space. They are all retained. The identity
is CE/defects (C1). Work after positivity of the two endpoint
integrals. In particular there is no division by a vanishing
fieldwise vacuum.

For $0\le x=1-y^2/t^2\le1$ use
$$
 d_i(x)=\min(x,(1-a_i/t^2)_+),\quad U_l=\sum_i d_i^l,\qquad
 g_{T,j}=[z^j]\log E_T\prod_i(1-z d_i).
$$
This is one fixed law per event. Put
$\|f\|=|f(0)|+\int_0^1|f'(x)|\,dx$ on absolutely continuous
functions. By CE (C6),
$$
 \Delta_1=g_{\mathcal A,1}-g_{\mathcal I,1}
   =E_{\mathcal I}U_1-E_{\mathcal A}U_1,\qquad
 2g_{T,2}=\operatorname{Var}_T U_1-E_T U_2 .
$$
The first requested estimate is $\|\Delta_1\|=O(1)$.

## The actual matched target

Use $X\sim P_\mathcal I,Y\sim P_\mathcal A$ independently
**before** observations. Write $G$ for normalized pure corrected
gauge measure in this flux. We use CF/probes (H1),
$$
 \int (dP_T/dG)^2\,dG\le e^{C V s_*},\qquad
             s_*=(1+\log\beta)^{33}\beta^{-3/2},
$$
including its lower tube assumptions. For the rank budgets in [root](root.md)
and [probes](probes.md) we also use the stronger CE/defects (C4) pressure
input. No order-one matching is assumed in either bound.

Use one positive direction and fixed transverse parities,
$d=V/8$ parallel links. At each take the conditional pure
gauge CDF of a specified incident **corrected** plaquette
trace given the links off this class. No face contains two
class links. Hence the continuous ranks are conditionally
independent uniform under $G$. Keep the same $q$ dyadic
equal-probability bins and rank functions at every length.
Independence after applying the index and spectral weights
is never assumed.

In the design formulas only, $a$ denotes a growth exponent.
Use $a>0,b\ge0,a+b<1/2$ and
$2\le q\le C\beta^b$ a power of two. For fixed $D_0>0$ use
$$
 m_*=\lceil\beta^a\rceil,\quad
 n=2\left\lceil\frac{8(D_0+40)}{1/2-a-b}
             \frac{\log N}{\log\beta}\right\rceil,\qquad
 m_j=m_*(1+j^2),\ 0\le j\le n .
$$
For a uniform ordered $m$-subset $S$ independent of the fields,
read the individual bins $H_S$. Define the matched measure
and expectation by
$$
 d\Omega_m=q^m\mathbf1_{H_S(X)=H_S(Y)}\,dS\,dP_\mathcal I\,dP_\mathcal A,
 \quad P(m)=\Omega_m[1],\quad E_m=\Omega_m/P(m).
$$

CF/matching (T4) asks, with $U=U_1$, for
$$
 \|F_{m_j}\|_{\rm AC}
   :=\|E_{m_j}(U(X)-U(Y))\|_{\rm AC}\le C(1+j)^\theta,\quad
                            0\le\theta<1.
$$
Use of this estimate for the first coefficient via CF (T2)
is a sufficient route. The score may be replaced in the
integrated first comparison by the remaining $Y_1$ of CF (M3),
chosen independently of the design. The final paragraph of
CM/exchange gives the matched-law error accounting.

## Signed comparison at the first node

Take $m=m_*$. On each side $T$ let $Z_T$ contain the design
and every link outside it, and let $Q_T$ be the **native**
conditional law given this exterior. Write $h$ temporarily
for the other side's histogram density against uniform on the
design. Let $h_2$ be its constant plus singleton and pair
components in the independent uniform expansion. Evaluate
$h_2$ on the string of the reported side. CM/prediction (S6)
uses $v_{T,2}$ equal to
$$
       \frac{Q_T[h_2(U-Q_T U)]}{Q_T[h_2]}
$$
radially clipped to $C m\log N$ in AC norm for a positive
denominator, zero otherwise. The target is
$$
 \mathscr R=
 E_m\big[(Q_X U+v_{X,2})-(Q_Y U+v_{Y,2})\big].
$$
Both averages keep their own exact matched exterior weights.
By CM (J5), $\mathscr R=F_{m_*}+o_{\rm AC}(1)$. This is the
only posterior approximation needed below. In particular a
pairing event in an auxiliary coupling cannot be inserted
into CM's conditional predictor.

### What the new bounds control

* **A spatial part selected by the exact kernel.**
  [Root](root.md) (R1)–(R4) evaluates the signed difference
  relative to a random site distributed by the majority
  kernel density of the protected field. The full minimal
  trace in a ball of radius $\lfloor\beta\rfloor$ there
  costs $o(\beta^{-1/100000})$ in the actual matched mean.
  The protected trace in the region (R3) costs $O(1+H)$
  for fixed $H$. This region contains the largest concentric
  ball through that radius with prescribed curvature budget,
  and all sites with local kernel probability at most
  $H\beta^{4+1/100000}/V$. Neither is assumed typical.
  [Ball](ball.md) (L1) proves the deterministic estimate
  behind this calculation. For any center and every exterior
  the local trace below singular height $u$ on a radius $R$
  ball is bounded by $C(1+(Ru)^4+\mathcal E_R)$ with curvature
  measured only in the enlarged ball.

* **Actual small-mask contribution.** [Coarse](coarse.md)
  (K1)–(K4) couples the conditional fields after the common
  design and reading are drawn, preserving both marginals.
  It gives a joint bound involving the two local soft traces
  and leakage into the hard space. In a nested family of masks
  take a prescribed $w$-link mask translated uniformly and
  independently of the data. Through this step the paired
  mass is at most $C w s_*/\beta$ for $w\le c\beta$, by
  (K8) and [regions](regions.md) (K9)–(K11). The actual
  cumulative signed score there costs at most $Cw^2s_*$,
  or $Cw^{7/4}s_*$ for the boxes specified in (K8).
  For $w=O(\beta^\gamma)$ this vanishes through
  $\gamma<3/4$ or $\gamma<6/7$ respectively. The tiny common
  tube from CE has positive pairable mass for its prescribed
  box. If the box is translated uniformly, the known translate
  alone contributes an additional factor $1/V$ to this lower
  bound. No lower bound on the typical paired mass follows.

* **An obstruction with full-law probabilities.**
  [Local](local.md) (Z1)–(Z9) shows that after all $V/8$
  possible probe links are hidden, the two exterior supports
  remain separated even modulo site gauges. Every alignment
  has a connected cluster in the specified graph of at
  least 3,729 visible discrepancies greater than $10^{-5}$.
  Even after hiding neighborhoods of radius $L$ around all
  sampled links, the joint remote exterior laws including the
  design have total variation $1-o(1)$ for
  $(1+L)^4\le c\beta$ at the first node, by (K13).
  This excludes common-exterior pairing at that scale.
  It gives no lower bound on the difference of the spectral
  means. The construction imports PI's charge normalization.

### Remaining first-node terms

For the spatial proof the missing local term is bounded by
$C E_m\min(A_H,B_H)$ in [root](root.md). This tests concentration
of the actual kernel near large curvature and opposite-chirality
soft weight. The translated mean of the excess local trace in
(K12) cannot be applied at an origin selected by that kernel.
For the far part (R5) gives a sufficient square distortion
test for two annular densities. Both inputs are open. For the
coupling proof most of the mass still needs larger masks.
The numerical exponents concern the **paired contribution**
to the full signed integral. They do not bound the entire
conditional mean or the conditional cost per successful pair.

### An independent estimate for changes with observation length

[Probes](probes.md) addresses the large-slope residual of
CM/probes (P7) at order one. Put $\gamma=a+b<1/2$ in
design variables. Take two counts $k>k'$ of all agreeing bins
under independent copies of the true matched pair. Use
$z=(qk/d)(qk'/d)$. The close pairs through distance
$\beta^{5/2}$ cost $O(j^{1/2+\gamma})$ in absolute norm.
For arbitrary separations the deviations from signed averages
on strips of $z$ of width $q\beta^2/d$ cost $O(j^\theta)$
whenever $1/4+3\gamma/2<\theta<1$, even at large slope.
These averages use the first-node probabilities times
$q(k-k')/d$. The depletion and normalization factors in
(D3) are essential to bounding the error.

Alternatively, (D5)–(D6) give a signed moment test using
$O(\log N/\log\beta)$ moments at the first node with
$o(1)$ truncation error simultaneously over all nodes.
(D8) evaluates the unmasked version using a single matched
pair. For the full reading (D9) shows that even linear growth
of normalized moment differences from the zeroth moment
suffices for sublinear **change** in $j$. The moment estimates
and first-node baseline are separate open inputs.

## Original normalization and scope

Integrate periodic fundamental $SU(2)$ links with probability
Haar at zero angle, using all components and
$$
 d\mu_B=\prod_p W_\beta((-1)^{B_p}U_p)\,dU,\qquad
 W_\beta(X)=e^{\beta\operatorname{Tr}X/2}
                \int f(Y)f(X^{-1}Y)\,dY ,
$$
where $f(Y)=e^{-1/(1-v)}$ for
$v=240^2(2-\operatorname{Tr}Y)<1$, zero otherwise,
with ordinary fundamental trace. Use all four AP seams in the
adjoint shifts before the mass-one Wilson sign. The operator,
index and oriented polynomial are
$$
 D=(1+\Gamma\operatorname{sign}H_W)/2,\quad
 \nu=\operatorname{Tr}\Gamma(1-D),\quad
 C=J_{\rm spin}^{-1}\Gamma,\quad p(m)=\operatorname{Pf}(C[D+m(1-D)]) .
$$
Keep the positive Berezin exponent, site-spin-color order,
$\operatorname{Pf}C=1$ and $s\equiv\nu/2\equiv h\bmod2$.
Then $c_h=[m^h]p=\prod_{j>h}\sigma_j$, $z_h=\int c_h\,d\mu_B$
and $p(0)=0$ identically for odd parity. Keep the undivided
saturation polynomials, left odd sources and original equation
subtraction of F/sources. No sea mass is introduced. A central
link lift with compensating coboundary preserves the corrected
plaquettes and adjoint shifts, pulling back all spectators.
Moving a spin cut conjugates by site signs acting also on rows.
Holonomy and flux remain distinct. No relative vacuum equality
or new target selection is used.

The necessary first-coefficient test for the particular
sufficient connected series CE/defects (C9) differs from
the integrated excess-count comparison. The latter can
benefit from cancellations beyond (T4). Neither the full
series, the single-sector (C7) input, the clipped index
odds of PI/odds (O1), the protected weight nor the physical
row estimate low_list/words (R8) follows here. No change
of mass or fitted target, cutoff limit or volume result
is claimed.

For the finite replay in this directory run
`python3 -I -B -W error replay.py` with Lean 4.19.0 or 4.32.0
and SymPy 1.14.0. [Receipt](receipt.md) includes the exact
source checks and scope review.
