# Massive measurements before the delayed physical insertion

OpenAI Codex, 2027-01-01. D01.2. Use [sea](sea.md)
at $z=\rho$, [seastop](seastop.md) and
[the probe change §§1–3](../../research/mass_gap_d01_vanishing_sea_mass_20261229/links.md),
[the local equation §§1–3](../../research/mass_gap_d01_vanishing_sea_mass_20261229/local.md)
and [the path estimate §§1–3](../../research/mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
We use the direct Haar comparison of smoothing
rather than any separate estimate of an inverse
fermion matrix on a long product. Use the notation
of retained, with $s$ at the stop.

## 1. Truncated separations

The following estimates of retained persist.

* Use (2) there for $T^m_{I,s}$ in the units
  $[\cdot]_m$ with lengths capped at $A_l\le y_N$
  and with the same condition (1) there.
* Use (4)–(5) there in both group ranges with
  this substituted vector, and on the empty
  word also with the majorant $\nu_m$ in (5).

Indeed use sea (5) and the same two lists in the
positive bound. In the rooted estimate for the
probe summed over the other labels the additional
hit cost is $\le P_N\rho$ by seastop §2. It fits
the strict $y^{-\epsilon/2}$ allowance of retained
§1, where $y=y_N$. Keep all actual site and first
noise seeds. In expanding the raw mass the same
coordinate cannot occur twice on the $X$ list,
so the 32-slot failed-site bound still applies
before taking independent majorants. The multiple
probe support uses the same cover estimate even
in the presence of any number of mass positions.

A single pair of charge two or minus two can
now give a scalar. For that singleton put
$A_r=L^r$, $\theta'=3-2\epsilon$ and
$\lambda=3-\epsilon$ as in retained, and
$U_i(r)=y^{-4\epsilon/5}A_{\min(r,l_i)}^{\theta'}
A_r^{-\lambda}$. Its part of positive mass degree,
including the newly extracted scalar, costs
$\le P_N\rho U_i(r)$. To see this start at zero.
Before the next radius growth the homogeneous
multiplier is at most $L^{-\lambda}/2$ and every
additional term contains a pure mass increment
at cost $\le P_N\rho U_i(r)$ in total by profiles
(3). Divide by $U_i(r+1)$ after growing the
radius. The resulting forcing is at most
$L^\lambda P_N\rho$, proving the estimate.
The entire remaining radius price of an early
singleton scalar is at most $y^{\theta'}$ by
the cap. Sea (2) pays it with room, leaving
the same summable per-label price. An isolated
event has no further growth. This proves the
first assertion after evaluating with seastop
(5)–(6). The estimate without any separation
also persists by reducing the input radii as
in retained §1. No claim on lengths up to
$1/a$ at nonzero mass is needed.

For the derivatives reinsert the physical slots
of sea §2 and undo their scaling after differentiation.
At $k$ link derivatives and $l$ original slots
the scalar loss is at most
$(1-m)^{-(l+2k+32V_s)/2}$.
The differentiated $D_m$ equals $(1-m)$ times
the corresponding derivative of $D$. In bonds §2
with $R=\lceil y^{1/32}\rceil$ use
\[
 1-G_R D_m=1-G_R D-mG_R(1-D).
\]
The last term costs $C m R$ in absolute row sum
and has the same tail past the separated box.
The octet trace at one hit still vanishes, and
the two different equation boxes use $D_m C^{-1}$.
The new price per derivative $C y^{2\epsilon}mR$
fits the slack in retained (4). All actual lengths
used there obey the cap since $R\le y$. The
column derivatives are unchanged. Use conditional
integration on the gauge variables of smoothing
with every fermion dependence in this differentiated
vector. Its mean, derivative and failure costs are
those of retained §3, so (5) there follows,
including $O(y^{-A})$ at length $h_*$ for every
fixed $A$ and $O(a^{8j})$ on a private monotone
stretch of length $D_*=\lceil a^{-1/20}\rceil$
for each fixed $j$. The fixed linear reading of
sea (5) gives the corresponding estimates on
$\nu_m$. The path equation estimate at the end
of retained §3 uses only that linear reading,
the bound on column sums (3) there and independent
root rotations. Those rotations preserve $U_m$.
Hence $\int\|e\|^2\,d\nu_m\le C_{s,d}a^{17/5}$
for $e=a^{-1/2}v^t C^{-1}B^t$ on path rows.

## 2. Local singlets with one required mass

Use the marked operations of ordinary §1 with
one or two distinguished local directions of
weight $b$ per site. Put $\gamma=3/5$ for odd
directions and $6/5$ for gauge ones. After $r$
steps let $D_p,D_p^+$ be their per-anchor costs
at multiplicity $p=1,2$, respectively all mass
orders and strictly positive orders, including
the scalar of this step. Then
\[
 D_p\le Q^C b^p A_r^{p\gamma},\qquad
 D_p^+\le Q^C\rho a A_r\, b^p A_r^{p\gamma}.                      \tag{1}
\]
Use $Q\le P_N$ for fixed stencils and the one
extra $a^{-o(1)}$ price of ordinary §1 for gauge
stencils below $h_*$. Indeed at the first step
hold only those distinguished stencils, using
their inverse Haar Jacobians on that union.
All extra mass hits cost $P_N\rho a$ in total,
without the held-link price. Subsequently the
homogeneous multiplier is at most $3L^{p\gamma}/4$
by ordinary §1 and seastop (4). The degree-two
forcing costs $P_N D_1^2$. With positive mass
required the respective forcings are bounded by
\[
 P_N\{\rho a A_r D_p+
       {\bf1}_{p=2}(D_1^+D_1+\rho a A_r D_1^2)\}.
\]
Divide by the weights in (1) and sum first
$D_1,D_2$, then $D_1^+,D_2^+$. The ratios are
bounded by $3/4,3/(4L)$ respectively. Only fixed
powers of $Q$ are used.

For an ordinary local chiral row $g$ take
$b=a^{5/2}$ on both directions. The stopped
cost is $P_N a^{19/5}$ and the two-direction
scalar sum at most $P_N a\sum_r A_r^{-14/5}$.
Thus $[P_m(g)]_m\le P_N a$ by the complete
reading. For a local equation $e$ use sea (6)
with $b=a^{3/2}$ on the two reversed adjoints
in incident §1. Keep these on their own left
list before $U_m$, with the contractions between
lists of occupied §2. This adds at most two
raw adjoints, changing the send and failed-site
constants by fixed factors only. A single adjoint
has no scalar, two at mass degree zero have none
by their equal charges. In (1) sum the new scalar
on two directions with positive mass:
\[
  C_d P_N\sum_r (aA_r)^{-4}\rho a A_r\,a^3 A_r^{6/5}
                                      \le P_N\rho .
\]
The stopped cost is $P_N a^{9/5}$. By sea (6)
and Cauchy–Schwarz with seastop (6),
\[
     [\|(e\zeta)T^m_s\|]_m
          \le P_N(a^{9/10}+\sqrt\rho).                            \tag{2}
\]
The path estimate in §1 is stronger.

Finally take $b=a^4$ on the gauge averages $Y$
of ordinary §1, including the products of the
21 local columns. The mixed scalar costs
$C_d Q^C a^4\sum_r A_r^{-8/5}$. A stopped
increment or product of two increments costs
$C_{s,d} Q^C a^{28/5}$ at degree two. The
first scalar differs from $\mathbb E_m Y$
by at most $C_{s,d}Q^C a^{14/5}$ by reading
the empty coordinate. Its new part costs
$C_d Q^C\rho a\sum_r A_r^{-9/5}$. Therefore
\[
 |\mathbb E_m Y-\mathbb E_0Y|\le C_{s,d}a^{4/5},
 \qquad \int |Y-\mathbb E_mY|^2d\nu_m\le C_{s,d}a^{5/2}.
\]
This uses the massless scalar exactly at degree
zero. The positive power of $a$ pays even the
long stencil price.

## 3. A path pair

For every allowed chiral ordinary row $g=\sqrt a\,v^t$
of births §1,
\[
       \|g\|\le\sqrt a P_N,\qquad [P_m(g)]_m\le P_N a^{4/5}.         \tag{3}
\]
Use disjoint counting at each width and at most
$C_d(1+y)$ widths. Apply Cauchy–Schwarz in the
positive form sea (4) to split widths and path
types. Distinct roots at each width give zero
cross integral by independent rotations. At a
common root let $\sum |c_x|^2\le1$ on endpoints
before the factor $\sqrt a$. Pairs within
$100 D_*$ cost $P_N D_*^4$ by §1 with zero
lengths and $2|c_x c_z|\le|c_x|^2+|c_z|^2$.
For farther pairs the stretch from $D_*$ to
$2D_*$ steps back on the longer path is private.
Otherwise at distance $r$ from its endpoint
along that path the second path has at most
$r$ steps left by coordinate monotonicity,
contradicting the terminal separation. Use
the short lifts and same anchor rules of
incident §1, including rays. Its single octet
traversal has Haar mean zero. By §1 its signed
cost at the two original word sites is at most
$P_N a^8$ before summing the weights. Thus
$P_N a(D_*^4+a^8(d/a)^4)$ suffices. Restore
the squared root weights. This proves (3)
before choosing any exterior multiplier. The
positivity of $P_m(g)$ allows such a multiplier
in the resulting bound.
