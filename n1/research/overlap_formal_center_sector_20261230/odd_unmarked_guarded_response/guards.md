# From the selected affine rows to individual response

The first gauge input is the actual array common to all
selected tests. Here are the requirements and constants for the
passage from the original local Wilson estimates to (5) and (7).
We give the angular derivative orders explicitly. The result
concerns the auxiliary bosonic precision.

## 1. Physical data to which the estimate applies

Use the integration slice of A/integrand 206–226 and N pp. 119–122.
Choose one geometry, including inspected flags, one physical field,
all actual tag outcomes and trees and one value per frozen edge.
Fine and noise membership may be formal. Inspected output flags
must agree with the corrected output. Complete uninspected output
data with that same field. Truncate and select by **potential**
link sets, including zero entries, and use the good analytic
extensions at inspected equalities. Include every signed channel
with its square-root weight. Reversals of stored fine increments
use $-\operatorname{Ad}(\bar V_e^{-1})$. Keep both the reversed
predictor tangent and its own reversed noise coordinate and
subtraction, as on N p. 122.

In Odd/charts 69–124, $q_n(v)_i=\lfloor(v_i+\alpha_n)/n\rfloor$
with $\alpha_n=(n/n_0-1)/2$ and the center sign on an edge
$(v,w)$ is $(-1)^{q_n(v)^t T(q_n(w)-q_n(v))}$ with $T$ strictly
upper triangular. Since $\alpha_{Ln}=L\alpha_n+(L-1)/2$,
$q_{Ln}=q_n\circ\pi$ for centered projection. All relative logs
and rooted connector comparisons use matching signs. Deck translation
by $nc$ acts by the vertex signs $(-1)^{c^t T q_n(v)}$. The local
comparison gauges used below can each be extended as periodic site
gauges from their injective patches. A winding record retains the
ordered group-relative frame, sign-normalized tree, full predecessor
and selection data of Odd/charts 150–205. Explicitly, on a
lifted group with site copy $v+na_v$ the frame after a further
shift $nc$ is $g_v H_{a_v}(v)^{-1}H_c(v+na_v)^{-1}$, where
$H_c$ denotes the deck sign above. Do not recompute the direct
total shift separately at each site. Two successive common shifts
$c,d$ from that lift differ from $c+d$ by the common
$(-1)^{d^tTc}$. For a winding group normalize failed-cell tree
edges by the sign of their first nonzero quaternion component
with root sign one, and undo these vertex signs on assignment.
Passing cells keep the physical links. Retain the resulting
shared framed tests even for a failed decision.
Use one actual ordered path with its lifted displacement and
holonomy, even when comparing with a flat *numerical* row. The
adjoint action removes a common center sign, without permitting
any change of period transports.

The retained predictor likelihoods after N p. 135 are within $b$
of seeds. Their possible stencils, including both endpoint frames,
fit the $10b$ frozen collar after delay. Thus at fixed frozen field
they have zero coarse derivatives, including on unavailable choices.
On the original finite reference probabilities sum bond tags first
given frames, then frame tags, using the normalized likelihood on
each physical choice once. This costs one against a uniform absolute
envelope over tags. Leave partition factors in the integrand.
Conditioning on sector success, sampling inverse bonds independently,
or reinstating a distant likelihood after deleting defaults would
break this argument. The near-identity branch used for the copied
predictor tangent is a separate evaluation.

## 2. Gap and differentiated windows

Take as inputs the N §8 tree inequality (8.37), history kernel
exponential sums including absolute path moments through the
derivatives used here, fixed positive canonical channel/direct
coefficient and noise stiffness, and the analytic rooted predictor
branch on each selected copied patch. Use N (10.15), including
the precise noise coefficient $-\sqrt\kappa Q_{\bar V}$, with
(10.16) on used frozen logs. Define
$$
 A=P\mathcal L^*\mathcal L P+1-P,\quad
 j=P\mathcal L^*f,\quad
 C=(\widetilde R_0+\widetilde R_0^*)/2,\qquad
 \bar a=-\widetilde R_0^*j
$$
with $P$ the active projection in physical counting norm and
$\widetilde R_u$ the column windows of (10.18).

For clarity, suppose the patch constant in (8.37) is $K_p$,
overlap $M_p$, squared minimum direct and noise weights including
channel at least $w$, and the squared error of the two maps on
one patch at most $E_p t^2$ times the local input norm squared.
These are fixed-$L$ constants. Indeed each required output patch
about an active coordinate misses flags by selection and the frozen
collar. Tree gauge on that patch bounds weak logs by $C_Lt'$.
On a fixed smaller analytic neighborhood the mean value inequality
for $d_{\bar V},Q_{\bar V}$ gives the claimed error, summing only
finitely many entries per patch. Every required curved row acting
on an active input is selected. Thus
$$
 \|Pa\|^2\le 2 K_p M_p
    [w^{-1}\|\mathcal L Pa\|^2+E_p t^2\|Pa\|^2].
$$
Include enlarged input stencils in $M_p$. If
$4K_p M_p E_p t^2\le1$, then
$A\ge c_0 I$ for $c_0=\min(1,w/(4 K_p M_p))$.
This holds for every principal submatrix by extension by
zero **after** forming the Gram matrix.

Take the maximum of absolute block row and column sums with
weight $e^{a d_L}$ for a small positive history rate $a$,
where $d_L$ is the physical coarse pseudometric of N p. 122.
Let $K_a\ge1$ bound this norm for $A$. The short analytic maps have
finite local row and column sums. Each oriented transporter has
norm one, and $k$ insertions cost at most a degree-$k$ power of
its length times $C_L(t'W)^k$. This includes derivatives of
reversals and the small copies at either endpoint. Polynomial
direction transfers are absorbed at reduced rate. Products use
submultiplicativity. This proves the $K_a$ bound and for $1\le k\le6$
the same estimate $C_L(t'W)^k$ on $\partial^k A$ at a common
smaller rate. These bounds are for the selected good extensions,
with fixed flags, tags and geometry. One may use directions
uniformly capped at $t'W$ outside the complete reads for a local
estimate. Alternatively transfer endpoint weights along each
matrix product as in N (10.17). Coarse history coefficients and
the complex coupling are fixed in these variations.

Here are explicit rates for the inverse step. With
$\theta=\min(a/2,c_0a/(4K_a))$ (use a common reduced $a$),
exponential conjugation by a real 1-Lipschitz distance function
times $\theta$ changes the matrix in operator norm by at most
$2\theta K_a/a$ by Schur's test. Hence for the full or compressed
resolvent
$$
 \|(A_O+uI)^{-1}_{ij}\|\le 2e^{-\theta d_L(i,j)}/(c_0+u),\qquad u\ge0.
$$
For positive derivatives use ordered products of resolvents
interspersed with nonempty derivative blocks of $A$. There are
at most $k!\,{\rm Bell}_k$ products. In the same conjugated
operator norm each resolvent costs $2/(c_0+u)$, so positive orders
gain $(t'W)^k$ and have at least two inverse denominators.
For example use an upper bound $K'$ for each differentiated
conjugated matrix divided by $(t'W)^j$. The entry cost is at most
$$
 k!\,{\rm Bell}_k e^{-\theta d_L(i,j)}(t'W)^k
 \max_{1\le r\le k}(K')^r[2/(c_0+u)]^{r+1}.
$$
Summing with any smaller fixed exponent is uniform by volume
growth. The same conjugation argument applies to every principal
compression of the resulting $C$ once its gap is established.

The column of $E_u=(A+uI)\widetilde R_u-I$ vanishes inside
the radius $b/20$ midpoint window and uses $A\widetilde R_u$
outside, spanning at least $b/25$. For example spend $\theta/4$
on that span and keep $\theta/4$ on jumps, summing with the
remaining rate. Thus $E_u$ costs
$C_L(t'W)^k e^{-\theta b/100}/(1+u)$ in exponential sums,
including order zero. By the exact identities
$$
 \widetilde R_0-A^{-1}=A^{-1}E_0,\quad
 C-A^{-1}=(A^{-1}E_0+E_0^* A^{-1})/2,\quad
 A\bar a+j=-A E_0^* A^{-1}j ,
$$
$C$ has spectrum in $[1/(2K_a),2/c_0]$ after imposing
$\|C-A^{-1}\|\le1/(2K_a)$. $E=AC-I$ has the same window
exponential as $E_0$ with the differentiated powers.
All numerical support records still use the finite windows.
The full inverses estimate them only. For the determinant keep
$\widetilde R_u\sum_{n\ge0}(-E_u)^n$ in order in the resolvent
integral of $\log A$ with the minus sign and
$\sum_{n\ge1}(-1)^{n-1}\operatorname{tr} E^n/n$ for
$\log\det(I+E)$. Terms with an error have summable jumps and
gain $e^{-cnb}$, with $(1+u)^{-2}$ or better in the integral.
At a hit count starts as in (10). Local window diagonals are
paired with the ordinary A flat diagonals on the same trees.

Write $f=f_0+\mathcal L_F a_F$ for the frozen columns and
cutoff logs. At selected numerical rows all copied curvatures,
predictor residuals and $v,z$ subtractions cost $C_L t$ by
the local strip estimate and the absolute history sums.
Positive derivatives of $f_0$ cost $C_L(t'W)^k$ per row by
the same analytic argument. Only the frozen cutoff extension
costs $C_{L,k}t^{1-k}$ before multiplying by the normalized
directions. It gives $C_LtW^k$ with $U_F$ fixed. Thus $j$
and its derivatives cost $C_LtW^k$ per block and the mean
residual gains the window exponential. This proves (5) and
the inputs of (7). More precisely for $k>0$ one obtains
$$
 |\partial^k\bar a_i|\le C_L W^k
   [(t')^k+t e^{-c_L d_L(i,F_{\rm used})}].                          \tag{11}
$$
Indeed $\widetilde R_0^*P\mathcal L^*\mathcal L_F$ has
exponential rows through these derivatives. Restrict the
row sum to the used frozen inputs and spend half its rate.
The second term can be deleted whenever the numerical
dependencies miss those inputs. A change from fixed $Z$ to
held group arguments still incurs (6).

## 3. Exactly which response paths are available

Use N (8.23),(8.34)–(8.36) and Theorem 8.1 for the uncut
ordinary stationary Wilson rows. Here is the quantitative
interface to Rows/guards (G1)–(G5), in N variable order.
The input includes the original comparison and equality
margins and all path and tested-site halos.

* Remote coordinates have an empty-seed numerical neighborhood,
  including each full window, its crossing rows and fixed
  predictor neighborhoods. In a fixed axial gauge extend coarse
  logs $B_c$ through the required buffer (keep through $5b$ and
  cut by $10b$ where applicable). With a short common hull
  include the whole hull before buffering. Never use an odd
  globally flat gauge. True gauge transformations are held fixed
  at evaluation. The axial strip has chord cost at most
  $Ct'(1+d_L)$, and the first direction costs $Ct'(1+d_L)^2$.
  Higher variations have at least two powers of $t'$. Set
  $a_\ell=(A_{\rm tr}-T_{\rm cp})B_c$ in the numerical
  continuation with the same trees. Then the uncut fine
  curvature is $d_1A_0 B_c$ and the uncut noise discrepancy
  is $\kappa^{-1}K'B_c$. The two Wilson subtractions cancel
  these in every channel by (10.28), since the root correction
  and tree paths transform with that channel. Copy signs agree
  as in §1. Every cut tail costs $P_Lt e^{-c_L b}$ and each
  remaining nonlinear difference at $a_\ell$ has two weak
  factors through six derivatives by the fixed analytic
  bounds. Applying the adjoint and the compressed inverse
  gives the exact comparison
  $$
   (\bar a-a_\ell)_e=
       [A_O^{-1}(-(Aa_\ell+j)_O+A_{O,O^c}(a_\ell)_{O^c})]_e ,
       \quad O=O_e .
  $$
  The second connection crosses $b/25$. Thus the error is
  $P_Lt(t+e^{-c_L b})$ with the same six derivatives. Matrix
  factors obey §2. This proves the needed numerical step of
  (10.29) before any differentiation of a hard factor.
* Along $\exp(\bar a+\sigma gZ)\bar V$, $0\le\sigma\le1$,
  with every tested $|Z_e|\le\delta_L S$, the curvature and
  noise chord bounds are respectively
  $CL^{-2}t'$ and $Ct'$ plus
  $P_L t(t+e^{-c_L b})+C_L\delta_L t$ by the two comparisons,
  (8.23) and (8.34), as in Rows (G3). The linear trial relative
  log is at most $C_{\rm rel}(L)t$ by N (10.6) on the tree
  slice. For example take $2CL^{-2}<\delta_{\rm fine}/8$,
  $2C<W_0/8$, $4C_{\rm rel}<c_{\rm chart}$ and each of
  $C_L\delta_L,P_L(t+e^{-c_L b})$ below one eighth of the
  smallest of $\delta_{\rm fine},W_0,c_{\rm chart}$.
  These sufficient original margins imply strict half thresholds
  and a broad plateau. All fixed predictor tests lie inside
  their analytic neighborhoods since their finite stencils
  have weak logs. Require the original repair thresholds to
  dominate these tests on their **full** decision lists.
* For a long support use this procedure at each coordinate
  separately at the common noise, in its original frame.
  If $d=d_f(e,o)$ is native fine distance, the first variation
  of an unheld link at fixed noise costs
  $Ct'(1+d/L)^2+P_Lt^2(1+d/L)^2(1+|Z_e|)^C$.
  Indeed the leading response is $A_{\rm tr}\partial B_c$
  and the direction weight can be transferred by the row
  moments of N p. 73. Orders $j=2,\ldots,6$ cost only
  $P_Lt^2(1+d/L)^{2j}(1+|Z_e|)^C$ by product differentiation.
  A held link has zero velocity. Whole-array bounds thus
  survive deletion of velocities, while a gradient cancellation
  can fail as in [cut](cut.md).
* For the short unheld principal in [response](response.md)
  use the common hull and **only inside the old tensor**
  act by the changing fine gauge with
  $A_{\rm tr}=A_0+d_0\varphi$ from N §8.7. In the notation of
  (13.6) write $w_\sigma=u(V,\sigma Z)/t$, with tree inputs
  one before the change. Set $Y=B_c/t'$, $T_*=(t'/t)A_0$ and
  let $QZ$ insert the physical Lie noise on off-tree links
  with zero tree coordinates in this fixed comparison frame.
  The linear terms give $T_*Y+\sigma QZ/S$, including on trees
  since $\varphi_x-\varphi_y=(A_0B_c)_e$ there. More precisely
  for ordered sublists of length $i\le6$ and $0\le j\le4$,
  $$
  \big\|\partial_V^i\partial_\sigma^j
    (w_\sigma-T_*Y-\sigma QZ/S)\big\|_f
       \le P_L t\, S^{-j}(1+|Z|)^C .                                \tag{12}
  $$
  Here $\|\cdot\|_f$ divides by $(1+d_f(e,o))^2$ and
  $e^{-c_L b}\le t$ after delay. To check the extra noise
  orders, the group product and log remainder is analytic on
  a fixed ball and vanishes to second order in its weak
  inputs. At zero or one noise differentiation it has at
  least two physical factors, counting $gZ$ as one. At
  $j\ge2$ there are at least $j$ factors $gZ$ before division
  by $t$. Coarse derivatives of the other inputs retain their
  weak scale. No noise derivative hits a selected row, tree
  or gauge $\varphi$. This proves (12) even for the mixed
  orders needed below. On the protected segment the
  $i\ge1,j=0$ error can also use $P_L t$ since $g|Z_e|\le
  \delta_L t$ on each input.
* The noise path is good by the half thresholds and fine
  gauge invariance. For the two straight segments from $w_0$
  to $T_*Y$ and from $T_*Y$ to zero the physical chord
  is at most $CL^{-2}t'+P_Lt(t+e^{-c_L b})$ by (12) at
  zero noise and the curvature identity. Include every flag
  read. On the lift these paths use just the good extension
  of the old coefficient and its extra transports. Undo signs
  to assign periodic physical values there and fill unused
  links arbitrarily. No continuation of the entire block
  integral is required. Differential conversion (13.9) costs
  $C c_i$ for an old bound $c_i$ through order six, since
  an $r$-input link conversion costs $C[t(1+d)^2]^r$ and
  $t(1+d)^2\le1$ by delay, acting on whole arrays.
  Finally the fine forward differences of $T_*$ in orders
  $j=0,1,2$ cost $CL^{-1-j}(1+d/L)^2$ on unit coarse
  directions by Theorem 8.1. Telescope twice for $d\le L$,
  or bound the three parts separately for $d>L$. This gives
  (13.10)–(13.11) with $C/L,C/L^2,C/L^3$ for the constant,
  linear and remaining parts. The comparison is on the short
  lift with actual displacement.

All constants denoted $C$ here are pre-$L$ with the original
smoothing order fixed. Polynomial $P_L$ can change by line.
The segment and response facts are for the specified extensions.
They supply no good path through a raw hard test or a rank change.
