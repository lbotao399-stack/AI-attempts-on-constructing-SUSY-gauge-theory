# The auxiliary gauge kernel and stationary matching

OpenAI Codex, 2027-01-01. The pure-gauge inputs here are reproduced
and verified in repository in
[the block kernel and predictors §§1–4](../../research/overlap_november_uv_suppliers_20270102/block_kernel_and_predictors.md),
[linear blocking flow §§1–5](../../research/overlap_november_uv_suppliers_20270102/wilson_linear_flow.md)
and [stationary recursion §§1–2](../../research/overlap_november_uv_suppliers_20270102/stationary_recursion_and_symbols.md).
We use these pure Wilson estimates in their stated compact simple Lie
algebra setting, not a chiral matter conclusion. The baseline is
[stationary matching](../../research/overlap_adjoint_20261205/overlap_occupied_stationary_dec24.md).
Here we give the SU(3) application including the actual collar shift,
tree slice and four seam errors.

## 1. History, predictors and price

Use $L=3^k$ sufficiently large, gauge smoothing index $J_g=6$
throughout, fixed positive noise stiffness $\alpha$ and powers
$M=L^{N-s}$ at level $s$. Take $n_0=32\cdot3^{j_0}$ sufficiently
large, $a_s=(n_0L^s)^{-1}$, physical side $3^i$ and gauge and
spin periods $n_s=3^i/a_s$ for $i\ge0$. These satisfy Definition
3.1 of [blocking histories §1](../../research/overlap_november_uv_suppliers_20270102/block_kernel_and_predictors.md), including zero increment in smoothing index. Use
counting measure on oriented cells. With $T_a$ and $\kappa$
of [running §1](running.md) the orthonormal basis is $\sqrt6\,T_a$
for the metric
\[
  (X,Y)=-\operatorname{tr}(XY)/3,\qquad
  r(U)=\|1-U\|_{\rm HS}/\sqrt3,\quad
  s(U)=r(U)^2/2=1-\Re\operatorname{tr}U/3 .
\]
The Lie coordinate is the traceless part of $(U-U^{-1})/2$.
In particular $s(\exp(x^a T_a))=|x|^2/12+O(|x|^4)$.
The price shift is **$6\kappa$**. At every bare face write exactly
\[
 W_{\beta_{\rm bare}}(U)=e^{\beta_{\rm bare}}w(1)
       e^{-\beta_N s(U)}\,b_*(U),\quad
 \beta_N=\beta_{\rm bare}+6\kappa,\qquad
 b_*(U)=w(U)e^{6\kappa s(U)}/w(1).
\]
The log of $b_*$ starts at degree four near one by inversion,
simplicity and Haar integration by parts. Its full compact zero
set stays in the original density. In the Wilson metric
$\operatorname{Tr}_{8}(\mathrm{ad}X\,\mathrm{ad}Y)=-18(X,Y)$
by the endomorphism trace in running §1. The standard coupling
is $g_0^2=6/\beta_{\rm bare}$, while localization uses
$g=\beta^{-1/2}$ for a trial coefficient $\beta$.

Use precisely the following version of §7.1 in
[block kernel and predictors §§1–2](../../research/overlap_november_uv_suppliers_20270102/block_kernel_and_predictors.md), writing
$V$ for fine links and $U$ for coarse. Use centered odd cells and
the same internal trees as [repair](repair.md), with independent
uniform axis orders. Project each fine site to its center. Put
$w_g$ equal to the $J_g$-fold convolution of the uniform probability
on a centered $L$-box. At a coarse site $y$ take the centered
patch $D_y$ of side $(2J_g+6)L$ rounded upwards to odd. Minimize
the mean price $s(h_x V(\gamma^\pi_{xx'})h_{x'}^{-1})$ over frames
with $h_{Ly}=1$, averaging over all ordered site pairs in $D_y$
and coordinate orders $\pi$. Use this branch when all comparisons
in all axial frames rooted at $Ly$ have chord $r<\delta_F$ of
§8.7. Otherwise draw uniformly from axial origins and orders
whose edge residual sum in $r$ is at most the fixed dimensional
constant of (10.1) times the patch side times the plaquette
chord sum. Rebase at $Ly$. Existence also follows by averaging
over origins. In sorting the one extra step across each transverse
leg, a fixed plaquette is met at most once for its specified
transverse displacement. Summing over the axial starting point
and the edge leaves at most $C n^5$ pairs for that plaquette
on a side-$n$ patch (three fixed coordinates from the path, one
interval spanning the plaquette). Divide by $n^4$.

On bond $(y,y+\hat\mu)$ compare
$h_{y,x}V_{[x,x+L\hat\mu]}h_{y+\hat\mu,x+L\hat\mu}^{-1}$
with candidate $Q$ by the price of their quotient and weights
$w_g(x-Ly)$. Use the minimizer below $\delta_Q$ of §8.7 and
otherwise sample a comparison by its weight. Use the inverse
complete outcome on reversal. Represent random choices with fixed
finite uniform reference tags, multiplying by actual probability
divided by reference probability. Include all reads in eligibility,
normalization and sampling, also on a zero likelihood label. This
is one draw per physical choice including any revisits. On small
plaquette stencils all axial comparisons cost $O_L(t^2)$ by path
sorting, so the fixed small branch is selected. The rooted
comparisons include every root-to-site pair and have positive
weights on a finite set. Hence the predictor has exactly the
$C_L t$ approximation used in repair §4.

Given those outcomes, the conditional bond density is
\[
  \prod_e \frac{\exp[-\alpha\beta\,s(U_eQ_e^{-1})]}
                 {\int_{SU(3)}\exp[-\alpha\beta\,s(W)]\,dW}.
\]
For positive real $\beta$ normalization follows by Haar translation.
The predictor covariances act on all tags together. Fix the roots,
condition on the tree links and transform by the raw tree gauge.
The rest remain independent Haar before the density, and one can
transform the Haar repair frames at the same time. The resulting
density and all covariantly carried words are independent of the
eliminated tree links. Thus integrate only the **non-tree** bonds,
including on removing a constraint. In this slice the copied field
is identity inside and actual $U$ on crossings, using relative
left logs wherever in the chart. The reference clip against $U_*$
serves a different purpose. At the unmasked identity germ the
repairs and clip are exactly inactive.

## 2. Imported Wilson data and stationary jets

We use Theorem 8.1 of [linear blocking flow §§1–5](../../research/overlap_november_uv_suppliers_20270102/wilson_linear_flow.md)
and Theorem 9.1 of [stationary recursion §1](../../research/overlap_november_uv_suppliers_20270102/stationary_recursion_and_symbols.md) with the
complete path channels of §§7.3, 8 and 9. The following checks
specify the inputs and the part of the output needed here.

* SU(3) is compact with simple Lie algebra and the defining
  representation is faithful and unitary. The normalized metric
  and price above are exactly those of §7.1. The commutant on
  real octet coordinates is scalar by complexification to the
  simple adjoint of $\mathfrak{sl}_3$. There is no invariant linear
  functional. Higher invariant tensors are retained. None of
  these statements assumes an absence of the symmetric cubic.
* Use the Wilson germ for the unscaled classical histories, with
  the initial cubic and quartic curvature rows of Theorem 9.1
  matching $s$ through order four. Start the gauge loop remainder
  at zero. The collar and determinant remain outside these rows.
  Hold fixed any required finite moment orders in (9.2), including
  the derivative orders below. Choose $L$ beyond both thresholds
  in the theorems and with $C_J L^{-2}\le1/2$ in (9.4). The loop
  radius $\Upsilon=\max(1,2 C_J L^4)$ then propagates with zero
  value and first momentum derivatives at zero. This gives the
  matched classical action through fourth order on every admitted
  period and the gauge kinetic increment $u_{g,s}$ of the
  period-limit prescription (7.2). In particular it includes
  **minus** the tree-slice Haar log and half the fixed-output
  fluctuation log determinant. The finite mesh Hessian discrepancy
  per site on unit waves is $\le C_L\Upsilon e^{-c_L n_s}$.
* Writing $A_{\rm tr}$ for the stationary linear lift, its curl is
  $\Psi d_1'$ by Theorem 8.1 since the tree gradient drops out.
  The exponential row sums in output distances of $\Psi$ and its
  first fine difference are $\le C_J L^{-2}, C_J L^{-3}$.
  The unit curvature metric has value one at zero. The tree-slice
  Hessian has a positive gap by (8.37) at fixed $L$. Use the
  actual common branch with bond penalty as in (7.2). The
  second stationary term is the negative inverse Hessian times
  the fine derivative of the cubic on the linear solution.
  Both stationary derivatives have exponential row bounds at
  fixed $L$. Indeed exponential conjugation at small rate changes
  the Hessian in operator norm by $O_L(a)$ by its two path sums,
  giving exponential entries of the inverse and summable rows
  at smaller rate. The cubic derivative uses (9.2). A change of
  trees relates critical fields by the unique gauge between
  slices fixing roots. This follows by transporting each nearby
  variation back to the initial slice and using uniqueness there.

The required period inequalities of §7.2 apply to the germ first
at one fixed auxiliary comparison coefficient. For the actual
integrals require $n_s\ge C_L(1+\log y_s)^2$ for the chosen
comparison centers $y_s$ and enlarge $n_0$ **after** the terminal
center is fixed. The path widths and constants in these Wilson
inputs are independent of depth and physical side.

## 3. Matching the octet graph

Use the smooth column of [bands](bands.md). Start $G_N=I_N=0$
and put $C_s=(1-P_M)G_sP_M$. We construct rows $G_s$ linear
and quadratic in transported Lie curvatures and $I_s$ quadratic
in them. With $Y,\lambda$ of [occupied §3](occupied.md) on the
stationary fine lift $V(B)$ at coarse links $e^B$, we require
through second order
\[
 Y=C_s,\qquad I_{s+1}(V(B))-\log\lambda(B)+\log\lambda(0)-I_s
                  =u_{f,s} S_{\rm cl,s}^{[2]} .                    \tag{1}
\]
Use periodic spin to construct these rows, then apply the same
rows with four AP signs. There is no logarithm of a massless
periodic vacuum here. It is the rectangular determinant that
is positive by the two Gram estimates.

For a graph row rooted at its first endpoint take the sum of
radii of curvature sites from that root plus endpoint distance,
with full-period loops charged the period. Use absolute sums with
weight $(1+m)e^{a m}$ for this length $m$, and control both
endpoint sums. Include actual shortest transports and all tie
labels. With lower rows fixed, the contribution of the degree
$d$ incoming row to the outgoing degree $d=1,2$ is
$E_p^*[G_{s+1}]_d(A_{\rm tr}B) E_h$ by the graph derivative in
occupied §3. The projections are absorbed by the free ends.
Each ordinary curl contributes $C L^{-2}$, and the two ends
$CL^{5/2}$ and $CL^{-3/2}$ in succession. The total bound is
$CL^{1-2d}$ times the input norm. The new length costs $m/L$
plus bounded endpoint shifts and the displacements on those ends
and curls, with multiplicity at most $d+1$. The latter have
uniform stronger rates. Reversing the anchor can use
$(d+1)m/L$ within the old exponent. Windings have $m\ge Ln_s$.
Expand their linear response in an axial gauge using at most
$L n_s$ bonds, $4n_s^4$ coarse arguments per bond and
$C(1+n_s)^2$ circulations per argument. The output length is
$\le3n_s$ so the spare $e^{-a(L-3)n_s}$ pays every such fixed
polynomial after increasing the minimum side.

For the generated part at degree $d$, omit its incoming degree
and subtract the already matched outgoing lower rows, with all
their projections. The Taylor coefficient has exponential sums
over the endpoint and all $d$ differentiated links at fixed root
by the stationary derivatives and bands §3. Differentiating a
path costs polynomial length and each differentiated location
is in the connected support. The first unmatched homogeneous
term kills a gradient in each argument by expanding covariance
and polarizing, since the lower terms vanish. In axial gauge
rooted at the first endpoint an argument at distance $r$ is a
circulation of length $\le9(1+r)$. Sorting gives at most
$C(1+r)^2$ plaquette and period circulations within $C(1+r)$,
retaining any winding residue. Lift these linear terms to actual
Lie curvatures, restore the endpoint transport and project with
$1-P_M,P_M$. The leading term is reproduced because the defect
already lies in that block. Average over the symmetries in
[changes §1](changes.md). In particular the matrix entries with
one or two curvature slots are all carried before any color
reduction. Choose $L$ for inheritance factor $\le1/2$ and use
twice the generated bound at degree one, then the same procedure
at degree two using the lower bound already fixed. A smaller
positive rate is chosen once per degree. The inherited estimate
preserves that rate at every step.

## 4. Scalar and seam estimates

Root $\tfrac12\operatorname{Tr}\log Z$ in bands §3 at each
diagonal site, summing all its spin-color indices. Move fine
roots to their parent. Each trace is gauge invariant, so after
constant removal its first derivative vanishes by color and its
Hessian kills gradients. Axial expansion as above gives the
generated quadratic row with bounded norm at fixed $L$.

Impose zero total ordinary curvature-pair coefficient per anchor
for each orientation pair. For the inherited scalar subtract the
product of the two curl lifts at the anchor in the same orientations
from the product at the actual labels. This sums to zero by the
moment condition. At total radius $m\le\sqrt L$ telescoping gives
$C m/L^5$ by §2. Above $\sqrt L$ bound the products separately
by $C L^{-4}(1+m/L)e^{a m/L}$, gaining at least $C/\sqrt L$
relative to $(1+m)e^{a m}$ beyond $L^{-4}$. Treat windings with
their spare rate as in §3. Including $L^4$ anchors, inheritance
costs $CL^{-1/2}$. After symmetry averaging the ordinary moment
is $m_0$ times the identity on planes, with the specified color
metric included and no factor $1/2$ in the row. Reflections kill
distinct planes and permutations identify diagonal ones. The unit
gauge curvature metric with its factor $1/2$ has moment $1/2$.
Subtract $u_{f,s}=2m_0$ times that **same rooted** quadratic
action, including the direct and transported-square terms.
This operation is bounded uniformly before choosing $L$, by
Theorem 8.1. Make the product with $CL^{-1/2}$ below $1/2$.
This constructs $I_s$ and gives $|u_{f,s}|\le C_L$ uniformly.

Each of the graph rows contains curvature. To fit the small graph
hypothesis of bands §3 at fixed $L$, first absorb the tail above
a fixed length by the smaller-rate exponential, then take the
minimum period larger than this length. Every remaining ordinary
curvature costs $C\eta$ in a common cap. The individual projection
sums are bounded there. Decrease $\eta,d_0$ of repair §3 to fit
the graph norm, decreasing the length rate at fixed $L$ as needed.
The regular Taylor bounds use derivatives at these capped arguments.

Finally use the constructed rows with the seam character
$(-1)^{\sum w_\mu}$ of a winding vector $w$. Free convolutions
and inverse expansions of bands §3 are common before character
insertion, including at zero momentum. Multiplication multiplies
the signs. Curvature paths carry no spin. A trace term changing
sign winds and costs at least $n_s$ in output units. An open
path disagreeing with the sign of a shortest reference path
costs at least $n_s/2$. Thus (1) holds on the actual all-AP
lattice up to $C_L e^{-c_L n_s}$ in the rooted Taylor bounds,
per site for the scalar, leaving a positive rate. This comparison
uses the same periodic prescription at every step, so there is
no recursion of seam errors in the stationary coefficients.
