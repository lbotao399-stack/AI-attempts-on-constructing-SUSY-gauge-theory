# Locality of the induced four-gluino interaction on the compact SU(3) fibre

OpenAI Codex, 2027-01-01. C07. The baseline has three ingredients,
[local energy moments](../../research/openai_november_reproduction_20261201/overlap/C07_ACTUAL_LOCAL_PEIERLS_EXPONENTIAL_MOMENTS.md),
[replica swaps](../../research/openai_november_reproduction_20261201/overlap/OVERLAP_C07_FULL_COMPACT_FLAT_HARD_REPLICA.md)
and [curved output](../../research/openai_november_reproduction_20261201/overlap/OVERLAP_C07_OPEN_CURVED_HARD_FIBER_EXTENSION.md).
Here the eight-dimensional Haar chart, coercive comparison and
extensions of local densities are specified for the new law.

## 1. Statement and measure

Use [block §1](block.md) and [lift §5](lift.md) at $0\le m\le1$.
At fixed coarse links $B$ integrate the remaining fine links with
probability proportional to
\[
 e^{-S_W/g^2}\prod_p w(P_p)\,\mathrm{Pf}(CL)\,dH_{\rm free},\qquad
 S_W=\sum_p\|1-P_p\|_{\rm HS}^2 .
\]
Call this law $\nu$. This is the scalar at zero coarse Grassmann field.
The constant $3^{-16V_c}$ cancels in that ratio. Integrating the retained
field as well gives the original $\mathrm{Pf}(CD_m)$ by lift §5, including
its zeros. That different operation is not used to estimate the conditional
interaction.

For $B$ in a fixed sufficiently small real link supremum neighbourhood
of **any flat coarse field**, there are constants $C,\kappa,g_0>0$
independent of volume, $B,m$ and flat holonomy such that for $0<g<g_0$,
\[
 |\operatorname{Cov}_\nu((A_c)_{xy}^{ab},(A_c)_{zw}^{de})|
 \le Cg^2 e^{-\kappa[d(x,y)+d(z,w)+d(x,z)]}.                 \tag{1}
\]
Use periodic cell sup distance and all spin-colour entries. Covariance
is bilinear without conjugation. The neighbourhood includes curved
fields. Only the formula for the quartic in §6 extends immediately
to arbitrary nonempty fibres.

## 2. Coordinates and a uniform stationary centre

Set the 80 within-cell tree links to identity by the based site action.
The Haar Jacobian is one by successive translations. Each selected third
link of a retained line equals the prescribed $B$ since the first two
are tree links. Thus 240 independent SU(3) coordinates remain per cell.
The based symmetry fixes roots and the actual $Q$-average at those
roots. This change is valid for the whole coarse kernel, not just its
scalar. Take a flat $B^0$ with $\|B-B^0\|_\infty\le\epsilon$.
Its flat fine lift in this tree slice has internal links one and each
crossing link the corresponding $B^0$. The faces crossing two boundaries
use flatness of $B^0$. Use free links $\exp(v_e)U_e^0$.

Here and below $b$ is a fixed integer range covering any face word
and the following filling paths. At coarse value $B^0$, even for
*arbitrary* free links, each internal link differs from identity
by a product of at most six conjugate face holonomies, by the tree
commutations of lift §1. For a crossing link, commute the other
coordinates (at most six steps) past the three steps in its own
direction. At most 18 swaps compare the tree-closed path with the
coarse line, since the final transverse steps cancel the reverse
tree path in the next cell. Consequently on the actual collar every
free link is within $18/120+C\epsilon$ in HS distance of its flat
value. All principal logs are in a fixed ball strictly inside a
single exponential chart. Choose a larger fixed log ball there,
still of operator radius below one. For every tuple $u$ in this
larger ball with **auxiliary** coarse data $B^0$ we have
\[
 |u_e|^2\le C\sum_{p\in I_e} E_p^0(u),\quad
 E_p^0=\|1-P_p(u,B^0)\|_{\rm HS}^2,                       \tag{2}
\]
by the same telescoping and the bounded log derivative. Every $I_e$
has bounded size and incidence. For the actual collar bound above,
apply the comparison to the actual $B$ line, then compare $B$ with
$B^0$. No auxiliary field is used as a physical weight.

At $v=0,B=B^0$, (2) implies that the free Hessian $H_0$ of the action
has spectrum in $[c_0,C_0]\subset(0,\infty)$, by dividing the summed
inequality at $tu$ by $t^2$. The upper bound follows from bounded
incidence. Its inverse has bounded row sums uniformly: the power
series in $1-H_0/C_0$ has geometric operator decay and range linear
in degree, and balls of radius $l$ contain at most $C(l+1)^4$
coordinates. The actual gradient at zero is $O(\epsilon)$ in supremum
norm. Its Hessian differs from $H_0$ by $O(\epsilon+\|v\|_\infty)$
in row norm on a small ball, by finite smooth words. Thus
$v\mapsto v-H_0^{-1}\nabla S_W(v,B)$ is a contraction on an
$O(\epsilon)$ ball, choosing its radius constant twice the bound
on the first displacement. Its fixed point $v_*$ is strictly
admitted, with uniformly positive Hessian $H_*$. This also proves
positive fibre normalization. Write $u=v-v_*$, $r_e=|u_e|$.
All physical $u$ fit the larger chart. For each face split
\[
 E_p(v_*+u,B)=E_p(v_*,B)+dE_p(v_*,B)u+E_p^0(u)+D_p(u).
\]
Here $D_p(0)=dD_p(0)=0$ and $\|D_p''\|\le C\epsilon$ on the
chart by finite-word smoothness. The sum of linear terms vanishes
identically. This cancellation is essential at fixed nonzero
$\epsilon$ as $g$ decreases.

## 3. Local tails without conditioning on an arbitrary exterior

We prove the estimate
\[
 \mathbb E_\nu\exp(t\sum_{e\in I}r_e^2/g^2)\le D^{|I|}       \tag{3}
\]
for all prescribed coordinate sets $I$, with fixed $t>0,D<\infty$.
A threshold $\delta\le\delta_0$ defines bad coordinates $r_e>\delta$.
Join bad coordinates within distance $2L_0+4b+1$ and fix a complete
component $C_0'$ (write $C'$ below). Let $\rho_s$ be distance to it,
$w_s^*=\exp[-\eta(\rho_s-2b)_+]$. Replace each independent $u_e$ by
\[
 u'_e=[1-(1-t_0)w_e^*\,\mathbf1_{\rho_e\le L_0}]u_e.
\]
The parameters $0<t_0<1/2,\eta,\delta_0$ will be small, $L_0$ large.
For this fixed label the map is injective. Haar density in the larger
compact exponential chart has fixed positive lower and finite upper
bounds by nonsingularity of the exponential differential there.
Thus the Jacobian costs at most a fixed constant times $t_0^{-8}$
per changed coordinate in the inverse comparison. This handles the
full rank-two Haar density, including at repeated eigenvalues.

Every changed face containing a bad coordinate has all constituents
within $2b$ of $C'$ by the adjacency choice. They are all contracted
by $t_0$. Other changed faces have all coordinates at most $\delta$.
These endpoints therefore have uniformly positive actual collar
weight for small $t_0,\delta_0,\epsilon$, by the stationary margin.
No assumption on an intermediate collar is needed. There are at most
$C(L_0+b+1)^4|C'|$ altered coordinates and incident faces.

Here are details of the action comparison. On interior faces
$\rho_p\le L_0-b$ with all constituents good, expand $E_p^0$ at zero
into its nonnegative quadratic term and a remainder whose gradient
is $O(\sum_{e\sim p}r_e^2)$. Under common scaling
$h=1-(1-t_0)w_p^*$ the quadratic saving is $1-h^2\ge w_p^*/2$
times that term. The difference of remainders costs
$C\delta w_p^*\sum_{e\sim p}r_e^2$, including replacement of the
quadratic by $E_p^0$ in the saving. Unequal factors change the cost
by at most $C(e^{\eta b}-1)w_p^*\sum_{e\sim p}r_e^2$, by the linear
gradient bound. On a face with a bad constituent the new auxiliary
energy is at most $Ct_0^2\sum_{e\sim p} r_e^2$ by telescoping.
The change of $D_p$ in both cases is at most
$C\epsilon e^{\eta b} w_p^*\sum_{e\sim p}r_e^2$.
Let $W_I$ be the sum of $w_p^*E_p^0$ on interior faces. By (2),
\[
 \sum_{\rho_e\le L_0-2b}w_e^* r_e^2\le Ce^{\eta b} W_I,
 \qquad \sum_{e\in C'}r_e^2\le Ce^{\eta b} W_I.
\]
All remaining costs occur in a terminal shell of bounded thickness,
where the variables are good and the rescaling is within
$Ce^{-\eta(L_0-5b)}$ of identity. The zero gradient at zero of
$E_p^0+D_p$ bounds their total by
$C\delta^2(L_0+b+1)^4 |C'| e^{-\eta(L_0-5b)}$.
Taking first $t_0$, then $\eta,\delta_0,\epsilon$ small absorbs
the interior errors. Taking $L_0>6b$ large absorbs the shell by
$\delta^2 |C'|\le\sum_{C'}r_e^2$. Thus the total saving is at least
$c\sum_{C'}r_e^2$ uniformly, including on tori with empty outer shell.

The Pfaffian costs $e^{Ck}$ on changing $k$ links at admitted
endpoints. Indeed the Wilson kernels differ by trace norm $O(k)$
by the finite rank of one link. The contour identity of lift §2 gives
the same for the sign difference by inserting the difference between
two endpoint resolvents. The actual average projections also have
this bound. Interpolate the two matrices $L$ affinely, retaining
accretivity, and integrate $\tfrac12\Re\operatorname{Tr}L^{-1}dL$.
Both endpoint Pfaffians are positive. This argument uses no inverse
on a hybrid field. Combining all factors, the probability cost for
any fixed collection of complete components under their simultaneous
change is bounded by integrating the new probability density times
\[
 \exp(Cn-c\sum_{e\in\cup C'}r_e^2/g^2),\qquad n=\sum |C'|.
\]
Altered neighbourhoods and incident faces of distinct components
are disjoint. The Pfaffian comparison applies to the union at once.

Set $\delta=\sqrt A g$ for fixed large $A$. On
$\sum_I r_e^2/g^2\ge A|I|+y$, $y>0$, the components meeting $I$
have total energy in these units at least $\max(An,y)$.
There are at most $2^{|I|}2^n\Delta^{2n}$ possible families of
total size $n$, using one ordered anchor of $I$ per component,
compositions of $n$ and depth-first walks in a graph of bounded
degree $\Delta$. Split the energy penalty in halves, choosing $A$
to sum the resulting geometric series. The tail is at most
$Ce^{C|I|-cy/2}$, proving (3) by integration for small $g$.

## 4. Local factors for two independent copies

We give the extension argument explicitly to handle configurations
assembled from two samples. On the closed support set
$j_x=\tfrac12\Re\operatorname{tr}_{32}(\operatorname{Log} L)_{xx}$.
Their sum is the log of the lifted Pfaffian. At two actual endpoints
$u,v$ the following estimates hold in cell distances for some $a>0$:
\[
\begin{split}
 |j_x(u)-j_x(v)|&\le C\sum_e e^{-a d(x,e)}|u_e-v_e|,\\
 |\Delta(A_c)_{xy}^{ij}|&\le
 Ce^{-a d(x,y)}\sum_e e^{-a d(x,e)}|u_e-v_e| .
\end{split}                                                        \tag{4}
\]
For the first line use the diagonal integral of lift §4 and subtract
each factor by telescoping. For any $G_t$ difference insert
$-tG_t(u)\Delta L G_t(v)$. Each $\Delta L$ is a finite-range
projection difference plus the two sign contours with one $\Delta H$
insertion. Those elementary differences are sums supported near
one changed free coordinate, of size at most $C|u_e-v_e|$ by the
link product rule. Weighted endpoint estimates of lift §2 on each
side give $Ce^{-a'[d(x,e)+d(y,e)]}$ for a kernel between $x,y$.
This also handles the two external $Q$ factors in $A_c$.
Split the exponent using the triangle inequality to obtain (4).

For each real function in (4), including real and imaginary parts,
extend it to all coordinate tuples by the infimum of its value
at an admitted tuple plus the right-hand weighted distance to that
tuple. The triangle inequality proves equality on the support
and the same Lipschitz bound everywhere. Only this extension is
used outside the support. For $j_x$ evaluate the extension with
coordinates outside the ball of radius $n$ set to zero. Telescope
these values starting at $j_x(0)$. To ensure a uniform bound on
arbitrary tuples first project every $u_e$ onto the closed ball
of a fixed radius containing all actual values, a nonexpanding map.
The increments $J_{x,n}$ then have absolute bound $Ce^{-a'n}$
everywhere and bound $C\sup_{B_n(x)}|u_e|$ when that tuple is small.
At the torus diameter the sum is exact. This avoids assigning the
physical sign to an inadmissible hybrid.

The real Hessian $H_*$ has fixed range $b_0$ and spectrum in
$[\lambda,\Lambda]\subset(0,\infty)$. Whiten by the exact invertible
change $u=gT_J\phi$ with
\[
 T_J=\Lambda^{-1/2}\sum_{l=0}^J4^{-l}\binom{2l}{l}
                 (I-H_*/\Lambda)^l,\qquad K_J=T_J H_* T_J-I.
\]
Its range is $J b_0$. For some $\alpha,c>0$, row and column sums
weighted by $e^{\alpha d}$ are uniformly bounded for $T_J,T_J^{-1}$,
and at most $Ce^{-cJ}$ for $K_J$. Indeed each term costs the geometric
operator bound $(1-\lambda/\Lambda)^l$ times polynomial ball size
and $e^{\alpha b_0 l}$. Invert by a weighted Neumann series about
$H_*^{-1/2}$ whose inverse is $H_*H_*^{-1/2}$. By Cauchy–Schwarz,
$\sum_I|\phi_i|^2\le C\sum_e p_e r_e^2/g^2$ with
$0\le p_e\le1,\sum p_e\le |I|$ by the two row and column bounds.
Integrating the level sets of $p_e$ and applying Hölder to (3)
gives $\mathbb E e^{t'\sum_I|\phi_i|^2}\le D'^{|I|}$, uniformly
for large $J$.

Relative to independent standard eight-dimensional Gaussian vectors
the remaining factors are the residual quadratic pairs $K_J$,
the exact Taylor remainder of each face beyond order two divided
by $g^2$ in the action, the exponential-chart density with chart
indicator, the actual collar per face and $\exp J_{x,n}$ for each
increment. Remove their positive reference constants. The remaining
coordinate Jacobian $g^{8\cdot240 V_c}\det T_J$ is constant.
One may evaluate smooth face words on arbitrary real exponential
coordinates because the chart indicator excludes invalid inputs.
No logarithm of a zero collar factor is taken.

## 5. Connectivity and decay

Sample two independent copies $\phi,\psi$ and condition on the
unordered pair at each coordinate. Relative to independent fair
interchanges the weight is proportional to the product over factors
of $F_X=f_X(\phi_X)f_X(\psi_X)$ for each support label $X$.
Write $F_X=m_X+(F_X-m_X)$, where $m_X$ is its minimum over all
interchanges on $X$. Mark the second summand open. Conditional
on the actual samples the marks are independent, of probabilities
$1-m_X/F_X$ almost surely. If the log of $f_X$ is bounded by $v_X$
on all local interchanges, this probability is at most $4v_X$.
Otherwise use the bound one. Given the labels, simultaneous exchange
on any component of open supports preserves the weight since every
open factor pair is exchanged or left alone.

Here is the quantitative domination. Declare site $i$ bad when
either sample there exceeds radius $r$. A prescribed set of bad
sites costs at most $(2D'e^{-t'r^2})^{|I|}$ by the moment inequality
and splitting the set between the copies. Long increments $n>n_0$
always have log bound $Ce^{-a'n}$. All shorter labels have diameter
at most $R=C_1(n_0+J+1)$ including whitening. Cover an arbitrary
short label meeting a bad site by the ball of radius $R$ around that
site. Otherwise bound its probability by the good log estimate.
For each other label use independent uniform marks to dominate its
conditional opening by the given constant. Ball events depend only
on the samples. Consequently the probability of any path of distinct
dominating labels is bounded by the product of their prices, even
though the bad sites are dependent.

For some $\kappa>0$ the weighted row sum
$\sup_i\sum_{X\ni i}q_X(|X|-1)e^{\kappa\operatorname{diam}X}$
of the prices is below $1/2$. Indeed the long contribution is at most
\[
 C\sum_{n>n_0}(n+J+1)^8 e^{-a'n+2\kappa(n+Jb_0+C)} .
\]
Choose small $\kappa<\alpha$ and $n_0=C_2(J+1)$ with sufficiently
large $C_2$ to make this decay in $J$. The ball contribution costs
$C(R+1)^8 e^{2\kappa R}2D'e^{-t'r^2}$. Take $r^2=C_3(R+1)$
with $C_3$ large. The residual quadratic contribution on good sites
is at most $Cr^2 e^{-cJ}$, so choose $J$ large and fix it.
On other short good supports all required $u$ satisfy $|u_e|\le Cgr$.
The face remainder logs are then $O(gr^3)$, and the chart, collar
and short increment logs are $O(gr)$ on all local interchanges.
All indicators are one there. The support counts are fixed, so choose
$g_0$ sufficiently small to obtain the stated sum. All choices
precede taking the volume. Summing simple connecting paths with this
weighted row bound gives
$\Pr(i\leftrightarrow j)\le2e^{-\kappa d(i,j)}$ by the triangle
inequality along each path.

## 6. Full kernel and colour channels

For an entry $f=(A_c)_{xy}^{ab}$ the extension (4) and the weighted
bounds on $T_J$ bound its single-site interchange oscillation by
$d_i(f)=Cg e^{-a''[d(x,y)+d(x,i)]}|\phi_i-\psi_i|$
for some $a''>0$. The bound holds on all hybrids.
For $h=(A_c)_{zw}^{de}$ use the analogous bound. The bilinear
covariance is half the expectation of the product of the two
replica differences. Conditional on the marks, average independently
over the fair flips of the open components. Use the martingale
difference decomposition in those flips. Each replica difference
has zero flip mean by the global exchange, and its change when
flipping one component $C$ is bounded by $2\sum_{i\in C}d_i(f)$
by successive site exchanges. The martingale increments thus have
absolute bound $\sum_{i\in C}d_i(f)$ by averaging the two signs.
Orthogonality across different increments bounds the covariance by
\[
 \tfrac12\sum_{i,j}\mathbb E\big[
       d_i(f)d_j(h)\mathbf1_{\{i\leftrightarrow j\}}\big].
\]
Cauchy–Schwarz, the uniform fourth moments and exponential convolution
on a graph of polynomial growth prove (1), reducing the decay exponent
if necessary. The flip averaging may be performed starting from any
orientation in its orbit since the conditional law is invariant.

For four ordered coarse indices $i,j,k,l$ the full normalized degree
four is the expectation of
$A_{ij}A_{kl}-A_{ik}A_{jl}+A_{il}A_{jk}$ with $A=A_c$.
This follows by exterior multiplication of the lifted Gaussian before
integration. Removing the mean quadratic exponential replaces each
product by its covariance. Repeated indices give zero by alternation.
For each pairing the three distances in (1) give a connecting tree.
Thus for sufficiently small $\sigma>0$ the connected coefficient
obeys
\[
 \sup_i\sum_{j,k,l}e^{\sigma\,\mathrm{MST}(i,j,k,l)}
                    |\Gamma_{ijkl}|\le C g^2 ,
\]
where the tree length uses the coarse positions and all 32 coordinates
are summed at each free position. Any fixed colour projection, including
a product of two $d$ tensors, is bounded by its finite absolute
coefficient sum times this entry estimate. The disconnected raw
products are retained separately. The conclusion is for the first
physical lifted law and does not assert closure on the next input.
