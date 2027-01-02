# Local observations in the retained measure

## A Borel insertion on the first integration

Use [the variation estimate](variation.md) on the interacting
sheets. At a fine site allow a scalar singlet, an equivariant
coefficient contracted with one centered letter, or an
individual signed site pair summed over the simple colors
as there. The first two coefficients may be bounded Borel
functions of a fixed link stencil with bounds $C(1+y)^C$.
For a total numerical input cost $D$ per anchor before
these factors, degree $k\ge1$ in the first marked output
including numbers costs at most $(Q D)^k$ per parent,
$Q=C(1+y)^C$. With one distinguished type the sum over
all parents costs at most $kQ^k D^{k-1}$ times its total
input cost. These are bounds on the Taylor coefficients
in the **sources**.

Here is the required regularity argument. Include the whole
stencil and the potential branch reads before selecting
components. On the tree slice equivariance cancels all
deleted rotations. Use the third raw list for the marked
letters. On a regular non-tree argument multiply by the
broader smooth chart protector, one on its allowed support,
before deleting any unused coordinates. Include every
selected argument in the held list. Conditional on the
tree the change from normalized logarithms to these group
variables on $J$ has density

$$
 y^{d |J|/2}\prod_{e\in J} j_H(a_e)^{-1}
$$

relative to probability Haar, with $d$ the dimension
of the block and $j_H$ the chart density. For several
blocks multiply the corresponding factors. Differentiate
at **fixed original links** in this list. The smooth
complement consists of the density, protectors and other
rows. On changing back, the displayed Jacobian cancels
with the volume element. In particular it is not a
supremum cost per held bond. A derivative on a Gaussian
marginal gives a trace, a linear or a quadratic form in
that list. The inverse covariance is bounded on the
marginal by the two spectral bounds of [the step](step.md)
or by the shifted local precision, with the chosen
fixed-ratio constants. A normalized change of its center
in fluctuation units costs at most a scale polynomial
since $\sqrt y\,t_s\le 2 S_y$ at the first step.
Products through $J_{N-1}+1$ derivatives have moments
bounded by a fixed-order polynomial in the joint size
and the scale factors. Frozen arguments remain fixed
already. This calculation also follows by approximating
the Borel coefficient in Haar one-norm with its uniform
bound and differentiating the smooth kernels. No regularity
at a rank change is required.

The magnitude of the held set per fixed stencil and its
hit conversion are bounded by fixed-ratio constants and
powers of $1+b_N$. With the delays these factors, including
all positive derivative placements, are below a fixed
power of $1+y$. Powers of the number of vertices are
paid by spare weights. Apply the two tree sums to radius
$1/Q$ for the input with unit cost, using all old packing
predicates. Undo the radius for the degree bound.
For a distinguished type root at its occurrence, summing
its $k$ choices before the other hits. This proves both
estimates and attributes no exceptional gain to a general
bounded multiplier.

## Weighted sums of scalar stencils

Put $D_0=3^i$ for the physical side. At a fixed period
let $Y_0=a^4\sum_{\substack{z\\\mathrm{fine\ sites}}} b_z H_z$
with deterministic $|b_z|\le1$ and the above scalar
stencils $H_z$. Denote by $m_0$ the sum with **reference**
one-point means in local frames. Use the same fitted
couplings and period. With the norm measure on the actual
output $d|\rho_t|=\|T_t\|d\mu/\mathcal Z_{\rm ref}$ we have

$$
 \int |Y_0-m_0|^2\,d|\rho_t|\le C a^{5/2}.
$$

Insert two commuting square-zero marks for $Y_0$ and its
conjugate. At degree $p=1,2$ the bound per parent after
$r$ steps, including the newly extracted numbers, is

$$
 Q^{2p-1} a^{4p} M_{N-r,N}^{6p/5}.
$$

Enlarge $Q$ for entry and the later polynomial hits.
The even linear estimate with all children is
$C_jR\le R^{6/5}/2$. The degree-two forcing uses the
spare factor $Q$. Summing over
$D_0^4 a^{-4} M_{N-r,N}^{-4}$ parents costs at most
$C Q D_0^4$ for the first numbers and $C Q^3 D_0^4 a^4$
for the second. At $t$ the remaining degree-$p$ sum costs
$Q^{2p-1} D_0^{4p} M_{t,N}^{-14p/5}$ by $V_t\le V_t^p$.
On the reference, evaluating the empty output shows
that the first numerical term differs from $m_0$ by
at most $C K'_t Q D_0^4 M_{t,N}^{-14/5}$.

Here and for a twisted lift keep the following refinement
of the reference comparison. For a first-order term with
total coefficient at most $C Q D_0^4$, compare its
numerical emissions above $t$ on the two arrays, using
the same lifted site data. On an aligned short input
the formulas agree. For a changed input without a short
zero use the linear transfer before child counting,
summing **all** anchors. Its multiplier is at most
$C_j R^{-3}\le R^{-14/5}$ after the first step.
A changed unmarked entry, or a spill outside a comparison
patch, has the gain $C e^{-c(n_s/b_s)^{2/3}}$ of
[the winding estimate](sectors.md). At level $s$ the
incoming total is already bounded by
$C Q D_0^4 M_{s+1,N}^{-14/5}$. Thus the extra sum is
at most

$$
 C Q D_0^4 M_{t,N}^{-14/5}
 \sum_{\substack{s\ge t\\\mathrm{levels}}}
 M_{t,s+1}^{14/5}(1+x_{s+1})^C e^{-c(n_s/b_s)^{2/3}}
 \le C' Q D_0^4 M_{t,N}^{-14/5}.
$$

Here $n_s=D_0/a_s$ and one can also use the original
strong bare gain at the first step. This comparison
fixes the local means even for a sector with no empty
amplitude.

Subtract $m_0,\bar m_0$ in the source exponent. The
remaining purely numerical coefficient of joint degree
is the second number and the product of the two first
differences. All other terms contain at least one
surviving increment. Evaluation on $\xi$ gives the
positive square integral by [the complete-line identity](variation.md).
It is bounded by
$C e^{C A_t}(1+D_0+y)^C(a^4+M_{t,N}^{-14/5})$,
which proves the assertion after delay.

The argument also covers an invariant bounded measured
stencil at width $u<h_*=\lceil y(\log y)^{3/2}\rceil$,
with weight $(au)^4$, by using instead of $Q$ a bound
$Q_N$ with $\log Q_N/y\to0$. Indeed there are boundedly
many runs of total length at most $Cu$, costing
$C(1+u/b_N)$ cover balls. There are at most $C(1+u)^4$
possible roots at a hit. The total held list through
one such insertion has size at most $C'_j(1+u)$, not
its enclosed volume. The marginal calculation above
and the direction, path and slot powers cost
$C'_j(1+u+y)^{C'_j}$ including $u^4$.
The requisite hit can be decreased below $(1+y)^{-20}$
or a higher inverse power by paying the same type
of polynomial. Thus one can use

$$
 Q_N=C'_j(1+u+y)^{C'_j}
                   \exp[C'_j(1+h_*/b_N)].
$$

At the bare and first comparisons the support is
negligible beside $n_N,n_{N-1}$, and the $C'_j$
obey the delays. This proves the claimed limit for
$\log Q_N/y$ and the same variance bound, even for
a bounded Borel stencil when evaluated by holding
its actual link coordinates.

## Spatial color coordinates

For dimension $d$ of a simple ideal take the six $Y$
and six polar columns of [the planes](planes.md) in its
own metric. Supply $d-1$ oriented spatial faces as follows.
Use the four quadrants of plane 12 then the first three
of plane 13, stopping at the required count, with signs
ordered $--,-+,+-,++$. If more are needed, add positive
12 faces at successive offsets $2,3,\ldots$ on axis 3,
with the straight return transport to the site. Use the
projected skew part divided by $2g_0$ when written as
$U-U^*$. Call the resulting columns $Z_i$. Each face has
a private bond parallel to its first axis on the opposite
side. The first seven choices do not use the translated
private bonds. The extra straight transports avoid them.
At fixed remaining links the chosen products thus vary
by independent Haar. A nonzero $(d-1)$-minor can be obtained
in the small identity chart by independent Lie directions.
The rank-loss locus has Haar measure zero by analyticity
on the connected covering group. This applies to every
undivided coefficient. Set the frame to zero on rank loss.

Take ordered Gram–Schmidt with positive residual lengths
and the oriented normal completing the frame. Use the
$d$ frame columns and $Z_1$ as the additional spatial
columns. Connected rotations preserve orientation. Under
a disconnected orthogonal change the last column has
the additional determinant sign, by exterior multiplication.
Thus include that character on the normal and take the
projection of the whole list, also for permuted factors.
The octet gives $6+6+8+1=21$ columns. Conjugation fixes
the three real skew generators and negates the five
imaginary symmetric ones, so the extra sign is minus.
The spin signs and reflection of the chosen faces are
carried separately. On a central ideal use the actual
parallel components of [the free theory](free.md).

Use the full joint Gaussian curl of [the planes](planes.md)
for the matrix $G_{ij}$ of numerical means of all dot
products. Explicitly the row on a positive plane is
$(e^{ik_\mu}-1)e_\nu^T-(e^{ik_\nu}-1)e_\mu^T$ times
the scalar Laplacian inverse square root, zero at the
origin. Translate back for every negative axis and
multiply by the two orientation signs. Use one common
normal array per color for **all** the stencils and
then the stated nonlinear operations. The spatial block is

$$
 \begin{pmatrix}1_d&\mu e_1\\ \mu e_1^T&d/2\end{pmatrix},
 \qquad \mu=\Gamma((d+1)/2)/\Gamma(d/2).
$$

Indeed the variance on one face is $1/2$ by permutation
symmetry in the Fourier integral. Its squared length
has gamma shape $d/2$ and scale one. The strict variance
of its length gives $d/2>\mu^2$. For $d=8$ the two
entries are $4,35\sqrt\pi/32$ respectively for the
second moment and the first moment. This construction
specifies the cross terms as well. In particular an
oriented normal paired with an ordinary vector has
zero mean by a Gaussian color reflection.

## Verification of the local numerical matrix at zero mass

In the untwisted reference the log second moment of
the vacuum probability relative to pure gauge is at most
$C V(1+\log y)^C y^{-199/100}$ by
[the pressure inequality](pressure.md) at zero. Apply it to
the fixed finite product of simple copies, with
$\beta_{\rm bare}/\log n_N$ in a compact positive
interval by the fit and the fixed-period onset. Use
translation on the torus with spin cuts restored to take
the full mean first.

For clarity run the pure gauge comparison in
[the plane argument](planes.md) at side
$B=\lfloor y^{1/12}\rfloor$ through $2B$ and
$\delta=y^{-1/80}$ on the entire torus of $V$ sites.
No determinant comparison inside boxes is needed here.
The crossing integrations cost $C V(1+\log y)^2/B$
in the log including the bad masks. On a good box
the link bound is $C_A g_0 B^{5/2}$, the scaled face
error at most $C_A g_0 B^5\le C'_A/B$, and
$g_0 B^2(1+\log y)\to0$ for the transverse lower
comparison. For the added spatial transports the
linear term is unchanged since the undifferentiated
face vanishes at identity. Omitted and bad energy and
volume, in units $V$, are at most $C\delta^2$ outside
pure probability $C e^{-c V\delta^6}$ by the half-action
tilt there. The log comparison overhead is smaller
than any fixed positive fraction of $V\delta^6$ eventually.

On a good interior the private bonds give a uniform
lower covariance on the spatial rows, as in the clover
argument using the curl norm $\le\sqrt{24}$. Conditional
on all but one column the Gaussian variance is bounded
below in at least two normal directions for the frame.
For the polar perform the argument on the thinner side.
It gives at worst
$\Pr(\sigma_{\min}<4\delta^2)\le C\delta^2$ including
a **square** six-color polar on a sum of simple ideals.
Use a linear ramp from zero to one between $\delta^2$
and $2\delta^2$. Both maps are Lipschitz with constant
$C/\delta^2$ there. For the polar use the Sylvester
equation in the plane argument. For the frame write
the thin factorization $Z=Q R$ with positive triangular
diagonal. Its normal derivative is
$(1-QQ^T)dZ\,R^{-1}$, and the strictly lower part of
$Q^TdQ$ equals that of $Q^T dZ\,R^{-1}$. Skew symmetry
determines the rest. The final normal is the dual of
the exterior product. The ramp then extends the bounds
across rank loss.

Apply Gaussian concentration to the counting norm
divided by $\sqrt V$ of each column and sum of two,
and to the rank indicator ramp between $3\delta^2$
and $4\delta^2$. The Lipschitz constant is
$C/(\delta^2\sqrt V)$, giving error $C\delta$ outside
mass $C e^{-cV\delta^6}$. For the indicator its mean
norm is at most $C\delta$ by the preceding probability.
The mean square differs from the squared mean by at
most $C/(\delta^4 V)$. Comparing open and periodic
curl projections on identical normal variables costs
root mean square $C/\sqrt B$ by rank $C V/B$ and
bounded operator norm, including the changed precision.
The infinite Fourier covariance costs another $C/n_N$
by the bound $C/|k|$ on its first derivatives and the
bounded zero cell. Coupling its square roots costs
$C/\sqrt{n_N}$ even at singular covariance. Since

$$
 \delta^{-2} B^{-1/2}\le C y^{-1/60},\qquad
 \delta^{-2}B^{-1}\le C y^{-7/120},
$$

these changes and the chart error cost at most
$C\delta$. Remove the ramps, include omitted positions
and polarize. Schwarz with the pressure second moment
transfers the estimates to the zero-mass law. On the
exceptional set all dot products cost at most $C y$.
Translation gives
$|\mathbb E_0(h_i\cdot h_j)-G_{ij}|\le C y^{-1/80}$
for the stated columns. Combining with the scalar
variance above gives the same error in
$L^2(d|\rho_t|/K'_t)$ for a bounded weighted physical
mean on a compact support. All counting squares
$a^4\sum |h_i|^2$ there are bounded by a fixed constant
outside $|\rho_t|$-mass at most $C a^{5/2}$.
The argument also permits a polar on a direct sum of
the simple ideals by taking their independent normalized
Gaussian colors and the same rank bound.
