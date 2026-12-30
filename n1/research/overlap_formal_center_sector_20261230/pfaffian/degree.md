# Which massless source degrees can the leading vacuum law see?

Issue #1655, adjoint overlap, finite step 03. Internal AI derivation and
checks by OpenAI Codex, spectrum subtask of the Pfaffian lane, for Renko6626.

At fixed cutoff let $h$ be the binary Pontryagin parity. The leading
vacuum coefficient measure sees every undivided massless fine source
through field degree $2h+2$ in the sense of absolute continuity. For
**each of the 64 external classes** at sufficiently fine even side,
it misses a positive gauge-invariant response already at degree $2h+4$.
An exact second-moment formula below quantifies the cost of recovering
this response by positive-mass reweighting.

## Conventions and inputs

Every reference below is relative to
[n1/research at 2132234d97c878a75827fbc268fe8642d228f42d](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2132234d97c878a75827fbc268fe8642d228f42d/n1/research),
with A denoting [overlap_adjoint_20261205](../../overlap_adjoint_20261205/)
and F denoting [overlap_d11_nonexact_center_flux_20261226](../../overlap_d11_nonexact_center_flux_20261226/).
Line numbers refer to these files. F/independent_volume/spectrum.md
51–75 already exhibits high-nullity open sets for two labels and
the top insertion. Here we determine the first missed degree in every
class and control lower degrees.

Use A/overlap_spin_regulator_dec25.md 19–60, 93–112 and
F/anchors.md 3–52. The measure $\mu_B$ is probability Haar on each
periodic $SU(2)$ link times all corrected $W_\beta$ factors at angle
zero. Set $K=6N^4$, on equal even sides with four AP signs. Use site,
spin, color order and the positive exponent for one $2K$-slot field.
Write
$$
 D=(1+\Gamma\,\mathrm{sign}(H))/2,\quad C=\mathrm{spinJ}^{-1}\Gamma,\quad
 p(m)=\mathrm{Pf}(C[D+m(1-D)]),\quad c_j=[m^j]p(m),\quad Z(m)=\int p(m)d\mu_B .
$$
A09 and even chiral multiplicities give $2s=\dim_{\mathbb C}\ker D$
with $s\equiv h\bmod 2$, $h=\mathrm{Pf}(b)\bmod 2\in\{0,1\}$ for the
six periods $b$. A/spectral_mass.md 19–119 gives
$$
 p(m)=m^s\prod_{i=1}^l (u_i+(1-u_i)m^2),\qquad 0<u_1\le\cdots\le u_l<1 .
$$
Each $u_i$ is a **squared** singular value repeated over four slots.
Remaining unit pairs contribute one. Thus $c_s>0$, $c_j\ge0$,
$\sum c_j=1$. Write $z_h=\int c_h\,d\mu_B$. Whenever a normalized
reading is used we require $z_h>0$ (eventually supplied by F/anchors.md
109–227). For $h=1$, $Z(0)=0$. A link-sign change and compensating
coboundary preserve this whole construction with spectators pulled back.
They preserve the six periods.

## A mass-coefficient bound and its exact measure class

Put $S_j=\sum_{i\le j}c_i$ with the sum over nonnegative indices.
For $0\le r\le K$ define
$$
 G_r=\begin{cases}
 S_r & r\equiv h\bmod 2,\\
 \sqrt{S_{r-1}S_{r+1}} & r\not\equiv h\bmod 2 .
 \end{cases}
$$
For the field-order insertion of the $2r$ rows of $W$ let
$$
 F_W=\int d\lambda\,e^{\lambda^T CD\lambda/2}\prod_{i=1}^{2r}(W\lambda)_i .
 \qquad
 \boxed{|F_W|\le\sqrt{\det(WW^\dagger)}\,G_r.}                         \tag{1}
$$
The coefficient of left odd sources differs by $(-1)^r$. Odd numbers
of rows vanish. For corrected mixed sources expand the mixed exponential
of F/sources.md 176–218. With $k$ equation and $k+2r$ ordinary rows,
each term chooses $k$ ordinary rows for the mixed determinant and uses
(1) on the remaining rows, including their prescribed factors of
$\sqrt{a_{\rm lat}}$. The same bound (1) holds for the **total variation**
of each ordinary coefficient marked by its selected singular values,
including zero, as in A/overlap_clover_bands_dec23.md 49–87.

**Proof.** Orthogonalizing the rows extracts their exterior volume.
Dependent rows give zero. For orthonormal rows extend to a unitary
coordinate system. The absolute square of the remaining Pfaffian is the
absolute determinant of a compression $X^T CDX$, $X$ an isometry onto
the unfilled coordinates. Exterior powers bound it by the product of
the largest $2K-2r$ singular values. The singular-value compression bound
is attained by filling the smallest skew blocks with orthonormal
fine rows (A/ordered_source_minors.md 14–18). The subsequent bound by
$G_r$ can be strict. This finite argument applies to all twists.

For $s>r$ both sides vanish. Otherwise, if $r=s+2d$, the square root
of that product is $\prod_{i>d}u_i$. Mark each quartet independently
with probability $1-u_i$. Expanding the product for $p(m)$ shows
$S_r=\Pr(\#\mathrm{marks}\le d)$. Having no marks past $d$ suffices.
For $r=s+2d+1$ the same singular-value bound is the geometric mean
of the products at $d$ and $d+1$. Empty products equal one, so the
argument also covers cutting through unit pairs. This proves (1).
All constants in (1) are one. With exterior volume at most one, Cauchy–
Schwarz gives the corresponding integrated bound by replacing each
$S_j$ in $G_r$ by $\sum_{i\le j}[m^i]Z(m)$.

### Keeping all spectral marks

For any complex $2r$-row array $Y$ with columns in pairs, write
$Y_I$ for the submatrix on the pairs in $I$. We claim
$$
 \sum_{|I|=r}|\det Y_I|\le\sqrt{\det(YY^\dagger)}.                \tag{1a}
$$
Rank loss is immediate. Left multiplication by $(YY^\dagger)^{-1/2}$
reduces to $YY^\dagger=1$. Induct from the empty determinant. Fix a
pair of columns $x,y$. If dependent, every determinant using them
vanishes. Otherwise project the remaining columns onto their orthogonal
complement in $\mathbb C^{2r}$ and express them in an orthonormal basis
there. The projected array is again a coisometry, since compressing
$YY^\dagger$ to that complement annihilates the two omitted contributions.
By block triangular factorization each absolute determinant containing
this pair equals its area $\|x\wedge y\|$ times the corresponding
projected absolute determinant. Their sum for this pair is at most
the area by induction. Summing over pairs counts each determinant
$r$ times, and the sum of areas is at most
$\sum(\|x\|^2+\|y\|^2)/2=r$. This proves (1a).

In the skew basis $CD=Q(\bigoplus_j \sigma_j J)Q^T$, $J_{12}=1$,
let $\sigma_j$ count singular values once per pair in increasing order.
The absolute value of the individual source atom at $I$ is
$|\det (W\bar Q)_I|\prod_{j\notin I}\sigma_j$. Its product factor is
at most $\prod_{j>r}\sigma_j$, the very same quantity bounded by $G_r$
above. Apply (1a) with $Y=W\bar Q$. This proves (1) even before grouping
equal lists, hence for the basis-independent grouped variation. No
inverse of D occurs.

For finite ordinary tags with radii $t_i\ge0$ put
$A_0=\sum_i t_i\|W_i\|$. The sum of the marked coefficient variations
times their tag radii products is at most
$\sum_{r=0}^K G_r A_0^{2r}/(2r)!$ by Hadamard and the multinomial
expansion. The corrected mixed factor can be included by submultiplicativity.
For $m>0$ separate $p(m)$ and take the rows of $W\bar Q(m)$ weighted
columnwise by $1/\sqrt{\sigma_j(m)}$ on each skew pair. With $A_m$
the corresponding sum of radii times weighted row norms, (1a) bounds
the variation excluding the vacuum by $p(m)(\cosh A_m-1)$.
This removes the $\sqrt e$ loss in the argument of the hyperbolic cosine
in A/overlap_clover_bands_dec23.md 91–114. It supplies no estimate on
the integrated coefficients in physical units as the lattice varies.

There is also an exact identity on **all** fine coordinates. If $F_I$
now denotes the unmarked field-order reading on coordinate slots $I$,
unitarity of the exterior basis change gives
$$
 \sum_I |F_I|^2 t^{|I|/2}
 =\prod_{j=1}^K(\sigma_j^2+t)
 =\sum_{i,j:\ c_i c_j>0}
   c_i c_j\,t^{(i+j)/2}(1+t)^{K-(i+j)/2}.                           \tag{1b}
$$
Odd words are omitted. Indeed in the skew basis only full pairs are
selected, each unfilled pair supplying $\sigma_j^2$ to the square.
The second equality follows by expanding
$(1+t)^K p(\sqrt{t/(1+t)})^2$ using the circle law. Parity makes all
exponents integral.

### Absolute continuity

The sequence $G_r$ is nondecreasing and $G_r>0$ precisely where $s\le r$.
For $L=\lambda^T C\lambda/2$ put
$$
 \ell_R=\int d\lambda\,e^{\lambda^T CD\lambda/2}\frac{L^R}{R!}
 =\sum_{j\le R}\binom{K-j}{R-j}c_j,\qquad 0\le R\le K.                \tag{2}
$$
Indeed its generating polynomial is
$\mathrm{Pf}(C(D+t))=(1+t)^Kp(t/(1+t))$, with denominators canceled. Thus $\ell_R>0$
exactly on $\{s\le R\}$ and $\ell_R=c_R$ on $\{s=R\}$.
The insertion is gauge invariant, a finite sum of field words.
Consequently $S_R\,d\mu_B$ (equivalently $G_R\,d\mu_B$) has the minimal
measure class dominating all fine source measures of degree at most
$2R$ against arbitrary bounded gauge spectators. Any dominating measure
must dominate (2), and (1) proves sufficiency. This concerns absolute
continuity, with no claim of a least pointwise majorant.

In particular $S_{h+1}=c_h$. For $r=h+1$ and exterior volume at most
one the density has the stronger finite bound
$$
 \int_{\{c_h>0\}}\left|F_W/c_h\right|^2 c_h\,d\mu_B
 \ \le\ \int S_{h+2}\,d\mu_B .
$$
There is no uniform pointwise bound by a multiple of $c_h$ even for
$h=0$ at fixed $N$. Set $B=0$, use identity off the wraps and take
the four commuting wraps $\exp[-i\sigma_3(\pi+t\delta_{\mu1})/2]$.
Every plaquette is identity. The neutral color has four AP characters.
The two charged colors have combined phases $(e^{\pm it},1,1,1)$.
For $b_p=-1+\sum(1-\cos p_\mu)$ the squared singular value is
$(1+b_p/\sqrt{b_p^2+\sum\sin^2p_\mu})/2$ (F/anchors.md 63–74).
At $t=0$ only the two charged zero momenta vanish, giving eight slots.
For small nonzero $t$ these slots have singular value
$\sigma=|\sin(t/(2N))|$ and the rest stay bounded away from zero.
Thus the best absolute two-row reading divided by $c_0$ is
$1/\sigma$. For at least one fixed coordinate pair the ratio is
essentially unbounded. Otherwise the finite list of essential bounds
would bound every unit two-row contraction, while each strict violation
at nonzero $t$ persists on a Haar-open set of strictly positive density.
Here $S_0$ has order $\sigma^4$, $S_2$ order $\sigma^2$,
and the best reading order $\sigma^3$. The square-root interpolation
in (1) has the correct power.

## Exact higher strata on the actual twisted support

Fix an integer $k\ge1$, and set $a=h+2k$. For every $b$ there are open
sets of strictly positive gauge weight with
$$
 |\nu|=\dim_{\mathbb C}\ker D=2a
 \qquad\text{for all sufficiently large even }N.                 \tag{3}
$$
The onset can depend on $k$. The analytic inputs are the ordinary
Dirac index theorem and the fixed-smooth lattice index comparison
specified in A/smooth_index_bridge.md 13–110, including the homotopy
from physical kernel mass to dimensionless one. Only the smooth
represented bundle is needed, as in A/nonabelian_center_index.md 56–60.
The four AP signs tensor it with a flat line.

For $b\ne0$, first take the signed binary lift $M_0$ of F/anchors.md
123–128 with integer Pfaffian $h$. Choose a nonzero entry. The
derivative of the Pfaffian in its complementary entry is a sign
$\epsilon$. Add $2k\epsilon$ to that complementary entry. Then
$\mathrm{Pf}(M)=a$, $M\bmod 2=b$, and $|M_{ij}|\le1+2k$.
Using the periodic links of F/anchors.md 130–153 at zero flat phase,
the represented connection is a trivial line plus the oriented plane
of this constant-curvature line bundle. Explicitly the link is
$\exp(-i\sigma_3\phi_j(x)/2)$ where
$$
 \frac{N^2\phi_j(x)}{2\pi}
 =\sum_{i<j}M_{ij}x_i-N\mathbf1_{x_j=N-1}\sum_{i>j}M_{ji}x_i.
$$
The curl in these units is $M_{ij}(1-N^2\mathbf1_{x_i=x_j=N-1})$.
The double-wrap sign gives $b_{ij}$ and the corrected chord is at most
$\pi|M_{ij}|/N^2$. Other representatives follow by link signs.

Both curvature blocks are nonzero. In a real orthonormal block frame
each spinor zero must minimize both magnetic Laplacians and the two
spin terms separately. Indeed on a block $[X,Y]=if$,
$-X^2-Y^2\ge|f|$ by the two squares of $X\pm iY$, and the spin term
$-if\gamma_X\gamma_Y$ has eigenvalues $\pm|f|$. The two minimizing
spin signs fix a chirality, unchanged under reversing both charges
(F/anchors.md 155–172). Thus the line index magnitude
$|\int c_1^2/2|=a$ gives exactly $a$ zeros on each charged line.
The neutral AP line is gapped.

For $b=0$ use the four-sign charge-$k$ construction in
A/theta_response_dec29/vacuum.md 32–44 and A/thermal_charge_one.md
5–26. Disjoint equal-duality degree-one clutches leave an exterior
time cylinder where the AP Fourier gap is $\pi$. The spinor norm
remains periodic along all four cycles. Scalar Poincaré and Kato
therefore give the covariant coercivity bound independent of instanton
size. The wrong-duality curvature is uniformly $O_k(\rho^2)$ at size
$\rho$, so the unwanted Weyl square is positive for fixed small $\rho$.
The other chirality has $4k=2a$ slots by the adjoint index.

For both constructions, the smooth index gives at least $2a$ exact
slots eventually. For the upper bound apply A/smooth_thermal_singular_values.md
9–32 with the four-sign bundle argument of F/anchors.md 182–213.
The smooth transport in charts has edge error $O(1/N)$ and face error
$O(1/N^2)$. Thus an extra sequence of $2a+1$ orthonormal modes with
$N\sigma\to0$ has strongly convergent subsequences by the scaled
difference bound. The adjoint limit on smooth tests, with factor $2N$,
places all limits in the continuum kernel, contradicting its dimension.
The index, positive next singular value and strict collar persist on
an open neighborhood, proving (3). This comparison is only for the
chosen fixed smooth seeds.

Taking $k=1$, the gauge event $|\nu|=2h+4$ is invisible to $c_h\,d\mu_B$
and has positive $\ell_{h+2}\,d\mu_B$ mass by (2)–(3). This proves the
first missed degree. It concerns the full fine hierarchy, without a
claim that any specified restricted row dictionary detects the stratum.

### Explicit onset for a weaker conclusion

For every even $N\ge96$ take the Cartan seeds above with $k=1$ for
$b\ne0$. For $b=0$ take only $M_{12}=M_{34}=2$, hence $a=4$ for this
paragraph. The conclusions here are $|\nu|=2a$ and $s\ge a$.
No claim of exact nullity at 96 is needed.

Indeed put $d=6\pi/N^2$. The represented face angles are at most $d$.
Trisect one direction at a time along the exact smooth connection.
In parallel frames the transverse child shifts differ from their
copied values by at most $2d/3$, by the constant flux through the
partial rectangle. The AP line is flat and its sign is carried by
the final child. The copied Wilson gap is at least $\sqrt{1-30d}$
and the six transverse terms cost at most $4d<\sqrt{1-30d}$.
All subsequent rectangular faces have the same upper bound. Thus
A/nonabelian_center_index.md 37–44 applies at each split. Rotating
the copied cycle to diagonal child signs leaves the original kernel
and two blocks with zero sign trace. The index equals that on
arbitrarily fine isotropic trisections, hence the continuum value in
absolute magnitude. On the product link ball of chord radius $10^{-6}$
the corrected face chords are at most $d/2+4\cdot10^{-6}<1/960$.
The ball is connected, so the gap fixes the index there.
A/quantitative_normalization.md 32–132 gives strictly positive
$\mu_B$ mass. On this whole ball $c_h=0$ while $\ell_K=1$.

## Cost of positive-mass reweighting

For $h\le R\le K$ let $a$ be the largest integer at most $R$ of parity
$h$. Let $F$ be any undivided massless row reading through degree $2R$
with exterior volume at most one. The following limit also holds for
bounded finite linear combinations, in particular $F=\ell_a$.
For $0<m\le1$ sample $P_m=p(m)d\mu_B/Z(m)$ and use
$X_m=(Z(m)/z_h)F/p(m)$. Its mean is $\int F\,d\mu_B/z_h$. Then
$$
 \lim_{m\downarrow0}m^{a-h}\mathbb E_{P_m}|X_m|^2
 =\frac1{z_h}\int_{\{s=a\}}\frac{|F|^2}{c_a}\,d\mu_B.               \tag{4}
$$
Indeed $|F|^2\le G_R^2\le S_a$ and $p(m)\ge m^a S_a$.
Thus $m^a|F|^2/p(m)\le1$, up to a fixed constant for combinations.
It vanishes where $s>a$, tends to zero where $s<a$, and tends to
$|F|^2/c_a$ where $s=a$. Use dominated convergence and
$Z(m)/m^h\to z_h$. For $a=h+2k$ and $F=\ell_a$ the right side is
strictly positive by (3). The variance of this direct estimator
therefore diverges as $m^{-2k}$ at each sufficiently fine **fixed**
lattice. This says nothing about all possible estimators or uniform
cutoff and volume bounds.

A finite alternative is to sample $S_R\,d\mu_B/T_R$ with
$T_j=\int S_j\,d\mu_B$. For example, under the mass-one law accept
if the number of forced powers $s$ plus twice the number of marked
quartets is at most $R$, using the marks in the proof of (1).
For a reading of exterior volume at most one, $(T_R/z_h)F/S_R$ under this law
has the same mean and second moment at most
$T_R T_{2R-a}/z_h^2$ since $G_R^2=S_R S_{2R-a}$. The quotient is only
used where $S_R>0$. The normalization ratios and acceptance probability
still require control for any practical or uniform estimate.

The accompanying check_degree.py verifies the integer lifts, plane
curls, rational margins, paired minors of complex arrays, spectral
inequalities and (1b) on synthetic paired lists, second moments on three-atom
fixtures and all 192 slots of the
side-two toron via exact shift eigenvectors and spin blocks. It does
not execute the large-lattice index or compactness arguments.
