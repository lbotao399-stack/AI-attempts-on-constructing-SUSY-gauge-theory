# A density derivative of the original overlap integral for the first lifting

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use the physical hypotheses of
[Sector harmonics](sector-harmonics.md) together with the
original fixed-ratio marked estimates of
[Higher contacts](higher-contacts.md) and
[Marginal mass](marginal-mass.md). This note transfers the
positive harmonic measurement to an ordered microscopic
supersymmetry variation on the same lattice. The estimate is
for the **entire** weighted sum, with no exclusion of adjacent
sites and no buffer between the marks.

## 1. Formula with a current and two density terms

Use negative mass marks $M_y$ in [Index contact (1)](index-contact.md),
the reflected case of Sector harmonics. Write $V_{\alpha,y}$
and $J_{\alpha,y}$ for the two bare variations and currents there,
with $\alpha=1,2$ in the indicated order of positive spin.
Write $V^U$ for the link part. Use $\rho_{-k}=G_{-k}e^E$ of
[Ward density (2)](ward-density.md), divided by the original
massless vacuum. In particular the derivative below is
\[
 {\cal F}_{\alpha,y}=V^U_{\alpha,y}\rho_{-k}
  =e^E\sum_j v_{\alpha,y;j}
            \left(X_jG_{-k}
              +\frac{G_{-k}}2\lambda^T C(X_jD)\lambda\right).        \tag{1}
\]
Here $j$ runs over oriented link coordinates and color,
$X_j$ is the associated left link derivative and $v$ includes
the factor $g$ in $V=gQ$. Use the polynomial density with
the spectral projector derivative for $X_j D$. Neither term
in (1) requires the inverse massless Dirac matrix. The
plaquette term differentiates the whole collar weight.

Use $z=\sqrt3 a/\mathsf b$ and $\xi=\xi_{\rm uv}$. Put $d=2k$,
$V_{\rm box}=L^4$ and define
\[
 \begin{aligned}
 {\cal I}_{k,N,L}(T)
   =\frac{z^d}{6g^2 V_{\rm box}^{d}}
       \sum_{y_1,\ldots,y_d} T(ay_1,\ldots,ay_d)
          \int \big({\cal F}_{2,y_1}J_{1,y_1}
                       -{\cal F}_{1,y_1}J_{2,y_1}\big)
                           \prod_{i=2}^d M_{y_i}.
 \end{aligned}                                                       \tag{2}
\]
The sum uses site indices and the integral is in the original
ordered Berezin and Haar convention. For $k=1$ take
$T(x,y)=1-\cos(p\cdot(x-y))$, uniformly at nonzero reciprocal
$p$ in a fixed physical band. For any $k$ one can instead
take $T=T_{L,k}$ of Sector harmonics §3. In the ordered limits,
\[
                   \boxed{\quad {\cal I}_{k,N,L}(T)\to\xi^k .\quad}   \tag{3}
\]
Thus in the secondary normalization the coefficient of $X$
in $qY_{\rm sec}$ is $-\lim {\cal I}_{1,N,L}$ under the
hypotheses of Sector harmonics §4. Both parts of (1) are
included with a common subtraction. Their separate limits
are unnecessary and are not asserted. This determines the
sum relative to the physical square. It is not a nonvanishing
argument for that square or an identification of the bare
ordered variation with the full physical anticommutator.

Indeed, for the contact
\[
       L_y=-\frac{V_{2,y}J_{1,y}-V_{1,y}J_{2,y}}{6g^2},
\]
the variation of the elementary gluino is absent because the
current difference samples its gluino at a distinct site.
The remaining $V^U$ has zero link divergence as in Ward
density §1. The other mass marks have no link dependence,
even if their sites coincide with current sites. Integrating
$V^U(\rho_{-k}J\prod M)$ proves at finite cutoff
\[
        {\cal I}_{k,N,L}(T)=\frac{z^d}{V_{\rm box}^{d}}
         \sum_{\mathbf y}T(a\mathbf y)
                 \int\rho_{-k}L_{y_1}\prod_{i=2}^d M_{y_i}.         \tag{4}
\]
The order of the odd factors in (2) accounts for the positive
sign. The sector indicator has zero derivative on the support,
and the smooth extension through the collar supplies the
integration by parts. Extra zero modes are allowed throughout.
In particular no restriction to the minimal kernel is made
before taking (1).

## 2. How much an unweighted pair can cost

For the scalar subtraction $c$ of Volume law, at each fixed
period of the tail one has
\[
                       a^2 c\longrightarrow0.                      \tag{5}
\]
This bound is weaker than $c=o(V_{\rm box})$. Its use is to
pay for displacements of one mesh in (4).

To prove (5), work first in the original fixed-ratio units.
Use a fixed nonzero smooth zero-integral calibration test in
a sufficiently small ball of radius $C a_q$ for a fixed large
$q$. We can choose this test in Volume law (1). By Marginal
mass (6) the absolute sum of emitted pair scalars at level
$s\ge q$ on this test is bounded by
\[
                C_{L,q}\,p_s\, a_s^{-2} x_s^{-2}.
\]
This uses $O_{L,q}(a_s^{-4})$ roots and no difference of
positions. The nonscalar pair and both singletons at $q$
are uniformly bounded. The remaining finitely many steps and
the compensated terminal reading cost $O_{L,q}(1)$ by the
same bounds as Marginal mass §1, now with fixed $q$.
Both singleton readings vanish by charge so the coefficient
in the logarithm is the actual pair coefficient. Write
$B>1$ for the block ratio, $a=a_N$. Multiplying by $a^2$
leaves, apart from a vanishing term,
\[
            C_{L,q}\sum_{s=q}^N B^{-2(N-s)}p_s x_s^{-2}=o(1),
\]
since $p_s=x_s^{o(1)}$ and $x_s$ grows linearly. These
estimates hold with the same moving scalar columns as in
Marginal mass. The bounded conversion to the ultraviolet
units of Bare calibration (2) preserves the bound on the
selected tail. Taking a positive part as in Volume law
also preserves it.

## 3. A shift in one or more slots

Let $\mu^I$ be the signed analogue of the measure $\mu_k$
of Sector harmonics with a contact $L$ in the slots in $I$
in place of $M$. By (4) it remains to compare such integrals,
even though only one replacement is necessary for (3).
For nonnegative site tests $f$ in all variables we have
\[
      \int f\,d|\mu^I|
        \le C_d\sum_{\delta}\int f(\mathbf x+a\delta)\,d\mu_k.      \tag{6}
\]
Here the shifts at each contact slot are zero or one lattice
step in either direction along one axis, and zero elsewhere.

In fact the matrix $A_y$ defining $L_y$ is quaternionic
Hermitian, supported on the site and its neighbors and bounded
in norm by an absolute constant by Index contact (3)–(4).
On the negative kernel sandwich it between plus and minus
that constant times the compression of the sum of the
corresponding site projections. The mixed determinant is
positive on tuples of positive matrices. Write each indefinite
factor as the difference of two positive factors whose sum
is its bounding matrix, as in Higher contacts §2. Expand,
take absolute values and sum, then expand the site bounds.
This proves (6) per tuple before taking the gauge average.
The degree excludes extra kernels on both sides here.
Repeated sites require no separate argument.

Each weight $T$ of §1 is a product of nonnegative factors
$D_{il}$, one per pair. They are averages of
$1-\cos(p\cdot(x_i-x_l))$ with nonnegative weights summing
to one, by the Fourier coefficients of the normalized
Fejér kernel for $T_{L,k}$. In particular their frequencies
are bounded and
\[
       D_{il}(\mathbf x+a\delta)
              \le 2D_{il}(\mathbf x)+C a^2                        \tag{7}
\]
by squaring the triangle inequality for the difference of
two phases. On expanding the product of the upper bounds,
all terms that omit at least one pair have **vanishing**
integral against $\mu_k$ in the ordered limits.

Indeed, if $j\ge1$ pairs are omitted, the prefactor is
$O(a^{2j})$. In the exact matching expansion restoring the
exponential of Sector harmonics §2 a matched pair forces
a diagonal. Consequently all matched pairs must be among
the omitted pairs. There are at most $j$, and each gives
one factor $\lambda=2c/V_{\rm box}$. After imposing the
equalities, the remaining Fourier coefficients of the
subtracted measure are bounded by (4) there, since the
products have bounded absolute Fourier sum and bounded
physical frequencies for fixed $d$. Uniform diagonal
integrations have norm one on each Fourier mode. Thus
the cost is at most $C_d a^{2j}(1+\lambda)^j$, tending
to zero by (5). This argument also works for $j$ larger
than the maximum possible number of disjoint pairs. We
used positivity of the original measure, so one may
restrict these nonnegative errors to an arbitrary subset
without increasing the bound.

## 4. Restoring the close configurations

Fix $0<\eta<1/8$. On tuples with some pair at circular
time distance below $2\eta L$, the integral of $T$ against
$\mu_k$ is $O_d(\eta)+o(1)$ for each fixed $\eta$.
For example, majorize the indicator by a continuous
function of the scaled times supported where one distance
is below $3\eta$. Approximate it uniformly by fixed
trigonometric polynomials and apply Sector harmonics (5)
to the products with $T$. The error is controlled by
bounded total weighted mass. Uniform measure gives the
claimed estimate since $T$ is uniformly bounded. This
proof includes the cosine test with varying frequency.
By (6),(7) and §3, the same bound with a different constant
holds for $|\mu^I|$ with time threshold $\eta L$.

Use a smooth cutoff which vanishes at distances below
$\eta L/2$ and is one above $\eta L$ for every pair.
At fixed $L$ the difference of the two integrals with
this cutoff tends to zero. To justify this, cover its
support by finitely many product boxes with disjoint
closures between slots. Slightly enlarge the boxes,
retaining separation. Bounds on the total variation
there follow from (6) and the ordinary positive
separated tests of Higher contacts §1 on fixed larger
smooth squared bumps. Continuous weights on this
compact set can therefore be treated by finite sums
of products of smooth functions in the separate boxes,
using a partition and uniform approximation. Each real
smooth function supported in one box is a difference
of two smooth squares in the enlargement, by taking
$(u+f)^2/4-(u-f)^2/4$ with $u=1$ on its support.
Higher contacts (1) now applies. At fixed period the
reciprocal band is finite and every weight here is fixed
through the cutoff. This argument never needs uniformity
of its constants in $L$.

Let $\eta$ decrease after the ordered limits. We obtain
\[
             \int T\,d\mu^I-\int T\,d\mu_k\longrightarrow0
\]
for every subset of contact slots. This proves (3) by
Sector harmonics (1),(6). For multiple replacements this
is a statement about products of the ordered contacts.
Moving several link derivatives back to the density
would require the additional incidences of
[Iterated variation](iterated-variation.md).

[Checks](test_np_integrated_contact.py) test the short
shifts, the omitted-pair bound, the scalar rate and the
integration sign.
