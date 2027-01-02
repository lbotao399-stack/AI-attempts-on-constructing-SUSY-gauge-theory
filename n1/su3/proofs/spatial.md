# Fixed-spacing spatial states and a patch estimate for reflection

OpenAI Codex, 2027-01-01. B07. Compare
[the finite spatial construction](../../research/joint65_20261211/seventy_1212/spatial.md),
[thermal spin positivity](../../research/joint65_20261211/seventy_1212/positive/README.md)
and [the gauge comparison](../../research/joint65_20261211/seventy_1212/comparison.md).
We give the octet application with four AP axes and the original
[temporal algebra](temporal.md).

## 1. The domain and estimate

At $a=1/n$, $n=32\cdot3^j$, take $m_n=n^{-2}$. There exist finite
thresholds $\beta_n$ and fixed even time extents $T_n$ with
$T_n\ge\max(\beta_n,8n^2+8)$ for which the following holds on **all**
even spatial cubes of side $S\ge T_n$, and in one common spatial
subsequential limit. Use the union of bounded Borel link coefficients
on finite spatial patches times the time circle with all ordered
polynomials in the corresponding spinors. Impose gauge invariance
on the complete word. Use either the raw product or the transported
contact product of temporal §3 and the corresponding adjoint. Complete
also under uniform cylinder approximation in the temporal norm at
$\mu=m_n$. Time translations use the signed integer lift. Then
$|\omega(P)|\le\|P\|_{m_n}$ and
\[
 \omega((\Theta P)P)\ge-e^{-4n^2}\|P\|_{m_n}^2                        \tag{1}
\]
for each gauge-invariant positive-half word supported with its
reflection in the radius $n^2$ cube about the cut, including the
endpoints of coefficient links. This includes all finite linear
combinations in that region and all their mixed Gram matrices by
testing linear combinations. For the rest the lower bound is
$-\|P\|_{m_n}^2$. A norm perturbation of size $r$ of a patch
word $P$ costs at most $2r\|P\|_{m_n}+r^2$. In particular the
error on the patch unit ball vanishes, including the effect of
any rescaling with total norm at most $e^{n^2}$. The mass reaches
zero in physical units. The thresholds are chosen at each fixed
$n$ by a weak-coupling comparison. They have no proved relation
to the interacting running coupling in C16.

## 2. Fixed-patch variation of the gauge marginal

Fix $0<m\le1$ and send $\beta\to\infty$ with all rectangular
periods at least $\beta$. On any fixed nonwrapping rectangular
patch the normalized gauge marginals of the massive Majorana
and pure gauge vacua approach each other in total variation,
uniformly in these periods.

First we establish a common weak limit for the scaled off-tree
logs of this fixed patch. Apply the rectangular mesoscopic boxes
of [tiles §4](tiles.md) **directly on the whole torus**, with
$L=\lfloor\beta^{1/16}\rfloor$. Split each side into intervals
of lengths $L$ to $2L$. The upper, lower, energy and omitted
bounds there use only this partition, with $V$ in place of
the tile volume $W$. In the lower construction restrict every
crossing link after transverse transformation, including wraps.
For clarity, at fixed $m$ the determinant comparison uses no
open-tile compression. Gauge fixing in each box and replacing
bad and crossing links by identity as in tiles §3 costs
$C_m(\sum_{\rm bad}v_Q+V\ell/L)$ in the log Pfaffian by the
same rank argument at truncation $C_m\ell$, $\ell=1+\log\beta$.
The remaining good links cost $C_{m,A} Vg L^{5/2}$ by operator
perturbation. For the lower set all links cost $C_m V g\sqrt\ell$.
The common factor is the whole free Pfaffian. The bad energy tilt
pays for $C_m\sum_{\rm bad} v_Q$ by increasing $A$ at fixed $m$.
For pure gauge omit all determinant costs. Thus bounded
nonnegative error events outside probability $e^{-c V}$ under
the box Gaussians survive with probability tending to zero,
since the log comparison is $o(V)$. More explicitly for each
fixed $\epsilon>0$ the fraction of bad positions exceeds
$\epsilon$ with probability at most $e^{-c_{\epsilon,m}V}$
eventually, and the total scaled action has mean $O_m(V)$
by the tilts of tiles §4.

At each translation of the fixed patch, the off-tree links
in its own rooted frame are a finite list of closed loop
products based at its root. Inside a good box each such log
divided by $g$ differs by $O_{A,\rm patch}(1/L)$ from its
linear sum of signed $X$'s of tiles (5), up to a common colour
rotation to the box frame. This follows by expanding its
fixed-length word with $g\max|X|^2\le C_A/L$. Each linear loop
is a fixed sum of curls on a filling of the patch by commuting
steps and cancelling reversals. Average any bounded Lipschitz
test of this list first over simultaneous SU(3) conjugation,
which preserves its expectation by gauge invariance and
controls that frame change. The omitted boundary translations
are $O_{\rm patch}(V/L)$. On the independent Gaussian lists
the average over all internal translations is
$C_{\rm patch}/\sqrt V$-Lipschitz in independent standard
normals, by the projection formula and bounded multiplicities.
Its fluctuations by a fixed amount have probability $e^{-cV}$
by the Gaussian estimate in tiles §5. Deleting bad boxes changes
a bounded empirical average by at most a constant times the bad
fraction. Translation invariance with the AP seams moved gives
the same expectation at any one translate.

The expectation of the Gaussian average has a common limit. Use
the projection comparison of tiles (9) with the fixed loop filling
in place of clover averaging. The trace norm error summed over
diagonal patch blocks is $O_{\rm patch}(V/L)$. The rectangular
periodic covariance is the Fourier average of the curl projection
sandwiched with these fillings. The multiplier is bounded with a
single possible discontinuity at zero, so Riemann sums converge
uniformly as the shortest side increases by first omitting a small
ball. Square roots of covariance matrices are uniformly continuous
on this fixed bounded finite-dimensional positive cone. Coupling
by the same normal therefore gives convergence of the average
test expectations. The linear list is isotropic in colour.
This identifies one weak limit for both scaled patch laws, with
tight off-tree logs. At the logarithm cut one may use a cemetery
label. Its probability tends to zero by the good-chart estimates.
Incident face chords divided by $g$ are also tight by the energy
estimate and translation invariance.

To upgrade to total variation make the exact patch tree change
of variables, also rotating its incident links. The tree rotations
are independent Haar by gauge invariance. Cut off smoothly when
any scaled off-tree log or any incident scaled face chord exceeds
$2R$, retaining the region below $R$ and the principal chart.
The lost mass is uniformly small at large $R$. At fixed $R,m$
the retained marginal density in the scaled coordinates has
bounded $L^1$ first derivatives uniformly at large $\beta$.
Indeed one such variation changes a link by $O(g)$, its incident
Wilson exponents by $O(R)$, and the collar logs by $O(g)$ because
all changed faces are now close to identity. The real log Pfaffian
variation is $O(g/m)$ by the single-link trace estimate in
[lines §1](lines.md), which used the exact inverse bound at
positive mass. The log Haar derivative is bounded and the
derivatives of the cutoff itself cost a fixed constant against
the uncut density. Unchanged faces require no derivative. The
weighted derivative integrates to the stated bound. Convolution
at a small radius $h$ therefore costs $C_{m,R}h$ in $L^1$ by
integrating translations of the derivative. At fixed $h$ the
convolutions are bounded, equicontinuous and compactly supported.
This gives total boundedness by finite nets, first with the
cutoff and then restoring its small error. The common weak limit
identifies the limit in variation. Undoing the same scaling and
independent tree rotations proves the marginal assertion, including
for bounded tests with no fixed modulus of continuity.

## 3. An auxiliary positive comparison

Take free spinors with the same mass, box and four spin seams,
using their full covariance $D_m^{-1} C$, and the pure gauge law
with the same $\beta,w$. We verify the spin sign. At a spatial
AP momentum $k$ set $B=\sum_{j=1}^3(1-\cos k_j)$,
$v_j=\sin k_j$, $x=\cos p_4$, $w_0^2=1+B^2+|v|^2-2Bx$.
With $\alpha=(1+m)/2$, $r=(1-m)/2$, $c=\alpha^2+r^2$,
$d=2\alpha r/c$, $u=(\alpha^2-r^2)/c$, the exact spin inverse is
\[
 \frac{\alpha}{c}+
 \frac r c\frac{u(x-B)-i\sum_j\gamma_jv_j-i\gamma_4\sin p_4}
                         {w_0+d(B-x)} .
\]
At $m=1$ there is only an onsite contact. Otherwise $B>0$ on
the spatial AP grid and $0<d<1$. The reciprocal scalar is a
positive integral of $(z-x)^{-1}$. With $z_*=(1+B^2+|v|^2)/(2B)>1$
the density above $z_*$ is
\[
 \frac{\sqrt{2B(z-z_*)}}{\pi[d^2(z-B)^2+2B(z-z_*)]} .
\]
If $B<z_*$ add the atom where $w_0(z)=d(z-B)$ of weight
$(B/w_0(z)+d)^{-1}$. Indeed with the principal square root
the denominator has strictly negative imaginary part in the
upper half-plane. On the real left of the cut it decreases,
is positive at one, and reaches $d(B-z_*)$ at the cut. Cauchy's
formula with the two boundary values gives the displayed jump
and the negative pole residue in the $x$ variable. The large
circle vanishes by reciprocal decay and the endpoint singularity
is at worst inverse square root. This verifies the representation.

For $l=t+t'-1$, $1\le t,t'\le T/2$, the reflected cross
contraction is the octet identity times $C$ and $C^\dagger$
on the two sides of the AP average of
$e^{-il p_4}(-\gamma_4)D_m^{-1}$. The constant drops since
$1\le l<T$. With $z=\cosh E$, summing the geometric images
with signs $(-1)^j$ gives
\[
 \frac1T\sum_{p_4}\frac{e^{-il p_4}}{z-\cos p_4}
 =\frac{e^{-lE}-e^{-(T-l)E}}{\sinh E(1+e^{-TE})}.
\]
Taking adjacent differences for $i\sin p_4$ gives integrand
\[
 \frac r c\frac{e^{-lE}(1+J/\sinh E)+e^{-(T-l)E}(1-J/\sinh E)}
                  {1+e^{-TE}},\quad
 J=-u\gamma_4(z-B)+i\gamma_4\sum_j\gamma_jv_j .
\]
The Hermitian $J$ satisfies
$\sinh^2 E-J^2=d^2(z-B)^2-w_0(z)^2\ge0$ on both the cut
and atom. Both time exponentials are products of half-time
vectors. Summing over spatial momenta with their plane-wave
factors preserves positivity. Wick ordering each half with
**all** its internal contractions is an invertible triangular
map commuting with reflection by temporal §2. Unequal Wick
degrees pair to zero. Equal degrees give cross determinants
since the block Pfaffian sign $(-1)^{l'(l'-1)/2}$ at degree
$l'$ cancels the reversal sign. All exterior powers are positive.

Take mirrored trees of the two halves joined by a single crossing
link at the near cut. Use the free Gaussian in the transported
common frame, retaining the true bounded coefficient functions
in the pure gauge integral. The auxiliary functional is gauge
invariant on the prescribed words because changes of the common
frame leave the free octet covariance invariant. Fix the crossing
links at the near cut to identity by independent negative boundary
gauge rotations, a product Haar change. The connector is now
identity and the two half arrays depend only on their own links.
The near crossing weight is the kernel
$\prod_e W_\beta(X_eY_e^{-1})$ on tangential links, positive
by finite §1. The far crossing kernel averages this one over
independent endpoint gauges of one argument. Simultaneous gauge
action is unitary on a Gram representation by kernel invariance.
Its Haar average is an orthogonal projection, so the far kernel
is positive as well. No second fixing deletes temporal holonomy.
The product with the spin Gram kernel and the identical internal
half weights proves positivity, including open colour indices
within a complete singlet and arbitrary bounded Borel coefficients.

## 4. Error and common subsequence

Hold $n$ and $m_n>0$ fixed. Choose patch trees as in §3 and extend
them to their respective halves without changing the patch paths.
In these frames every local covariance entry approaches the
corresponding free entry of the **same** box in mean absolute
difference as $\beta\to\infty$ with periods at least $\beta$.
Indeed use the positive-mass polynomial approximation in spectral
§5 with error chosen first. The finitely many paths closed by their
tree stems lie in a fixed enlarged nonwrapping patch, with adjoint
matrices approaching identity by §2. Spin signs agree by choosing
the seam outside the patch. All entries have bound $1/m_n$.
Finite Pfaffian expansion gives the same convergence for every
monomial in the patch. Changing the remaining gauge marginal to
pure then costs the variation of §2 times the fixed massive
minor bound. This estimates every bounded coefficient function
by its supremum, uniformly in the periods.

If the whole patch has $D=32\,\#\{\text{sites}\}$ spin-colour
coordinates, choose $\beta_n$ large enough that all per-monomial
comparison errors are at most $2^{-2D}e^{-4n^2}$. These thresholds
exist by the preceding uniform limits for a finite list. At any
field each coordinate coefficient of $P$ is bounded by its exterior
Euclidean norm, in turn bounded by $\|P\|_{m_n}$ by temporal §1.
Expanding the two halves and using §3 proves (1). No free gauge
approximation is left in its left side. The time-smearing and
translation estimates of temporal §2 hold unchanged on this window.

At fixed $n,\beta_n,m_n,T_n$ the full density of the gauge marginal
relative to probability Haar has entropy at most $C_n S^3T_n$.
After removal of the face peaks its numerator is at most one.
The denominator is at least $\exp(-C_n S^3T_n)$ by restricting
all links to one fixed sufficiently small ball and using
$p_m\ge m^{16S^3T_n}$. Pack $c_B S^3$ disjoint translates of
any given finite spatial link patch times the time circle.
As in tiles (4), marginal entropy is at most $C_n T_n/c_B$.
Its density $f$ therefore obeys
$\int_{f>H} f\le(C_n T_n/c_B+1/e)/\log H$. A degree-$b$ ordered
coefficient measure has density bounded by $m_n^{-b/2}f$ by
temporal §1. Diagonal extraction on countable dense continuous
tests, all monomials and an exhaustion of the spatial lattice
gives one subsequence. Every bounded Borel test is approximable
in Haar $L^1$ by bounded continuous tests with the same supremum
bound. Splitting at $H$ makes the resulting errors uniformly
small on the chosen subsequence, hence the same subsequence
works for every test. Uniform absolute continuity gives countably
additive marginals in the limit. Products and all temporal identities,
including gauge invariance, normalization, signed translations,
involution and the bound (1), pass by taking a common containing
patch. Norm completion follows by uniform approximation. This
fixed-spacing construction leaves the reflection comparison on
the calibrated continuum trajectory open.
