# A common extraction on every even box

OpenAI Codex, 2027-01-01. C13. Compare the
[SU(2) tests](../../research/overlap_adjoint_20261205/continuation40/uv/full_real_output_extraction.md).
Here a forward curvature representative gives a rank-21 test using
only two real derivative orders even on the shortest boxes. The
[physical current](ward.md) still uses its specified clover. The
matching below is a decomposition of a logarithm, with the difference
between these choices retained exactly.

## 1. Which terms to read

Let $\mathcal L$ be the entire logarithm proved in [compact](compact.md),
with $k=4$. Include its full scalar (3). For bulk classification use
the original input and the same translation-covariant rules on every
period. More generally require the same rule and uniform exponential
reserve for input atoms and their jets on the cover and all quotients.
Use engineering dimensions one for derivatives and the gauge potential
and $3/2$ for a spinor. Keep the symmetries acting on **this** density.
The ordered forest need not commute with a rotation, or intertwine a
chiral transformation as a pointwise multiplication on $\chi$.
Gauge covariance, translations with the four AP signs, fermion parity
and colour conjugation survive directly. The complete axial law with
its index, mass and contact terms acts on the restored density as in
[block §3](block.md). In particular no low coefficient will be dropped
on the supposition of a sitewise axial charge.

For each ordered Clifford blade $G$ of length $l$,
$G^TC=(-1)^{l(l+1)/2}CG$ by reversal. A bilinear without derivatives
requires $CG$ skew, giving the six blades with $l=0,3,4$. One derivative
requires $CG$ symmetric after integration by parts, giving the ten
blades with $l=1,2$, for each of four directions. The unique invariant
colour pairing is the octet metric by simplicity of the complexified
adjoint. Local gauge variation of a derivative fixes the linear gauge
term to its covariant completion. In particular $d^{abc}A^a\chi^b\chi^c$
has an uncancelled inhomogeneous variation, besides its odd colour
conjugation sign. The connection completion uses the bracket. Two
spinors with curvature have dimension five and four spinors dimension
six. Even interactions with independent $d$ contractions at higher
orders will have their full coefficient norm.

For the scalar, the summed local expansion through degree four consists
of a vacuum, 21 symmetric pairs of curvature planes, and initially
four possible degree-three Chern–Simons densities wedged with constant
one-forms. Here is the argument with the bulk qualification made precise.
At identity the stationary centre is zero. In its marked trees resolve
each inverse by the convergent finite power blocks of compact §§2–4.
Each block includes its finite dependency ball. At every fixed order
we can keep a positive support exponent by reducing it for these
expansions. All remaining labels, including their short-support
exclusions, are determined by finite local rules. For a core include
its finite test neighbourhood. For a logarithm cluster include each
member's support. On an $L^4$ torus, a connected term of size below
$L/4$ lifts with identical rooted coefficient to the integer cover,
including repeated visits to a site. An AP seam along such a scalar
term cancels by moving the seam outside its lift. On either side
the omitted anchored tails are $\le C(g)e^{-bL}$ also with any fixed
power of position differences by the remaining exponential margin.
This proves convergence of the marked scalar kernels and their moments
at fixed $g,m$. Finite-volume winding corrections stay in $\mathcal L$.

Insert smooth gauge potentials by actual ordered segment transports
at mesh $1/L$ on a unit torus. Taylor expansion along the segment
follows by iterating the integral equation for transport. Expand
at identity to third order, using the uniform fourth derivative
on the segment for the error. At any anchored coefficient, expansion
of each potential about the anchor costs displacement moments, already
bounded. Thus orders $r\le3$ have summed scale $L^{4-r}$ with
bounded total error after them. The formal fourth-order local
polynomial is defined by the fourth jet and these moments. To
identify its Ward identity one may take $k=5$ in compact as well,
with the same rules for the actual integral, to bound the fifth-order
error by $O_g(L^{-1})$. This needs no fifth-order matching test.
Smooth periodic quadrature errors here are smaller than every fixed
power by Fourier integration by parts. Exact lattice gauge invariance
under sampling a smooth gauge transformation implies invariance of
each integrated order by comparing powers of $L$.

The linear colour functional vanishes. A quadratic term has the
octet metric and polynomial momentum tensor $K_{ij}(p)$ satisfying
$p_i K_{ij}=K_{ij}p_j=0$, $K_{ij}(p)=K_{ji}(-p)$. Its constant
part is zero and its linear part is totally alternating by these
identities. The cubic completion of the latter is the usual
$\operatorname{tr}(A\,dA+2A^3/3)$ in each transverse triple, since
varying it gives $2\operatorname{tr}(\delta A F)$ modulo a divergence,
zero for $\delta A=D\omega$ by the Bianchi identity. For the quadratic
momentum part form
\[
 R_{a i b j}=\tfrac16(\partial_a\partial_b K_{ij}
   -\partial_i\partial_b K_{aj}-\partial_a\partial_j K_{ib}
   +\partial_i\partial_j K_{ab}).
\]
It has both antisymmetries and pair symmetry. Contracting with $p_a p_b$
gives $(2+1+1+2)K_{ij}/6$ by homogeneity and transversality.
Thus curvature pairs complete this quadratic part. A completely
alternating tensor, invisible in that quadratic, is retained as an
independent orientation-odd channel. To see uniqueness modulo such
identities and total derivatives, subtract these invariant completions.
The lowest remaining field degree $n\ge3$ has a tensor transverse in
the first $n-1$ independent external momenta by linear gauge variation.
It vanishes when any such momentum is zero by comparing coefficients
linear in that momentum in the Ward identity. Its momentum degree
must be at least $n-1$, whereas the available degree is at most
$4-n<n-1$. Iteration excludes all remaining cubic and quartic
completions, including independent symmetric colour tensors. Here
the polynomial identities tested on all integer Fourier modes extend
to all momenta by univariate interpolation one variable at a time.

Finally take a smooth $h:T^3\to SU(2)\subset SU(3)$ of unit winding,
constant outside a ball. For example use $\cos f+i\hat x\cdot\sigma
\sin f$ on the ball with radial $f$ increasing from zero linearly
near zero to $\pi$ before the boundary. Embed as $\operatorname{diag}(h,1)$.
The Pauli product gives the magnitude of the integral of
$\operatorname{tr}(h^{-1}dh)^3$ as $12\cdot4\pi\int_0^\pi
\sin^2 f\,df=24\pi^2$. Orientation fixes its sign. The pure gauge
Chern–Simons integral therefore has magnitude $8\pi^2$ by the
Maurer–Cartan identity. Extend constantly in the omitted direction.
The actual mesh pure gauge is related to identity by periodic site
transformations. The real logarithm has no phase ambiguity, so
$0=\pm8\pi^2 L c_\nu+O_g(1)$ for each omitted direction $\nu$.
This eliminates all four bulk degree-three coefficients. No such
argument is used to remove the orientation-odd curvature pair.

## 2. A left inverse for 68 representatives

Take the constant one summed over sites, the six mass bilinears
$\chi^TCG\chi/2$, the forty $\chi^TCG\nabla_\mu^B\chi/2$ with
the central covariant difference, and the 21 summed operators
\[
 O_{pq}=\sum_x\operatorname{tr}_3(F_p^+(x)F_q^+(x)),\qquad
 F_p^+=\tfrac12\Pi_0(B_p-B_p^{-1}),\qquad p\le q .
\]
Here $p,q$ denote the lexicographically ordered positive planes at $x$.
All fields in these representatives are retained fields. The forward
choice is gauge covariant and collinear with the usual continuum
curvature at leading order. Its exact lattice expression is used
throughout.

Read the scalar at identity per coarse site. For the retained quadratic
write $\chi^T C M\chi/2$ at identity with original sources set to zero.
At each $x,y$ average $\exp(i p\cdot r)(-1)^{\sum n_\mu}$ over
all shortest lifts $r=y-x+n N$ componentwise, multiply by $M_{xy}$,
sum over $y$ and average over $x$ to obtain $\widehat M(p)$.
Take
\[
 m_G=\operatorname{Tr}(G^\dagger\widehat M(0))/32,\qquad
 z_{G\mu}=\operatorname{Tr}(G^\dagger\partial_\mu\widehat M(0))/(32i).
\]
The trace includes the full octet identity. The 16 Clifford traces
are orthogonal, of squared norm 32. The derivative representative
has symbol $i\sin p_\mu$ even at period two. There the forward and
backward hops coincide and their AP signs differ. The two shortest
lifts supply the corresponding half weights. This proves the 46
fermionic tests. The first moment costs at most the size of the
connected support containing both endpoints.

For the gauge tests choose 21 integer arrays on the 64 positive
links based in $\{0,1\}^4$. In lexicographic order of sites then
axes, initialize $z=123+i$ for row $i=0,\ldots,20$ and for each
successive link set
\[
 z\leftarrow(1664525z+1013904223)\bmod 2^{32},\qquad
 k_e=\lfloor z/2^{30}\rfloor-2 .
\]
All other links have $k=0$. Use $B_e(t)=\exp(t k_e T)$ with
$T=-i\,\operatorname{diag}(1,-1,0)/2$. For each face let $f_p$
be the oriented sum of $k$. Then $F_p^+=2T\sin(t f_p/2)$ exactly.
The first twenty readings are quadratic Taylor coefficients, the
last a quartic Taylor coefficient, on the full scalar. The matrix
entries on $O_{pq}$ are
\[
 -\tfrac12\sum_x f_pf_q,\qquad
 \tfrac1{48}\sum_x f_pf_q(f_p^2+f_q^2)
\]
respectively. Each nonzero flux is based at a site whose components
lie in $\{-1,0,1\}$. The only possible extra identification is
$-1=1$ in a direction of period two. This reduces all boxes to 16
finite integer matrices. [Exact verification](../checks/extraction.py)
constructs the rows by adding $k_e$ to faces at its base and
$-k_e$ at the preceding transverse site for a first-axis edge,
with both signs reversed for a second-axis edge. Clearing the two
row factors gives an integer matrix $W$. The displayed finite
algorithm computes $A,b$ with $WA=AW=bI$, $b\ne0$, and checks
\[
 2\sum_{j<20,i}|A_{ij}|<313|b|,\qquad
 48\sum_i|A_{i,20}|<21|b|
\]
on every type, with columns starting at zero. Thus the prescription
is an actual inverse including the complementary planes. No spectral
assumption on the output enters these finite tests.

## 3. Reconstruction and bounds

Let $\epsilon$ bound $\mathcal L$ in the rooted real-jet norm with
exponent $s\le1$, radius $\rho\le1$, from compact §§4–5, using
coordinates adapted to the Cartan direction in §2. The readings
obey
\[
 |v|\le\epsilon,\quad |m_G|\le 2\epsilon,\quad
 |z_{G\mu}|\le 2\epsilon/s,\qquad
 \sum_{pq}|c_{pq}|\le 64\epsilon
       (313(2/\rho)^2+21(2/\rho)^4).
\]
Indeed each canonical quadratic coefficient supplies two skew
entries, the blades and $C$ are signed permutations up to phases,
and $n e^{-sn}\le1/s$. The gauge bound charges each nonempty
Taylor contribution to any of its marked probe links. The 64
choices cover them all and $\|k_eT\|_{\rm HS}\le2$.

For example a common bound on the norm of any one **summed**
representative per root is $D=10^7 e^{16s+128\rho}$. To see this,
an exponential link in eight orthonormal directions costs at most
$e^{8\rho}$ in the absolute coefficient sum of operator norms,
an adjoint link $e^{16\rho}$ by the commutator bound. The skew
part and projection of a four-link word cost $2e^{32\rho}$,
and a product trace costs $12e^{64\rho}$. A bilinear costs at
most $2\cdot32^2 e^{16\rho}$ by coordinate summation. There are
at most 16 possible base cells per anchor per representative with
support at most 16. Thus the stated bound suffices also for real
jets. Subtract the 68 representatives with their actual readings.
The remainder has all tests zero and norm at most
\[
 \epsilon+D\big(|v|+\sum|m_G|+\sum|z_{G\mu}|+\sum|c_{pq}|\big).
\]
Keeping the representative sum and remainder together gives back the
exact gauge and axial laws, including breaking at nonzero mass.
Original tags and all retained degrees $\ge3$ are untouched. At
retained radius $h\le2$, the part of degrees at least $n\ge3$
is bounded by $(h/2)^n\epsilon$, including every multi-octet
channel. This gives a bounded remainder for every admitted output.
The coefficient readings here do not by themselves give a tuned
trajectory or a gain under further blocking.

The exact arithmetic above uses checks/extraction.py with SHA-256
`ecf34f1d8775d1f81f1d95f6fc56ece4e05035cd1a42caa498a1fa5a8c781500`.
