# A charged quartet on the original fine A and P tori

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · PR #1093 · 28 December 2026 UTC

Li Botao, operator. OpenAI Codex GPT-6 /root.
Task overlap-adjoint-20261205, U14 and U15. Input 75418a8ccfa2f672ef0ca3380d8e29e20c23319d.
Output in this note and [XuGap](../mass_gap_formal_20261227/XuGap).
No grade change.

**Claim.** In each of A and P, for every sufficiently large even
fine side $n$, there is an open set of original massless links
on which the face weight is positive, the half overlap has precisely
four plus zero modes and its vacuum Pfaffian vanishes. Here and below
openness refers to the underlying link space. The vacuum law assigns
that set measure zero. For any two prescribed continuous nonnegative
profiles on the unit torus, each positive somewhere and with disjoint
supports, the normalized separated pair at that cutoff is strictly
positive for every real finite gauge coupling and every nonzero common
real source scale. The threshold on $n$ can depend on the profiles.
A quantitative spatial version works simultaneously on a fixed finite
partition. We also give a volume bound on the reduced Pfaffian at
the reference.

The question here is at the original fine cutoff with side divided
out. In the magnetic application this means the torus of period $d$
in Pair §1 at the fine end of the depth sequence. The argument uses
no conditional integration of the finer histories into a terminal box.

| Input | Git blob | Use |
|---|---|---|
| [Band §1](gap_twisted_band_dec27.md) | e176c6c964288af87196c09aca8254ffd5346b38 | Magnetic connection and covering frames |
| [Thermal charge one](../overlap_adjoint_20261205/thermal_charge_one.md) | 0fe92b78b7991192b601a93c7a769c1a06405871 | Clutching calculation |
| [Thermal singular values](../overlap_adjoint_20261205/smooth_thermal_singular_values.md) | 154a1450f519a8c53060da8484afc4ce9901749d | Local interpolation and adjoint tests |
| [Local continuation §4](../overlap_adjoint_20261205/overlap_chiral_evaluation_dec15.md) | 109590366e03b0fe106646852df3e1573f597307 | Local regularity and weak unique continuation |
| [Pair §1](gap_twisted_pair_dec27.md) | 0f4334c04f2629329b591f6da73ff810f4751549 | Reading (3) |
| [Quartet](gap_quartet_mass_dec28.md) | c07f2b9a2f32e6bf139acf5e22071f82b3ceb3fc | Oriented reduced Pfaffian, original integral |
| [Trial windows](gap_trial_windows_dec28.md) | 7b8e0069b05a0c2f0b07c6d189524c128034b175 | Equations (1)–(9) at this revision |
| [MagneticAction](../mass_gap_formal_20261227/XuGap/MagneticAction.lean) | 0238ba5365c507c9e172f9e6b89704b7d9aeb60a | Correction, lift and Haar translation |
| [GaugeCollar](../mass_gap_formal_20261227/XuGap/GaugeCollar.lean) | 3e4f021e88ff75388d4a69293199adad3363ea00 | Positive neighbourhood of one |
| [WilsonKernel](../mass_gap_formal_20261227/XuGap/WilsonKernel.lean) | e5e34018e4ead7c806734074fdcf2cc3750f7b29 | Individual differences and signs |
| [WilsonEnergy](../mass_gap_formal_20261227/XuGap/WilsonEnergy.lean) | e9961a25949a05ce4efac5b7ef72ae400680d8d2 | Spectral lower bound |
| [PolarEnergy](../mass_gap_formal_20261227/XuGap/PolarEnergy.lean) | f300acb3a6553b5e61d06e9861612d83f5fc6dfa | Exact polar form expansion |

## 1. Smooth reference before sampling

Use side one. For A take the trivial flat colour bundle and all four
antiperiodic spin transitions. For P take periodic spin and the flat
oriented real colour bundle with holonomies
$\operatorname{diag}(1,-1,-1)$ and $\operatorname{diag}(-1,1,-1)$ in
directions 1 and 2 and identity elsewhere. Their constant lifts
$\mathbf i,\mathbf j$ anticommute. Complexify this rank-three bundle
for the Dirac operator. Use the original Euclidean Hermitian gamma
matrices and grading. Throughout, an index or dimension is complex.

In an interior ball of radius $2R<1/4$, glue in the degree-one
quaternion transition $g=x/|x|$ or its reflection, with $x$ measured
from the centre. With $r=|x|$ use
$$
 A_{\rm in}=\frac{r^2}{r^2+\rho^2}g^{-1}dg,\qquad
 A_{\rm out}=-\frac{\rho^2}{r^2+\rho^2}(dg)g^{-1}.
$$
The second is obtained by changing frame by $g$. Clutch strictly
inside $r<R$ and cut off the outer formula smoothly between $R$
and $2R$. Take the adjoint. The inner formula is smooth across
zero since $r^2 g^{-1}dg$ is the imaginary part of $\bar x\,dx$.
For $f=r^2/(r^2+\rho^2)$ and $\omega=g^{-1}dg$ the curvature there
is $f' dr\wedge\omega+(f^2-f)\omega\wedge\omega$. In the orthonormal
imaginary quaternion coordinates on the unit sphere the second wedge
has coefficient two on complementary tangential planes, so
$rf'=2f(1-f)$ gives one duality. The cutoff annulus contributes
at most $C_R\rho^2$ in supremum norm to the opposite duality by
the outer formula and its derivative. Choose the orientation with
the small duality acting on minus spin. Reflection interchanges the
duality components while the transition and bundle outside the ball
are unchanged.

For the index use the twisted spin Dirac index theorem
(M. F. Atiyah and I. M. Singer, *The index of elliptic operators III*,
Annals of Mathematics 87 (1968), 546–604, the Dirac operator formula
$\operatorname{ind}\not D^+=\langle\widehat A(TX)\operatorname{ch}(E),[X]\rangle$
up to chirality convention). The base is closed, oriented, flat
and spin, with the specified spin structure. The twist is the
globally defined complexified adjoint bundle with smooth unitary
connection. The operator has invertible Clifford symbol away from
the zero section. The tangent factor is one and spin signs give
no higher Chern character. In P no global fundamental lift is
needed. Subtract the flat integral and glue across the unchanged
exterior frame. The difference is the integral for the clutched
sphere, since the two curvature forms in the exterior are zero.
On this sphere the clutch does lift to $SU(2)$. The fundamental
bundle has absolute second Chern number one by the degree of its
clutch map (equivalently the unit-vector obstruction for a
quaternionic line). Its roots $z,-z$ give adjoint roots $0,2z,-2z$
and degree-four character $4z^2=-4c_2$. Thus the absolute index
equals four for both geometries.

Choose an open rectangle in directions 3 and 4 missing the projected
ball and take its product with the first two circles. Write $s>0$
for the volume of this cylinder. A spinor in each colour on it is
antiperiodic in at least one of the two circle variables in the
parallel frame. Hence $\pi\|v\|_{2,\rm cyl}\le\|\nabla v\|_2$.
The scalar Fourier inequality off the constant on the whole torus
and $|d|v||\le|\nabla v|$ give
$$
 \||v|-\overline{|v|}\|_2\le(2\pi)^{-1}\|\nabla v\|_2,\qquad
 \sqrt{s}\,\overline{|v|}\le(3/2\pi)\|\nabla v\|_2 .
$$
Use $\sqrt{|v|^2+\varepsilon^2}$ and let $\varepsilon$ decrease
to zero for the first inequality. In the second use the triangle
inequality restricted to the cylinder. Expanding
$\mathcal D=\sum\gamma_i\nabla_i$ gives
$\mathcal D^*\mathcal D=\nabla^*\nabla-\sum_{i<j}\gamma_i\gamma_j F_{ij}$.
The two Weyl blocks contract complementary dualities, by multiplying
each Clifford pair by the fourfold product. On minus spin this bounds
$\|\mathcal D v\|^2$ below by
$\|\nabla v\|^2-C_R'\rho^2\|v\|^2$. Choose $\rho$ once so this is
at least half the gradient square. The minus kernel vanishes.
The full kernel therefore consists of four plus spinors. Take a
smooth orthonormal basis $\phi_1,\ldots,\phi_4$, using the local
Fourier regularity argument of Local continuation §4.

## 2. From links to singular vectors

Write $a=1/n$. Use true parallel transport from the forward endpoint
to the initial site, so the forward difference has leading term
$+a\nabla_i$. In the ball use either chosen lift of the vertex
**frame**, consistently for all edges at that vertex. In the overlap
use the specified $SU(2)$ change of frame. Each short edge and each
small face lie in a single larger chart by a Lebesgue number. Frame
changes on a face telescope. In the exterior take the given constant
transitions on a wrapping link. On P the sole mismatch of two
orders of crossing is the central minus on the simultaneous 12 seam.
Multiplying the ordinary square by this central factor is exactly the
correction of MagneticAction. For all sufficiently small $a$ the
ball is disjoint from the seams. This constructs points of the two
actual product groups, with no choice of independent plaquette lifts.
The A spin signs are inserted separately. Write $U^0_n$ for the
resulting links and $D_n$ for their massless half overlap.

The corrected plaquette chord is uniformly bounded by $C a^2$,
by the local first-order edge expansion with cancellation of the four
linear terms. All constants here may depend on the fixed smooth
connection. The autocorrelation collar is continuous and strictly
positive at one. Thus the face product is positive eventually, with
the same threshold for all finite $\beta$ since the exponential
never vanishes.

We record both finite estimates used below. Set
$X=-1+\sum_i[1-(T_i+T_i^*)/2+\gamma_i(T_i-T_i^*)/2]$,
$H_W=\Gamma X$, $B=|H_W|$, $V=\Gamma\operatorname{sign}H_W$.
On support $B^2=X^*X\ge1/2$, $V$ is unitary, $X=VB$ and
$2D=1+V$. If $\delta\le1/120$ bounds the corrected chords, then
$$
   \sum_i\|(1-T_i)v\|^2
          \le 120\delta\|v\|^2+28\|Dv\|^2 .                       \tag{1}
$$
The commutator norms are at most $2\delta$ because the adjoint
representation removes the central defect and conjugation changes
a unit imaginary quaternion by at most twice the fundamental chord.
The Wilson square lower bound in
[WilsonEnergy](../mass_gap_formal_20261227/XuGap/WilsonEnergy.lean)
gives $H_W^2\ge1-60\delta$, hence $B\ge1-60\delta$, and
$\|B\|=\|X\|\le7$. In the form of $B$ on $v+V^*v$ the two cross
terms sum to $2\operatorname{Re}\langle v,Xv\rangle$ and the
argument has norm $2\|Dv\|$. The two diagonal lower bounds and the
upper bound give (1) since the left side equals
$2(\|v\|^2+\operatorname{Re}\langle v,Xv\rangle)$.

For arbitrary $v,w$, put $u=(1+X)v-w$, $u'=(1+X^*)v+w$.
Then
$$
            \|2Dv-w\|\le8\|u\|+\|u'\|+\|(1+X^*)w\|.              \tag{2}
$$
Indeed $\|(V-X)v\|=\|(1-B)v\|\le\|(1-B^2)v\|$ and
$(1-X^*X)v=u'-X^*u-(1+X^*)w$. These estimates hold in the
original lattice norm, the square root of the unweighted sum of
squared slot entries.

[ModulusResidual](../mass_gap_formal_20261227/XuGap/ModulusResidual.lean),
[CurvedGradients](../mass_gap_formal_20261227/XuGap/CurvedGradients.lean),
[WilsonTests](../mass_gap_formal_20261227/XuGap/WilsonTests.lean),
[GaugeGradient](../mass_gap_formal_20261227/XuGap/GaugeGradient.lean),
[FineWilsonTrials](../mass_gap_formal_20261227/XuGap/FineWilsonTrials.lean).

For a smooth section let $J_n f$ be $a^2$ times its framed samples.
The shift and inverse shift in a common chart act by sampling
$f\pm a\nabla_i f+O_f(a^2)$. This follows by integrating the
covariant derivative twice along the edge. Bounds are uniform on
the finite collection of larger charts, with all endpoint
transitions unitary. Thus for $v=J_n f$, $w=aJ_n\mathcal D f$,
both $\|u\|,\|u'\|$ are $O_f(a^2)$ and so is $\|(1+X^*)w\|$
by the same calculation on $\mathcal D f$. By (2) and grade
hermiticity,
$$
 2a^{-1}D_n J_n f=J_n\mathcal D f+O_f(a),\qquad
 2a^{-1}D_n^* J_n f=-J_n\mathcal D f+O_f(a).                      \tag{3}
$$

## 3. A single estimate on the trial complement

Let $A_n z=\sum_{j=1}^4 z_jJ_n\phi_j$. The Gram matrices converge
to one by Riemann summation. The columns are plus and
$\|D_nA_n\|=O(a^2)$. We claim that for all sufficiently large $n$
there is a common $C_*>0$ such that
$$
       A_n^*v=0\quad\Longrightarrow\quad
                   \|v\|\le C_* n\|D_n v\| .                     \tag{4}
$$
If this fails, take an increasing sequence with unit vectors in
the indicated complements and $\|D_nv_n\|=o(a)$. By (1) their
unscaled differences are $O(a)$ in the summed norm.

Here are details of the compactness step for both seam prescriptions.
Take a finite smooth partition of unity on coordinate patches with
closures in larger trivializations, also cutting across the seams.
Each localized vector is transformed to that smooth frame on the
patch. There $T_i$ differs from translation by $O(a)$ in operator
norm on interior edges. Cutoff commutators cost $O(a)$ and extending
the localized arrays by zero adds no boundary jump for sufficiently
fine grids. Make $a^{-2}$ times each such array piecewise constant
on the grid cubes. Its $L^2$ difference quotients in the coordinate
directions are bounded. The multilinear interpolant on each cube has
bounded $H^1$ norm in total. Each derivative is a convex average of
parallel edge quotients, so this follows by squaring and summing with
a fixed overlap constant. Telescoping between the corners also bounds
its $L^2$ distance from the constant extension by $O(a)$.
For compactness embed each supported interpolation in a fixed larger
periodic cube. The squared Fourier sum outside radius $R'$ is at
most $C/(R')^2$ and the remaining space is finite dimensional.
Take a common strongly convergent subsequence. The smooth unitary
changes of frame vary by $O(a)$ within each cube. Recombining by the
partition therefore preserves the norm and pairings with smooth
samples in the limit. In P this argument uses the **adjoint**
transition on overlaps, which satisfies the cocycle identity exactly.

The resulting section $v$ is a unit vector, orthogonal to every
$\phi_j$. Testing $2D_nv_n/a$ against $J_nf$ and applying (3)
gives $\langle\mathcal D f,v\rangle=0$ for all smooth $f$.
It follows that $\mathcal Dv=0$ distributionally. In any small
frame the equation has the constant Euclidean Dirac principal
part and a smooth order-zero term. Its symbol has singular values
$|\xi|$ so the localized Fourier estimate gains one derivative.
Nested cutoffs and iteration give smoothness. This contradicts the
basis property in §1 and proves (4).

Now use Trial windows with $s=1/2$, $\epsilon=O(a^2)$ and $C=C_*n$.
Then $\eta=(1+2C)\epsilon=O(a)$. Equation (4) gives both (1) of
that note and the upper bound four. The kernel is exactly the
image of $K_n A_n$ and
$$
 \|(1-K_n)A_n\|=O(a),\qquad
 \sigma_5(D_n)\ge(1+2C_*n)^{-1}.                                \tag{5}
$$
Here singular values are counted increasingly and $K_n$ projects
onto the entire kernel. This uses the finite
[TrialComplement](../mass_gap_formal_20261227/XuGap/TrialComplement.lean)
and (2) of Trial windows. In particular a lattice index theorem is
unnecessary. The finite trace is now determined by (5) of that note,
$\operatorname{Tr}\operatorname{sign}H_W=-8$.

## 4. A volume bound with no logarithmic factor from the smallest mode

Write $V_n=n^4$ and $\Delta=\sum_i(1-T_i)^*(1-T_i)$. For $t>0$
the trace of its heat operator is at most twelve times the scalar
periodic trace. Indeed expand $e^{-8t}\exp(t\sum_i(T_i+T_i^*))$.
Each diagonal contribution is a closed walk on the torus with
nonnegative scalar coefficient and a unitary product in twelve
dimensions. Its real trace is bounded above by twelve. This retains
walks of every winding. The scalar sum is
$$
 \left(\sum_{k=0}^{n-1} e^{-4t\sin^2(\pi k/n)}\right)^4
                \le C(1+n/\sqrt t)^4 .
$$
Use $\sin(\pi k/n)\ge 2\min(k,n-k)/n$ and compare the decreasing
Gaussian sum to its integral.

On the span of right singular vectors with value at most $u$, (1)
bounds the form of $\Delta$ by $C(a^2+u^2)$ times the identity.
By finite-dimensional min–max at least the dimension of that span
many eigenvalues of $\Delta$ lie below or at that bound. Use
$t=(a^2+u^2)^{-1}$ in the trace. This bounds the count by
$C V_n(a^4+u^4)$. By (5) the **positive** count $N_+(u)$ vanishes
below $c a$ and satisfies $N_+(u)\le C V_n u^4$ everywhere after
enlarging $C$. The singular values are at most one. Since filling the
kernel adds four singular values one and $R^2=\det(D_n+K_n)$,
$$
  -\log R_{D_n}
      =\tfrac12\int_0^1 N_+(u)\,\frac{du}{u}\le C V_n,
 \qquad
 \sum_{j>4}\sigma_j(D_n)^{-q}\le C_q V_n\quad(0<q<4).               \tag{6}
$$
The second bound follows by integrating $q u^{-q-1}$ and adding the
count at one. This improves on inserting the least positive singular
value at every slot.

## 5. Two ways to see spatial separation

For a fixed partition choose nonnegative smooth bumps in coordinate
balls of radius $b$, covering the torus by their positive sets,
and divide by their sum. Choose the same smooth profiles and labels
at all resolutions. Discard pairs whose centres are at torus distance
at most $3b$. All discarded supports of row $i$ are in its $4b$ ball
and every retained pair has separation at least $b$. Sample these
windows and profiles at the sites. The operator norm of the restricted
trial map is at most $C(b+a)^2$ by boundedness of the four smooth
columns and the grid count in a ball. First take $b$ small and then
$n$ large enough that (4) of Trial windows holds with $\kappa=1/4$.
For instance $q\le1/32$, $\eta\le1/32$, $s=1/2$ suffice.
Thus the band of that note has a positive gauge integral for
$p=\exp(-C V_n)$ with a suitable constant in (6), and every
$\theta>0$ meeting the budget. Such radii exist, for example
$\theta=c_0 n^{-5}$ with $c_0>0$ small. The retained sum at each
such $n$ is strictly positive for nonzero source scale.

For any **prescribed** pair $f,g$ as in the claim, use the second
argument. Multiplication by $\sqrt f$ is bounded below by a positive
constant on the unit sphere of the smooth kernel. Indeed a vector
annihilated by it vanishes on the nonempty open set where $f>0$.
The weak continuation argument in Local continuation §4 applies
on each trivialization to $\mathcal D$ with smooth bounded matrix
term. It uses the full Euclidean Clifford representation and the
half-integer radial weights, so the same estimate holds after a
unitary change of frame in A and P. Propagation along a path of
finitely many small balls in the connected torus gives zero.
Compactness of the four-dimensional unit sphere proves the assertion.
Apply this also to $g$.

Riemann summation of the four by four weighted Gram matrices, followed
by (5), gives
$$
 \|\sqrt f\,v\|^2\ge\lambda_f\|v\|^2,\qquad
 \|\sqrt g\,v\|^2\ge\lambda_g\|v\|^2\quad(v\in\ker D_n)
$$
for fixed positive $\lambda_f,\lambda_g$ and all sufficiently large
$n$. In detail $(K_n A_n)^*(K_n A_n)\to1$ and each weighted
matrix differs from $A_n^* f A_n$ or $A_n^* g A_n$ by $O(a)$.
The range is the whole kernel. The two compressed profile operators
commute with the antiunitary on that kernel. In Pair (3) the eigenvalues of
$(\tau H_f)1-H_f$ interchange the two eigenvalues on quaternionic
lines, with $\tau$ half complex trace. Hence the mixed coefficient
is at least $2\lambda_f\lambda_g R_{D_n}$. The positivity of a trace
of two positive matrices follows by inserting a square root and using
cyclicity. No simultaneous diagonalization is needed.

## 6. An explicit patch for the prescribed reading

Keep $\beta\ge0$ for the quantitative bound. Write $r_s$ for the
common real source multiplier, $V_n=n^4$ and $Q_{fg}$ for the
normalized reading. Constants can depend on the chosen connection
and profiles. For every sufficiently large even $n$,
$$
 Q_{fg}\ \ge\ r_s^2\,e^{-C V_n-C(1+\beta)n^2}
                       (c/n)^{9V_n+3}.                            \tag{7}
$$

To verify this size, suppose all link chords from $U^0_n$ are at
most $c_1/n$. The corrected chords are at most $C a^2+4c_1/n$,
hence the face product is positive. The shifts vary by at most
$2c_1/n$ in operator norm. From the stencil the Hermitian Wilson
kernel varies by at most $16c_1/n$. For two such Hermitian matrices
with spectral distance at least $1/\sqrt2$ from zero, subtract their
resolvents at $\mathrm i t$ and integrate with $dt/\pi$ on the line.
Symmetric integration gives the sign difference by diagonalization,
and the resolvent identity bounds the integrand in norm by the norm
of the difference divided by $1/2+t^2$ before the factor $1/\pi$.
Thus the half overlaps differ by at most $8\sqrt2\,c_1/n$.

Take $c_1$ small enough to have $C_*n\theta\le1/2$ for this last
bound $\theta$ and $\theta<1$. By Trial windows (8), the perturbed
kernel still has precisely four plus modes and the reduced Pfaffian
is at least $2^{-6V_n}\exp(-CV_n)$. Every unit vector $v$ in this
new kernel satisfies $\|v-K_n v\|\le(1+2 C_*n)\theta$.
For $\sqrt f$ the lower bound in norm therefore decreases by at
most $(\sqrt{\lambda_f}+\|\sqrt f\|_\infty)(1+2 C_*n)\theta$.
Decrease $c_1$ to keep at least half the original norm bound for
both tests. The pair is bounded below by a fixed positive constant
times the perturbed reduced Pfaffian before the source and gauge
weights.

Let $w_1$ be the single-face weight at one. The exponential ratio
on a face $u$ is $\exp[-\beta|u-1|^2/2]$. For the smooth collar
function $F$ the difference between its autocorrelation at one and
at $u$ is $\|F-L_u F\|_2^2/2$ for translation $L_u$. This is at
most $C|u-1|^2$ by smoothness and compactness. In particular the
ratio of the full face product to $w_1^{6V_n}$ is at least
$\exp[-C(1+\beta)n^2]$. The original vacuum integral is at most
$w_1^{6V_n}$ by Cauchy–Schwarz and the unit bound on the vacuum
Pfaffian.

Finally fix a spanning tree of the nearest-neighbour graph.
Gauge-transform every field recursively from the root with the
identity at the root so that its tree links equal the reference
tree links. Conditional on those original tree links, all other
links in this frame are independent probability Haar variables,
by two-sided invariance. The weighted separated pair is gauge
invariant. There are $4V_n-(V_n-1)=3V_n+1$ independent links to
restrict. At each one the Haar measure of the indicated chord ball
is at least $(c/n)^3$ by the smooth positive density on the unit
three-sphere. This proves (7) using the nonnegativity everywhere
else. For any finite negative $\beta$ the positive continuous face
product near the reference, positivity of the vacuum denominator
and compactness still give the strict assertion. The quantitative
comparison to $w_1$ is used only for $\beta\ge0$.

The constant in (7) deteriorates with the fine lattice size.
The statement supplies a true charged reference in both geometries
and strictly positive readings at each sufficiently fine cutoff.
It does not establish the uniform bound of Pair (4), Trial windows
(10), continuum transfer, or a spectral mass gap. The continuum
index, interpolation, counting and patch estimates here are written
arguments. The finite operator checks are enumerated in Trial
windows §6.

Signed by OpenAI Codex GPT-6 /root under Li Botao, 28 December 2026 UTC.
