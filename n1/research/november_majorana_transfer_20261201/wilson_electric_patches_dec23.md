# The signed Wilson face law on cylinders of unbounded aspect ratio

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14
and C18 at D01–D04. Human operator Li Botao. OpenAI Codex GPT-6
/root, 23 December 2026 UTC. [Target and input](wilson_electric_time_target_dec22.md).

Use the physical cylinders of [static estimates §1](wilson_electric_cylinder_dec23.md)
and its (1). No sharp pair estimate or trial will be needed
below. The spacetime volume in sites is $V=L_1 N^3$. We prove
the gauge part of the [patch limit (1)](../joint65_20261211/wilson_patch_limit_dec12.md)
on any **fixed** patch in a lift, uniformly for these lengths
and masses. Thus for an invariant polynomial of fixed degree
and bounded coefficients in link entries, conjugates and
scaled based face differences $\sqrt\beta(U_f-1)$, set the
unscaled links to identity and put
$-{\rm i}\boldsymbol x_f\cdot\boldsymbol\sigma$ in the scaled
differences. Here $\boldsymbol\sigma$ are the Pauli matrices.
Take centered Gaussian readings of the three real colors
of $\boldsymbol x$ with independent colors and one-color
covariance the orthogonal curl projection on $\mathbb Z^4$
in the Euclidean counting metric. Use each oriented incidence,
including reversals. The error in expectation tends to zero.
The assertion includes multiplicities and shared transitions.

## 1. Two positive measurements

Write $q_{0,f}1-{\rm i}\boldsymbol q_f\cdot\boldsymbol\sigma=U_f$,
$E_f=1-q_{0,f}$. Use the spatial-face thermal distribution
and the kinetic distribution $Q$ of a doubled bond spin $l$
in [all periods §1](../joint65_20261211/wilson_all_periods_dec12.md),
blob **8440d56b7047d69a404e39a63de49972ff562650**.
For some $c>0$,
$$
 \boxed{\displaystyle
 \mathbb E_{\rm slice} e^{c\beta E_f}
        +\mathbb E_Q e^{c l\log(1+l/\beta)}\le C .}                  \tag{1}
$$

Use slabs of **six** sites in every direction. The numbers
of slabs are even since $12\mid N$ and $N\mid L_1$.
Choose one translated mark per cell at offset two on each
axis. For spatial marks take the event $E_f\ge r$ and
$p=e^{-\beta r/2}$, $0\le r\le2$. For kinetic marks take
$l\in S$ with $p=\sum_{l\in S\ {\rm doubled\ spins}}
(l+1)^2\lambda_l(\beta)$, where
$\lambda_l(\beta)=2e^{-\beta}I_{l+1}(\beta)/\beta$ and
$I_{l+1}$ is the modified Bessel function. For the sum $H$
of the commuting event projections on one marked layer let
$y=\log(1+t)$, $t>0$. Put $T_*$ equal to the positive
single-step transfer in the respective centering of all
periods §2. Then
$$
 Z_1(t)=\operatorname{Tr}
     (e^{yH/2}T_*^6e^{yH/2})^{N/6},\qquad
 \frac{V}{6^4}\Pr(\text{event})\,y\le \log[Z_1(t)/Z_1].
$$
This is the same Schatten convexity as there, applied to
$T_*^3 e^{yH/2}$ in exponent $2N/6$ and differentiated at
zero. Choosing only every sixth layer is allowed by translation.

Expand the $V/6^4$ factors. A selected kinetic event replaces
the corresponding central kernel by one of modulus at most
$p$, since the character is bounded by its dimension.
For each subset use [thermal reflections §§2–3](../joint65_20261211/wilson_thermal_tails_dec12.md)
in the four directions. With $n_i$ the number of slabs
on direction $i$, the trace Hölder powers are $n_i$ and
the reflected products use $n_i/2$ copies of the absolute
square. Each seam parity has norm one. All marked faces
are interior in all four directions. A reflected occurrence
has offset two or three along its edges and two or four
transversely. Hence marks in a repeated pattern have
transverse distances at least two, and, for each removed
kinetic face, its opposite neighbor and four lateral
faces of a transverse unit cube are present. The chord
triangle and bounded multiplicity give at least $1/11$
of the original action as in all periods §2. For selected
spatial marks leave half the action. Each repeated pattern
lives on the **same rectangle** at all-antiperiodic spin.
The empty pattern gives $Z_4$. A selected pattern costs
at most $Z_4 e^{C V} p^{V/6^4}$ by the canonical volume
comparison and pure coupling change there. In particular
the volume cost here is charged only to occupied cells.

Put $M=V/6^4$. Each original cell contributes to power
$1/M$ and [the seam comparison (1)](wilson_signed_pressure_dec12.md)
costs $C V/N$ in log. The binomial sum gives
$$
       \Pr(\text{event})\log(1+t)\le
                          \log(1+C't p)+C''/N .
$$
At $t=1$ this gives an exponential tail in $\beta r$,
using $\beta=4\log N$ and $r\le2$. For $S=[j',\infty)$
on the labels, $1\le j'\le A\beta$ with any fixed $A$,
the reference bound of all periods §2 gives
$4\exp[-j'\log(1+j'/\beta)/16]$ and the $1/N$ term is
at most $\exp[-j'\log(1+j'/\beta)/(4A\log(1+A))]$.
Beyond a sufficiently large $A\beta$ use the stronger
tile estimate [screening (24)–(29)](../wilson_physical_flux_current/screening.md)
with [the signed extension §4](../joint65_20261211/wilson_thermal_tails_dec12.md).
Its geometry on these rectangles is checked in
[cylinder passage §1](wilson_cylinder_passage_dec22.md),
blob **ee0d8c331657ff1e458964cc3f30173f2fad8ed3**.
Here we use the tile tail itself before weakening its
exponent to a linear one. Integration proves (1).

## 2. Bounded marked intervals

We use the boundedness in [two ends (1)](wilson_two_ends_dec22.md),
blob **5afb746fe3d3e1cb9a34e005b83a7e6ea09f5bc3**, as follows.
Each end has fixed time width and a fixed number of scaled
faces, possible site gluino rows and unscaled transports.
There may be one unmarked temporal line between them carrying
one adjoint. For any fixed length of this line and fixed
spatial path lengths, the upper limit in $N$ of the absolute
**integrated** reading is bounded independently of these
lengths. It can depend on the widths, degrees, number of
paths and row bounds. A single end is allowed.

Here are the uniformity checks for the argument there.

* The two inputs in [mixed moments (4)](../joint65_20261211/wilson_mixed_moments_dec12.md)
  follow from (1) on each bond and the bounded number of
  differentiated bonds. In particular on $l\le\beta$ the
  kinetic exponent dominates $c l^2/\beta$, and above
  $\beta$ it dominates $c l$. The interpolation there acts
  on one vector of the full Fock space. Differentiation
  uses only the incident spatial faces and the two-row
  coherent insertions on each hit bond. Their relative
  bounds use $B_m\ge1+m$ and no inverse of the spacetime
  matrix. The walk sums in (8)–(10) there use at most six
  oriented spatial hops per site, with total ratio
  $3/(4+m)<1$. All remain valid if paths wrap the long
  direction. Generated walks have an exponential tail in
  their length before any sum over spatial displacements.
* For the kinetic replacement in two ends §§2.1–2.2 the
  band and the high shell are tested **only** on active
  bonds. The union bound in its (3) uses (1) above and
  their count. The sum of their degrees is at most
  $C(1+H'+D_0\log\beta)$ with $H'$ the supplied path
  length and $D_0$ the fixed generated-walk cutoff constant.
  For $H'\le C_0\beta^{1/100}$ its squared degree divided
  by $\sqrt\beta$ times $1+\log\beta$ is $O(\beta^{-2/5})$.
  Thus the marked-bond expansion there, with its common
  polynomial on every term of a crossing subtraction, still
  gives arbitrary inverse powers of $\beta$ in the error.
  Every surviving crossing difference costs at most one
  after at least one derivative. Unscaled steps only enter
  through marked occurrences with cost $C/\sqrt\beta$ per
  derivative. No sum over the volume occurs in this step.
* Crude norms of cut products use (1) of the cylinder static
  estimates on the reachable sites, or cylinder transport
  (2) on a bounded number of projected slots. In particular
  each fixed slot tensor costs at most $2d_R$ in trace
  units, with $d_R$ its dimension. The complement projection
  concerns both kinetic and spatial bases, since the two
  half steps intertwine the site rotations. A cut through
  a generated walk can be estimated at its actual endpoint
  sites before summing the walk coefficients. Differentiated
  links at this stage add only a bounded number of adjoints.
  The preceding neutral power in the replacement is at least
  $N/4$ for fixed-width words.
* In two ends (4) the reflected marked end has bounded width.
  In the joining estimate (5) there, $d$ intervening adjoint
  steps cost at most $2^{d/N}$ by cylinder transport (2).
  The interpolation powers are $d/(N-2s)$ for end width
  $s$, so the crude powers of $\beta$ tend to one for every
  fixed $d$. This yields the asserted common upper limit.
  With bounded $H'$ and $d$ depending on the desired test
  displacement but fixed during this limit, the cutoff can
  always be taken sufficiently large for the same $C_0$.

Thus changes of any fixed paths between the same local
endpoints cost $O(\beta^{-1/2})$ in a fixed reading. Indeed
sort the closed path in its lift and telescope, obtaining
one extra face difference and bounded transports for each
interchange. The constant of this error may depend on the
fixed paths. For its limit we only use fixed paths **first**.

## 3. The one-face diagonal

We supply the orientation-dependent centering in the pressure
argument. For an independent plane $p$ write $P_{N,p}$ for
the diagonal entry of the one-color periodic curl projection
on this rectangle. Its symbol is the exterior product by the
forward-difference vector followed by its adjoint, divided
by the positive scalar Laplacian, and zero at zero momentum.
Thus the diagonal averages over the rectangular momentum grid
a function bounded by one and continuous off zero. All mesh
sizes are at most $2\pi/N$. The normalized count in a ball
of radius $r$ is at most $C(r+1/N)^4$, by separate interval
counts. Hence uniformly in the lengths,
$$
       P_{N,p}\longrightarrow\tfrac12,\qquad
       \mu_p=\tfrac32 P_{N,p}\longrightarrow\tfrac34 .
$$
The integral has equal diagonals by permutation symmetry
and total trace three over the six planes. We need no
finite-volume equality of different orientations.

With $E$ the full sum of face deficits, $D_m$ the Wilson
matrix, $p(D_m)$ its oriented Majorana coefficient and
$dU$ normalized product Haar, for small real $|s|$ we use
$$
 \frac1{Z_1}\int |p(D_m)| e^{-\beta E}
     \exp\left(s\sum_{f\ {\rm in\ plane}\ p}
                         (\beta E_f-\mu_p)\right)dU
        \le \exp[C V(\eta+s^2)],\qquad
 \eta=\frac{1+\log\beta}{\lfloor\beta^{1/12}\rfloor}.               \tag{2}
$$
We give the details of the geometric extension of
[all periods (6)–(10)](../joint65_20261211/wilson_all_periods_dec12.md).

1. [Signed surface (1)](../joint65_20261211/signed_surface_dec12.md),
   blob **57d14e93a5474be5fd5cf7591344fdd4e6ce8c2f**, applies
   to all these lengths with density error $O(1/N)$, and
   its pure version has the same bound. Thus comparing with
   the auxiliary even cube of side
   $2\lfloor\beta^{1/10}/2\rfloor$ in
   [thermal mass response §§2–3](../joint65_20261211/thermal_mass_response_dec12.md)
   costs $O(\beta^{-1/10})$. For the free log density on
   the rectangle, below radius $\pi/N$ the thermal grid
   is empty. Above it the normalized ball count is at most
   $C r^4$. The symbol obeys the lower bound (2) there.
   Away from a ball of radius $C_0/N$ the log gradient
   estimate $C/|k|$ gives $O(1/N)$ in the cell comparison,
   and that ball costs $O((1+\log N)/N^4)$. Consequently
   the comparison with the free same-mass coefficient
   times the pure partition in all periods (6) is uniform.
2. In the good shell $\beta E\le A V$ the one-slice
   Fock norm argument of all periods (7)–(9) has spatial
   volume $V/N$. Partition each spatial axis at scale
   $\lfloor\beta^{1/4}\rfloor$. The averaged tree charge
   counts use translations around each circle independently.
   The cost per site is $O(\beta^{-1/4}+1/N)$. This removes
   the absolute coefficient for the upper estimate at
   total log cost $C V\eta$. Outside the shell use the
   bounded row norm and reserve a quarter action, as there,
   choosing $A$ sufficiently large. The volume estimates of
   signed surface §2 make its contribution at most $e^{-V}$.
3. For the remaining pure integral partition all axes
   in lengths in $[L,2L]$ with $L=\lfloor\beta^{1/12}\rfloor$.
   The open chart, bad-box estimate and lower comparison
   in [Creutz response (2)–(4)](../joint65_20261211/creutz_response_dec12.md)
   use the counts of internal sites in each box, and
   $O(V/L)$ boundary sites and edges, valid on this product.
   Use the one-face tilt there, (6) with unit lengths.
   Each retained face has translation fraction
   $1-O(1/L)$ used in Jensen. The internal curls and
   periodic curls agree after deleting boundary face rows,
   by extending the internal links. The projection
   difference has trace norm $O(V/L)$ since their common
   image after deletion has a lift of codimension at most
   the number of deleted rows in each range, with any
   differences of lifts supported on those rows. Equivalently
   their sum space has dimension at most the common image
   dimension plus the deleted count. The restriction to a
   single plane is contractive. Thus the open Gaussian
   trace changes by $O(V/L)$ about the center $V\mu_p$.
   The precision change contributes $O(V/L)$ and the
   log determinant after the linear term costs $O(Vs^2)$
   by the bounded multiplier and $O(V)$ rank. This proves
   (2) with no aspect ratio in the error.

For spatial $p$ use convexity of the physical log partition
for the slice multiplication and the two signs $s=\pm\sqrt\eta$
in (2). For temporal $p$ change just its coupling to
$\beta e^z$. In the kinetic basis mark the corresponding
bond multipliers by $\lambda_l(\beta e^z)/\lambda_l(\beta)$.
The log-multiplier tangent of
[electric thermal law (11)–(13)](../joint65_20261211/electric_thermal_law_dec12.md)
bounds the log of the changed positive partition divided by
$Z_1$, per site, from below by
$$
  \mathbb E_Q\log\frac{\lambda_l(\beta e^z)}{\lambda_l(\beta)}
       =-z\beta\langle E_f\rangle
                      +O(z^2+|z|/\sqrt\beta).
$$
Indeed truncate the logarithm, use convexity in the marking
parameter, and remove the cutoff by trace-norm summability at
each finite rectangle. The error follows from the adjacent
Bessel bounds there and (1). The derivative at zero is the
derivative of the original integral. For the upper bound
apply (2) with $s=1-e^z$. Taking $z=\pm\sqrt\eta$ gives in
either orientation
$$
                  \beta\langle E_f\rangle=\mu_p+o(1).
$$
Since $|\boldsymbol q_f|^2=2E_f-E_f^2$ and
$E_f=\operatorname{tr}[(U_f-1)^\dagger(U_f-1)]/4$,
§2 with four scaled factors gives
$|\beta\langle E_f^2\rangle|\le C/\beta$, including on a
temporal bond. Therefore
$$
       \tfrac13\langle\beta|\boldsymbol q_f|^2\rangle
                       \longrightarrow\tfrac12.                   \tag{3}
$$

## 4. Fixing the higher moments by the local link equation

Work with the scaled vectors $\boldsymbol x_f=\sqrt\beta
\boldsymbol q_f$ transported to one reference vertex. At
fixed displacements, all paths may be taken in one tree
in the limit by §2. Each scalar part
$\sqrt\beta(q_{0,f}-1)$ costs $O(\beta^{-1/2})$ by the chord
identity in §3. For an invariant coefficient, expressing all
link entries in the tree frame leaves only closed paths on
unscaled arguments. Their differences from identity also
vanish by §2. Open component moments here mean components
in the root frame. They can equivalently be averaged under
a simultaneous root rotation before taking expectations.
In particular one vector has zero mean and a two-vector
tensor is the inverse color metric times its dot divided
by three.

Take any subsequence and extract all limits on the countable
list of finite monomials in this frame by §2. Write $P$ for
the infinite curl projection. Hold the other faces and all
color labels fixed and vary the first face $f=(p,x)$. Use a
vertical line at the spatial reference followed by a spatial
path on the slice of $x$. For each fixed spectator list the
limit as a function of $x$ is bounded uniformly on $\mathbb Z^4$.
Indeed use §2 with a single opening on this vertical line if
the new face leaves the spectator strip. Inside the strip
one fixed width suffices. Arbitrary fixed horizontal lengths
are allowed in the upper limit. This is the needed bound at
large displacement, without any assertion at a length of
order $N$.

Use induction in the total number of vectors. For the first
color component chosen, form the face array $H$ of the limiting
moment minus the sum over the other slots of the following
terms. For slot $i$ use the entry $P_{f,f_i}$ times the inverse
metric between the two chosen color components times the
limiting moment with both slots removed. Each occurrence,
including a repeated face, counts separately. The empty
moment is one. Then
$$
                  d^*H=0,\qquad dH=0.                              \tag{4}
$$
Here $d$ is the alternating forward difference on oriented
cells and $d^*$ its counting adjoint. We give the contact check.
Use the exact variation and cube identities of
[growing pair §2](wilson_growing_pair_dec22.md),
blob **50ec7a0bb87536a21689e38a04bae28ed9ac6cd1**.
For the variation on a positive bond take twice the left
derivative with generator $-{\rm i}\sigma_j/2$ in direction
$j$ and divide the Haar identity by $\sqrt\beta$.
Transport its free direction to the reference and select
the first component there, summing the three orthonormal
directions against these transport components. Hits on the
transport cost $O(\beta^{-1/2})$ at each fixed displacement.
The fermionic action derivative gives two coherent rows,
with the same cost by §2. On each other scaled face the
derivative of the vector gives precisely the signed incidence
at that bond times the inverse color metric, since the
rotations around the short closed products reduce to identity.
The remaining factors have exactly the original order.
This proves the divergence assertion using $d^*P=d^*$.
For the cube, all terms beyond linear have at least two
differences and cost $O(\beta^{-1/2})$ after one scaling,
using §2. Path comparisons at these finitely many neighboring
cells have the same vanishing error. Since $dP=0$, (4)
follows. No source minor has been divided by a Pfaffian.

The bounded array $H$ is constant on each plane, by the
scalar Laplacian $dd^*+d^*d$ and the bounded harmonic
argument of growing pair §3. At order two this constant is
zero for equal planes by (3) and the color average. On
different planes reflect a spatial axis contained in just
one plane. The spin transformation and unit displacement
of the positive face in growing pair §3 preserve all the
rectangular seams. The projection has the same signed
reflection law. The constant equals its negative, hence
is zero.

At every higher order choose a time level a fixed distance
above the entire spectator strip. Average the first position
on that level over a cube of $D'^3$ spatial vertices, with
equal weights $D'^{-3}$. The projection terms in $H$ have
averages $O(D'^{-3/2})$ by their counting norm. For the
actual moment, the first path goes from the reference up
the same vertical line, then horizontally on that level.
Cut beneath it. The remaining slots and the lower part
of the line give an end with one adjoint, after the root
rotation average. Its reflected square is bounded by §2
at fixed spectator data, independently of $D'$. The other
end is the average of the transported first faces. Trace
Cauchy–Schwarz, with the two complementary neutral thermal
powers as in [growing column §2](wilson_growing_column_dec22.md),
bounds the average by the product of the two reflected
norms. In the upper square take the limit for each fixed
$D'$ using the **two-face** result just proved. Reflection
of temporal faces includes reversal and the short base change.
Each of the two vectors of face weights has counting norm
$D'^{-3/2}$, so the squared norm is at most $3D'^{-3}$ in
the limit. This argument only uses positive transfer before
the cutoff limit. Sending $D'$ to infinity kills the constant
in (4). This proves the full Wick recursion.

All limits are thus independent of the initial subsequence.
The bounded coefficient version follows by finite dimension.
In particular the result applies to the two reflected ends at
each fixed gap of [tail (2)](wilson_electric_tail_dec22.md),
also after subtracting the separate scalar means. It gives
the spatial input for the trial in [cylinder §3](wilson_electric_cylinder_dec23.md).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
