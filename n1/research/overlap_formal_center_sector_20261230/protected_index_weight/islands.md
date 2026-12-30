# Fixed finite regions can carry the full change of index

The action constant of [geometry](geometry.md) has the right
small-chord limit. We prove this with the **exact** leading
Majorana powers at both ends. This is an existence statement
on positive-measure sets with no uniform lower bound on their
probabilities.

Use the conventions of [determinant](determinant.md) and
[geometry](geometry.md). In addition to A and A09 use
F = n1/research/overlap_d11_nonexact_center_flux_20261226 at the
same main pin and P/degree.md of the preceding pfaffian packet.
We use F/anchors.md (2), P/degree.md (3) and their fixed-smooth
index and spectral comparisons, including the four AP spin signs.
Here $V$ denotes the minimal comparison field.

Fix a binary class and signs $\tau,\chi=\pm1$. Put $r=h+2$ and
$q=|\chi r-\tau h|/2\in\{1,2\}$. Fix $\epsilon>0$ and an arbitrarily
small chord cap $0<\delta<1/960$. There is a finite box side
depending on these choices, independent of $N$, such that at
every sufficiently large even $N$ there are pairs $(U,V)$
agreeing off a box of that side with
$$
 \begin{gathered}
 \nu_U=2\chi r,\quad s_U=r,\qquad
 \nu_V=2\tau h,\quad s_V=h,\\
 d_p(U),d_p(V)<\delta,\qquad E_R(V)<1/N,\qquad
 E(U)-E(V)<2\pi^2 q+\epsilon,\\
                 \|D_V^+ K_S\|_{\rm HS}^2\le C_{\epsilon,\delta}.
                                                                    \tag{I1}
 \end{gathered}
$$
Here $S$ consists of the links in the box, $R$ its incident
cubes and $K_S$ the distance weight of (D1) in determinant.md
at fixed decay rate. The pairs include a nonempty open set
in the independent variables consisting of one exterior and
two interiors. Both projections therefore have positive Haar
measure and positive weight with the respective leading insertions.
All classes and signs are finite in number. In (I1) the implied
choice of sufficiently large $N$ can be made after the box is fixed.

## The bundles and the sector of the example

Use the double-wrap representative. For nonzero binary periods
take the signed integral lift $m$ of F/anchors.md 123–128 with
Pfaffian of magnitude $h$ and the sign giving index $2\tau h$.
Changing the signs of entries meeting one axis flips that
Pfaffian without changing the binary periods. Take the flat
phase there ensuring the minimal kernel. Use the oriented
three-plane of the adjoint of $L_m\oplus1$, where $L_m$ is
a Hermitian line with first Chern class $m$ on the unit torus.
This is precisely the real charged plane plus a trivial line.
For zero periods use $m=0$ with the free field. Write $V_N$
for the corresponding minimal links.

For nonzero periods choose $m'$ of the same parity with
Pfaffian of magnitude $r$ giving index $2\chi r$, by modifying
the entry complementary to a nonzero bit as in P/degree.md
196–235. Tensor $L_{m'}\oplus1$ with the line of class
$(m-m')/2$. This leaves its adjoint unchanged and gives
$$
       c_1=m,\qquad
       \int c_2=\int (m^2-(m')^2)/4
                =(\operatorname{Pf}m-\operatorname{Pf}m')/2 .
$$
Its second Chern number has magnitude $q$. This supplies a
fixed smooth target with the protected kernel at fine spacing.
For zero periods use the charge-one cut BPST target of
A/thermal_charge_one.md and A/theta_response_dec29/vacuum.md
§2 with the appropriate orientation, also used in P/degree.
It has trivial determinant.

One can reach the target bundle by adding $q$ equal-sign
degree-one clutchings to the initial bundle, inside a single
coordinate ball. Here is the topological detail. Fix the
determinant line. On the torus minus the interior of a ball
a Hermitian rank-two bundle admits a unit section since the
complement retracts to a three-complex and the unit fiber is
$S^3$. It splits there as the determinant plus a trivial line.
Use a determinant-compatible frame over the ball. The attaching
map of the two splittings on the sphere, in a common determinant
frame, takes values in $SU(2)$. Evaluation on the trivial unit
vector identifies this group with the unit $S^3$. Its degree
with fixed orientation is the obstruction to extending the
section, namely the Euler number of the underlying oriented
four-plane, equal to the second Chern number. Thus equality
of these numbers gives homotopic attaching maps and a
determinant-preserving isomorphism. Smooth frames and maps
may be used by smooth approximation. Each inserted clutch
adds its degree with this common sign. This proves the stated
bundle identification without assuming a global fundamental
lift for the represented connection.

## A path with fixed lattice size

Choose a patch in the interior of the fundamental cube where
the minimal bundle has a smooth unitary frame. Work with the
traceless part of the connection here, keeping the original
determinant connection fixed. Inside a fixed small coordinate
ball around a center in this patch flatten the traceless
connection in a smaller concentric ball by a smooth cutoff.
In the flat interior paste the $q$ cut BPST connections on
disjoint subballs, leaving a flat annulus between their supports
and the background transition. Each is zero in its exterior
frame near its boundary. Choose its instanton scale small
relative to its subball, fixed from now on. By
A/thermal_charge_one.md and the upper-energy computation of
A/chiral_activation_energy.md the sum of their continuum
energies in the Wilson convention is below
$2\pi^2 q+\epsilon/4$. Indeed the unwanted duality curvature
is uniformly $O(\rho^2)$ on each fixed template at small
instanton scale $\rho$.

Scale this whole local replacement, including the cutoff of
the background, about its center by a factor $\ell$ between
$L/N$ and one, where $L$ will be a fixed large integer. The
pasted parts are dilates of the fixed templates. In the
background transition multiply the original smooth traceless
potential by the rescaled cutoff. The resulting curvature is
bounded by $C/\ell^2$ throughout, with the background
transition costing only $C/\ell$. Thus the elementary
represented holonomy chord is at most $C/(N\ell)^2$ by a
curvature sweep, including across chart boundaries. The
local changes for $\ell=L/N$ fit in a box of $O(L)$ lattice
side. Take the center on a lattice site and keep the entire
unit-scale patch inside the chart.

The fundamental link lifts can be kept continuous with fixed
$B$. In determinant-compatible vertex frames divide each
$U(2)$ transport by the same chosen square root of its
determinant transport at every scale. Fix the roots by $V_N$.
The determinant connection is common, and the small represented
face chords prevent a change of sign branch. More explicitly
the sign on a face is determined by its determinant edge roots
relative to the principal square root of the determinant
holonomy on that face because the local traceless connection gives
the near-identity lift by the curvature sweep. The latter
description uses a smooth determinant frame over that face
with the fixed determinant connection. Its half-trace
holonomy is indeed principal by bounded determinant curvature.
Thus the faces keep the prescribed signs also when comparing
the initial and modified bundles. Frames outside the modified
ball may be taken identical at $\ell=L/N$. Along the interval
of scales the moving clutch charts give a smooth bundle over
the product with the interval. At the finite set of vertices
choose continuous determinant-compatible frames starting at
those just specified. Other representatives of $B$ follow by
a common link sign change.

At $\ell=1$ identify the bundle with the target as above.
Adjust the target's scalar connection to keep the fixed
determinant, which leaves its adjoint unchanged. Interpolate
affinely to the target in the space of connections on this
single bundle with that determinant. The curvature is bounded
on this last compact path. These bounds can be made uniform
for centers in a smaller closed patch with interior by first
translating the scale-one replacement continuously to a fixed
center along the straight segment in the patch, then using the
one fixed isomorphism and interpolation. Frame motion along
the path has no effect on the spectrum.

For sufficiently large $L$, then sufficiently large $N$, all
corrected chords along the entire link path are strictly below
$\delta$, so its index equals the target index. At $\ell=L/N$
the energy of the pasted templates is their ordinary smooth
Riemann sum at mesh $1/L$. One may extend each template in its
flat exterior frame, so faces crossing its support boundary
are included in this sum. The background transition contributes
$O(L^4/(NL)^2)=o(1)$ at fixed $L$. The original background
has $E_R(V_N)=O(L^4/N^4)$. Taking $L$ large first gives the
energy inequality in (I1) with slack.

No fixed-smooth spectral theorem is applied at the shrinking
end. On the connected open collar component containing the
path the coefficient $c_r$ is real analytic by the Wilson gap.
It is nonzero at the fixed target by the smooth comparison,
so it is nonzero arbitrarily near the shrinking end. Since
$|\nu|=2r$, this gives exactly $s=r$. Perturb the exterior
of $V_N$ by the same arbitrarily small exterior changes,
leaving its interior fixed. For each finite $N$ its leading
coefficient stays positive by continuity. All inequalities
with slack persist.

## A choice with controlled inverse

The preceding construction allows a fixed positive fraction
of lattice sites as candidate centers. F/anchors.md (2) gives
$\|D_{V_N}^+\|_{\rm HS}^2\le C N^4$ by summing dyadic bands
of positive singular values with the inverse-square weight.
The count in a band through $t$ is at most $CN^4 t^4$ after
the kernel. Summing the translates of $K_S^2$ gives a pointwise
bound $C|S|$ by exponential summability. Thus the average
of $\|D_{V_N}^+ K_S\|_{\rm HS}^2$ over centers is at most
$C|S|$, also on the candidate patch up to its fixed volume
factor. Select a center with this bound before the final
perturbation. The inverse on the complement is continuous
at fixed kernel rank. Enlarging the constant gives the last
inequality of (I1) with slack and proves openness in the
stated variables.

In particular (D1) gives $\log\mathcal P=O_{\epsilon,\delta}(1)$.
For use in (R1) one can enclose the construction in an interior
Dirichlet box with an extra layer, selecting its center and
weight $K_S$ for this box from the outset. All additional
background cubes cost $O_{\epsilon,\delta}(N^{-4})$ each before
perturbation. Take $\eta_N=1/N$, $\theta=0$ and
$\epsilon_N=1/\sqrt{\log N}$. This proves nonemptiness on
an open set for the actual integral estimate.

These sets need not have a lower probability uniform in the
cutoff. In particular (I1) concerns existence at any fixed
small cap after choosing a large enough box. It does not
bound the total protected integral by the minimal integral.
