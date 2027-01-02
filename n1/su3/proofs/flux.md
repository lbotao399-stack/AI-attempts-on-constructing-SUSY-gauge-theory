# The mod-six index on the entire center-twisted collar

OpenAI Codex, 2027-01-01. A09. Use the coordinates, chirality and
[physical operator](finite.md) fixed here. The analogues at the baseline
are the [binary subdivision](../../research/overlap_adjoint_20261205/nonabelian_center_index.md)
and [source rotation](../../research/overlap_adjoint_20261205/onsite_axial_sources.md).
The binary proof used an oriented real three-plane bundle. The real
octet alone loses the ternary obstruction. We construct a unitary
rank-three lift on a sufficiently fine *auxiliary* lattice before taking
endomorphisms. The physical measure is unchanged throughout.

## 1. Statement and cochain convention

Orient the torus by 1234. Write $z=e^{2\pi i/3}$ and let $B$ be a closed
cellular two-cochain modulo three. Use $W_\beta(z^{-B_p}P_p)$ in every
face. Denote the six periods of $B$ by $b_{\mu\nu}$ and put
\[
 q(b)=b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}.
\]
On the **closed support**, for every link field, without a commutativity
assumption, we claim
\[
 \nu=\operatorname{Tr}\Gamma(1-D)=-\tfrac12\operatorname{Tr}\mathrm{sign}\,H
 \equiv 2q(b)\pmod6.
\]
Here doubling a class modulo three defines a class modulo six.
The simultaneous transformation
$U_e\mapsto z^{\ell_e}U_e,\ B\mapsto B+\delta\ell$ preserves the corrected
plaquettes, Haar law, represented links and fermionic coefficients.
Any other probe is carried by the same substitution, so fundamental
loops acquire their actual center holonomy. This is an identity of
undivided functionals. The site-gauge action was proved in finite §3.

## 2. Refinement with prescribed ternary cocycle

Let $E$ be the largest operator defect from 1 of the corrected fundamental
plaquettes. Initially $E\le1/120$. Split one direction $\mu$ into three,
using identity, identity and the old link longitudinally. The wrapping
sign belongs to the final child. In the frames of the lower slice a
transverse edge has lower matrix $A$ and upper matrix $A'$ carried to
the lower endpoints by the two longitudinal transports. Thus
$A'A^{-1}=P_{\mu\nu}$, with the oriented face convention including
$\mu>\nu$. Use the three transverse links
\[
 A(t)=\exp(t\log(z^{-B_{\mu\nu}}A'A^{-1}))A,\qquad
 t=0,1/3,2/3 .
\]
The principal log is traceless since the three angles are small and
sum to a multiple of $2\pi$. The endpoint at 1 is the corrected upper
link. Give the first two mixed faces zero cochain and the last the old
value. Copy each transverse face cochain from the lower layer. This is
the cellular pullback collapsing the first two longitudinal subedges
and stretching the last. It preserves closedness and periods. In
particular the product of the four edge corrections at height 1
changes the lower transverse correction to the transported upper
one, by $\delta B=0$. Both ends of the interpolated corrected transverse
face are therefore within the old transverse bound.

For current maximum defect $d\le1/48$, each log has norm at most
$h(d)=2\arcsin(d/2)\le1.001d$. A mixed orientation of defect $u$
contracts to at most $h(u)/3\le0.334u$. For a transverse face
differentiate the product of its four unitary paths twice. Its second
derivative has norm at most $16 h(d)^2$, with the same estimate for
inverse edges. Linear interpolation between its endpoints thus costs
at most $2h(d)^2$ by integration with the interval Dirichlet kernel.
Starting a round with $E\le1/120$, as long as $d\le5E/4$ the gain
is at most $3.2 E^2$. Each orientation has at most two gains, so the
bound $5E/4$ persists. Each also has two contractions. At the end
$d\le0.334^2 E+6.4 E^2\le E/4$. The represented cap throughout
is at most $2(5/4)/120=1/48$.

## 3. A gap homotopy for one split

With the new vertices identified along the split edges, the longitudinal
shift is a three-cycle acting with the old shift on the wrap. Choose
child ordering so it is $\mathrm{diag}(T_\mu,1,1)$ times a cycle
(or the reverse product after relabelling). First copy every old
transverse shift into all three slots. Any orthogonal child rotation
in place of the cycle commutes with the copied transverse shifts,
so this tuple has commutator bound $1/48$. By finite §2 its Hermitian
kernel has absolute lower bound $\sqrt{3/8}$. The actual transverse
shifts differ from the copies by at most $2(2/3) h(d)$ in the adjoint
representation by the two-sided conjugation estimate. The three
projected shift pairs change the kernel by at most $4h(d)$ since the
spin projections have orthogonal ranges and commute with the shifts.
This is strictly less than $\sqrt{3/8}$, so straight Hermitian
interpolation preserves the sign trace.

Now rotate the cycle in $SO(3)$ of **child slots** to
$\mathrm{diag}(1,-1,-1)$, using the same gap. The first slot is
the old operator. Each extra one has kernel $\Gamma(1+W_\perp)$
with $W_\perp=\sum_{\nu\ne\mu}(A_\nu+\gamma_\nu B_\nu)$.
The path $\Gamma(1+tW_\perp)$ is Hermitian and has singular values
at least one by accretivity of $W_\perp$. Its sign trace is zero at
$t=0$, hence also at 1. Thus each split preserves the original integer.
Sections 2–3 allow arbitrarily small corrected defects at fixed periods
of the cochain, without a smoothness assumption on the original field.

## 4. Scalar lift and smooth interpolation

On a sufficiently refined box write the new side lengths as $L_\mu$,
all greater than four. Choose integer representatives $b_{\mu\nu}$
of size at most one. There are scalar link phases $v$ satisfying
\[
 (\delta v)_p=z^{-B_p}\exp(2\pi i b_{\mu\nu}/(3L_\mu L_\nu)).
\]
The right side is a closed circle-valued cochain trivial on the six
coordinate two-tori, hence trivial on every two-cycle since those
generate integral homology. To see exactness directly, define the
character on boundaries of two-chains by evaluation on any filling.
Triviality on cycles makes this well defined. Extend the character to
all one-chains by Smith normal form of the inclusion and taking roots
in the circle. This gives $v$. The $U(3)$ links $v_e U_e$ have the
unchanged adjoint, uniformly vanishing face defects under repeated
rounds, and exact determinant face phases
$\exp(2\pi i b_{\mu\nu}/(L_\mu L_\nu))$.

Here is a local smooth interpolation proof, with the last mesh set to
unit length. On each coordinate circle take integer translates of a
smooth nonnegative function supported inside $(-0.8,0.8)$, strictly
positive on $[-0.55,0.55]$. Normalize by the square root of the sum
of squares and take products to obtain real $a_x(y)$ at vertices $x$
with $\sum_x a_x^2=1$. At a vertex only its own weight is nonzero.
At any point the active vertices lie in one closed unit cube.
For each pair that can be active together choose a shortest coordinate
path in their minimal face, with reverse path for reverse orientation.
Write $U_{xy}$ for its lifted unitary transport from $y$ to $x$, and
$U_{xx}=1$. In the trivial direct sum of the vertex fibres define
\[
 K_{xy}(t)=a_x(t)a_y(t)U_{xy},\qquad p=\mathbf1_{(1/2,\infty)}(K)
\]
with inactive blocks zero. This is smooth for sufficiently small face
defect, and $p$ has rank three. Indeed in any active cube choose frames
by transport on a fixed tree. The other edge matrices tend uniformly
to identity as the face defect goes to zero. Each tree loop is a
product of a bounded number of conjugate faces, since the cube is
contractible and has a fixed finite graph. In those frames $K$ and its
first derivatives converge uniformly to those of
$(a_x a_y)_{xy}\otimes I_3$. There are at most 16 active vertices,
all profile derivatives are uniformly bounded, and a zero weight
at a point has zero first derivatives there. The contour integral
on $|\zeta-1|=1/2$ gives the same convergence for $p,dp$.
The limiting projector has parallel frame $(a_x I_3)_x$ for its
projected connection since $\sum a_x\,da_x=0$. Therefore the curvature
$p\,dp\wedge dp\,p$ tends uniformly to zero, independently of box size.

On an edge only its two endpoints contribute. Identifying them by
the prescribed link, $K$ is exactly this rank-three projector and
that frame is parallel along the edge. Hence $p\,d$ has precisely
the required edge transports. We obtain a smooth rank-three bundle
$\mathcal E$. Its determinant curvature is the trace of the curvature.
Choose the refinement fine enough that its integral on any unit face
has modulus below $\pi$, and all elementary face phases are on the
principal branch. Stokes on each face and the determinant formula
then give the periods of $c_1(\mathcal E)$ equal to $b_{\mu\nu}$
up to one overall orientation sign from the transport convention.
In particular
$\langle c_1^2,[T^4]\rangle=2q(b)$ using the chosen integer lifts.
The argument uses the trace of curvature on each disk before summing,
so no multiple of $2\pi$ can be lost on individual faces.

## 5. Exact index comparison and the chirality sign

Fix **one** such interpolating bundle with the curvature of
$\mathrm{End}_0\mathcal E$ below $1/100$ in each coordinate plane,
possible by §4 and the commutator action. Its edge transports give
the refined adjoint exactly. For each further trisection use its
actual parallel transports. In frames parallel along each vertical
edge, the difference of a transverse transport at height $t$ from
the lower one has norm at most $t/100$ for edge lengths at most one.
Indeed differentiation of transport solves the same unitary evolution
with inhomogeneous term the transported curvature, integrated along the
transverse edge. Integrating over height gives the area bound and also
bounds the plaquette defect by $1/100$. Thus the proof of §3 applies,
with kernel variation at most $3/100$, for every further split.
The flat spin line is carried unchanged.

On the fixed rectangular torus take the successive *complete*
rounds, so $a=3^{-k}$ divides all side lengths. Apply
[the spectral comparison (1)](spectralindex.md) to
$\operatorname{End}_0\mathcal E$ twisted by the flat spin line.
The samples there are exactly the refined adjoint transports
above. Compactness of the low spectral spaces is for this one
fixed smooth geometry. Its conclusion applies to all sufficiently
late rounds. Section 4 of that comparison, applied to the
determinant periods of §4 here, gives
\[
   \nu=6 I(\mathcal E)+2q(b)\equiv 2q(b)\pmod6 .
\]
Here $I(\mathcal E)$ is the signed difference of the two
chiral kernel dimensions on the auxiliary rank-three bundle.
It can change with the lift. The congruence is independent
of that choice. Return through the partial splits of §§2–3
by equality of the integer at each step, including the original
noncommuting configuration. No interpolation in the physical
gauge integral is involved.

## 6. Source response and existence of flux sectors

Write $S=\Gamma(1-D)$. The unitary defining $D$ gives
$D\Gamma+\Gamma D=2D\Gamma D$. Thus $S^T CD+CD S=0$ and the massive
variation $S^TM_m+M_mS$ is $2mC(1-D)\Gamma(1-D)$.
Differentiating the Berezin substitution $\lambda\mapsto e^{i\alpha S}\lambda$
at zero gives the unnormalized Ward identity
\[
 \int d\lambda\ e^{\lambda^TM_m\lambda/2+\xi^T\lambda}
 \left[m\lambda^TC(1-D)\Gamma(1-D)\lambda+
 \xi^TS\lambda-\nu\right]=0 .
\]
On the kernel $S=\Gamma$. The trace on the other eigenspaces vanishes:
$\Gamma$ pairs conjugate nonreal eigenvalues of the normal $D$,
and $S=0$ at eigenvalue one. Thus $\nu=n_+-n_-$, while saturation
requires all $n_++n_-$ kernel coordinates.

At zero mass represent the subtracted source of finite §4 by adjoining
a Gaussian with matrix $-C$, divided by $\mathrm{Pf}(-C)$, sourcing
$\lambda+\chi$. On the doubled variables put
\[
 L=\begin{pmatrix}S&\Gamma\\\Gamma D&0\end{pmatrix}.
\]
Then $(1,1)L=\Gamma(1,1)$, $\operatorname{Tr}L=\nu$, and
$L^T\mathrm{diag}(CD,-C)+\mathrm{diag}(CD,-C)L=0$.
The upper left block is the GW identity and the upper right vanishes
by $D^TC=CD$. Substitution by $\exp(i\alpha L)$ therefore gives
\[
 \widetilde P_0(e^{i\alpha\Gamma^T}\xi;U)
 =e^{i\alpha\nu}\widetilde P_0(\xi;U).
\]
This selects exact source charge $k_+-k_-=\nu$ at each field.
For $\alpha=\pi/3$ the factor is $z^{q(b)}$ and leaves the integral
as a common scalar. At trivial flux the selected charges are multiples
of six. Conjugate back by the inverse contact multiplier for raw sources.

Every cohomology class occurs on sufficiently fine boxes. For integer
lifts of its periods take a line of constant curvature with those fluxes,
formed by tensoring the six pullbacks from coordinate two-tori. On a
unit square the potential $2\pi i b x\,dy$ with seam transition
$\exp(\pm2\pi i b y)$ in the matching frame gives the required line.
Choose the sign so the oriented backward link products have phases
$\exp(2\pi i b_{\mu\nu}/(L_\mu L_\nu))$. Sum the line with two trivial
lines and divide each sampled unitary transport by any scalar cube root
of its determinant. The resulting SU(3) plaquettes differ by center
elements from the small principal determinant-corrected faces.
The product of those center factors on each coordinate torus is
$z^{b_{\mu\nu}}$, since the product of the coboundaries of the chosen
edge roots is one. Their cocycle is closed by the same calculation on
cubes. A center link change gives any representative. Corrected faces
then lie arbitrarily close to identity, where $W_\beta>0$. Hence an
open set contributes at positive mass and the top microscopic insertion
survives at zero mass. Taking $b_{12}=b_{34}=1$ and other periods zero
gives phase $z$, distinguishing the two orientations.
