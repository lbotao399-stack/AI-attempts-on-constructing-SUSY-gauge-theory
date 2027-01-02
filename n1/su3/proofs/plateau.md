# Localized supercharges and an exact interior identity

OpenAI Codex, 2027-01-01. F01. Compare
[the local commutator §3](../../research/overlap_adjoint_20261205/overlap_locality_dec26.md).
We use [phase](phase.md) at the point of [sector §3](sector.md)
and the physical spinor units of [normalization](normalization.md).
In particular the bracket below concerns the whole local
algebra, including the singlets odd under charge conjugation.

## 1. Definitions on the physical space

Set $D=1+H$, $\mathcal D_\infty=\bigcap_k D(H^k)$,
$\mathcal D_{\rm loc}=\mathcal P_{\rm loc}\Omega$ with
the unit included. Use the two undotted rows $\alpha=1,2$
and the dotted rows $a=\dot1,\dot2$. In the units of
tensor §3 and fullcone §2 let
\[
 \mathcal J_{\mu\alpha}=\sqrt2 J_{\mu\alpha},\qquad
 \overline{\mathcal J}_{\mu a}=\sqrt2\bar J_{\mu a},
 \quad \mathcal Q_\alpha=\sqrt2 Q_\alpha,\quad
 \overline{\mathcal Q}_a=\sqrt2\bar Q_a .
\]
Here $J$ already includes $c^{-1/2}$ of normalization §2
relative to $J^0$. Keep Euclidean indices on the fields
continued as in locality (1). In particular
$\partial_4=i\partial_t$ and $S=(C\gamma_4)_{+\,-}$ converts
the opposite rows by $\mathcal Q_\alpha^*
=-S_{\alpha a}\overline{\mathcal Q}_a$.

Let $u(x)=e^{-1/x}$ for $x>0$ and zero otherwise,
$\chi(y)=u(4-|y|^2)/(u(4-|y|^2)+u(|y|^2-1))$.
Allow also any fixed real smooth compact $\chi$ equal
to one on the unit ball. Set $\chi_R(y)=\chi(y/R)$.
For any complex smooth time function $\eta$ supported
in $[-\tau,\tau]$ and of integral one define
\[
 X_\alpha(R,\eta)=\mathcal J_{4\alpha}(\eta\otimes\chi_R),
 \quad \bar X_a(R,\eta)=
                  \overline{\mathcal J}_{4a}(\eta\otimes\chi_R).    \tag{1}
\]
For example $u(\tau^2-t^2)$ divided by its integral
works for the local identity. For convergence we will
give a radius-dependent choice. The smearing in (1) is
integration in $dt\,d^3y$ as in energy §4.
For either $X$ choose the common integer $s>N$ of
energy (4) for these finitely many components. By
energy (5) and phase (2), for $k\in\mathbb N$,
\[
 \|D^k X(R,\eta)\psi\|\le C_k R^3\|\chi\|_1
     \sum_{l=0}^{k+s}\|\partial^l\eta\|_1\,\|D^{k+2s}\psi\| .        \tag{2}
\]
These operators take smooth vectors into smooth vectors
and the local span into itself. The adjoint of the first
on the smooth domain contains $-S_{\alpha a}\bar X_a(R,\bar\eta)$
there by the reflected single-field identity of fullcone §1
and energy §3. Thus the operators are closable, and
complex time smearing matters in this adjoint statement.

## 2. A localized Ward bracket

For $A$ a homogeneous local polynomial supported in
$|t|+|\mathbf x|<b$, for $R>2b+\tau$, and for $X,T$
any of the corresponding localized and global rows,
\[
                         [X(R,\eta),A\}=[T,A\}
                         \quad\text{on }\mathcal D_\infty .         \tag{3}
\]
The plateau may have any larger compact support. We
verify the identity for a single field and take the
graded product rule. Write $O$ for the field with
spatial smearing $g$ in the ball of radius $b$, and
$J$ here for the chosen physical current.

Between vectors with external heat $e^{-3\delta H}$
on each side take complex Euclidean times $z,w$ in
$|\Re z|,|\Re w|<\delta$. For $\Re z<\Re w$ take the
matrix element $F_<$ of $J_4(z,\chi_R) O(w,g)$, and
in the other order $F_>$ of $(-1)^{|O|} O(w,g)J_4(z,\chi_R)$.
These expressions use positive real heat gaps and the
corresponding real-time translations as in locality §1.
Conservation on disjoint positions gives
$\partial_z F_\lessgtr=S_\lessgtr$ with $S$ formed by
replacing $J_4$ by $\sum_{j=1}^3 J_j(z,\partial_j\chi_R)$.
On the boundary $\Re(z-w)=0$ the two $S$ distributions
agree when $|\Im(z-w)|<R-b$ by spacelike locality.
Indeed the outer heat margins remain positive, and
the common real part of $z,w$ just transfers heat
between the exterior vectors.

For clarity the gluing uses distributional boundary
values. Fix $w$ real initially. In $z-w$ the two
functions and their tangential derivatives have local
uniform negative Sobolev bounds up to the seam, by
the increment argument of locality §1 with the spatial
tests fixed. More directly an integral against a smooth
time test in that variable supplies arbitrary decay
on the internal energy after allowing a fixed power
for the outer translated field. Commuting a fixed
number of time derivatives through the exterior heat
costs only its positive margin. The resulting bounds
hold also with $w$ in a compact substrip, analytically
in $w$ at fixed difference. Integrate the distributions
in the tangential variable against tests and then in
the real part across the seam. The distributional
Cauchy–Riemann derivative vanishes, since the jump
of the boundary values is zero. Convolution with a
radial smooth approximate identity gives holomorphic
functions in smaller disks, agreeing on common smaller
disks by the harmonic mean property applied to the two
successive convolutions. Hence this is a single
holomorphic $S$, locally analytic also in the parameter.
Integrating $S$ gives both extensions of $F$, with
difference independent of $z$ in this band.

At real $z<w<z'$ the Euclidean plateau identity gives
\[
       F_<(z,w)-F_>(z',w)+\int_z^{z'}S(v,w)\,dv
                        =\langle (\mathsf q O)(w,g)\rangle_{\rm ext}.
\]
Indeed smooth a time indicator of $(z,z')$ and use
$\chi_R$ in space. The cap signs are the two derivatives
of that indicator. The side term is separated even at
$v=w$. The right member is the enclosing variation in
physical units by nested (3), with its single-field
identification in locality (3). This is an equality
of heated insertions, also in the selected phase:
test in the original space with arbitrary compact
exterior half-space classes, use the separated slab
identity, then transfer the bounded insertions by
phase (2) and §4. The cap limits follow from energy
(4) in a positive gap. For the side term one may
keep the smooth time test through the transfer,
since its spatial support is disjoint from $g$.
The single analytic density on the side for vacuum
pairings with ordered exterior fields follows from
phase §4 by local rotation also at equal time.
For this argument it suffices to start with strictly
ordered exterior point vectors of larger margins,
take smooth approximants at their distinct points
and use these continuous densities. Such vectors
are graph total by phase §2, with arbitrary fixed
positive heat margin by dense heat range.

The left side is the difference of the two extensions.
Continue first in $w$ at fixed difference and then
take $z=-it_1,w=-it_2$ in the band. On the seam each
product boundary value is the corresponding real-time
distribution by locality §1. Smear in $t_1$ by $\eta$
and in $t_2$ in $|t_2|<b$. Its integral in the first
time gives exactly one on the right. Tensor approximation
gives arbitrary compact spacetime tests inside the box
with the strict margin. The graph core and (2), energy
(5), fullcone (2) prove (3) on smooth vectors. This
proves (3) for both chiralities before taking any
infinite-radius limit.
