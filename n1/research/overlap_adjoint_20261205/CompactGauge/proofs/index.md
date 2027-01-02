# Center and axial response on all components

## Reduction of the face constraints

Use the [compact measure](finite.md). Here $\Gamma$ denotes the kernel
of the connected covering. The central probe $B$ is closed, with
multiplicative coboundary $\delta$. For a central one-cochain $z$,

$$
 U_e\longmapsto z_eU_e,\qquad B\longmapsto (\delta z)B,\qquad
 B_p^{-1}P_p\longmapsto B_p^{-1}P_p .
$$

The represented hops and Haar measures do not change. Each open or
closed test acquires the actual ordered action of the $z_e$. This
identity holds before division, including a vanishing probe vacuum.

Choose component representatives $r_f$ with $r_1=1$ inducing pinned
automorphisms $A_f$ on the covering group. Indeed, on the derived group
correct a representative by an inner automorphism to match a pinning
on each identified copy. The remaining permutations and diagram
actions compose exactly. On $T$ the action is already independent of
the representative. Hence $r_fr_gr_{fg}^{-1}\in Z(H)$. A lift of an
element of $Z(H)$ is central by connectedness of the covering group.
No splitting of the extension is assumed.

For a component link array $f$ the component plaquette must equal the
image of $B_p$ in $F$. An empty set of solutions gives the zero
functional. The induced $A$ connection is flat since $B$ acts trivially
on the Lie algebra and the pinned action of a central component is
trivial. Write $U_e=h_e r_{f_e}$ and lift $h_e$ to $v_e$. Multiplying
around a face, moving the representatives to the right, gives

$$
 \widetilde{B_p^{-1}P_p}=\Omega_p P_A(v)_p\pmod\Gamma,\qquad
 \Omega_p\text{ lifts } B_p^{-1}\prod_{e\in\partial p}^{\to}r_{f_e}^{\,\pm1}.
$$

Here $P_A$ uses the actual inverses in the split group with transport
$A$. The rightmost product after correction lies in $H$ and acts
trivially on $H$, so $\Omega_p$ is central upstairs. Write $d_A$ for
the cellular coboundary with these parallel transports. The projected
$\Omega$ is closed by the cube identity and $\delta B=1$. For a summand
of the folded weight, its actual lifted correction $C$ satisfies

$$
 C=\Omega b,\qquad b\in C^2_A(\Gamma),\qquad
 d_A b=(d_A\Omega)^{-1}.
$$

Indeed the ordered six transported small faces multiply to $d_A C$
by cancellation of the split links. The product lies in $\Gamma$,
so the cap forces it to equal one. Only one summand can be supported
per face. The obstruction in $H^3_A(\Gamma)$ is tested **before**
passing to the full simple centers. Solutions modulo edge relifts form
a translate of $H^2_A(\Gamma)$. Changing the lifts of $\Omega$ changes
$b$ inversely. Changing representatives by central elements changes
$\Omega$ by a twisted coboundary up to such a lift.

For the torus part a further test is exact. Take logarithms of $C_T$
in units $2\pi i$ with cocharacter lattice the kernel of exponentiation.
The coboundary of these logs must vanish in third cohomology with that
lattice. Necessity follows by subtracting lifted edge coboundaries from
the principal corrected face logs. Their coboundary is zero by making
the six-face chart small also in the torus. Conversely remove an integral
primitive, obtaining a closed real lift. In a parallel frame on the
finite trivializing cover take its constant harmonic representative
and average over deck transformations. The difference is a real
coboundary, so exponentiating its edge primitive realizes the desired
corrected plaquettes. The constant representative on finer subdivisions
has arbitrarily small face values. For fixed classes this proves
realizability on sufficiently fine meshes.

## The lattice integer

For a transitive orbit $\mathcal O$ of simple copies under the four
holonomies of $A$, restrict to the real sum of their adjoint spaces.
Let $S$ be one simply connected simple factor, $h^\vee$ its dual
Coxeter number and $m_{\rm ad}=2h^\vee$ its adjoint trace index
in the basic form with long roots of squared length two. On this
orbit take

$$
 \nu_{\mathcal O}=\operatorname{Tr}\mathrm{chir}(1-D)
       =-\tfrac12\operatorname{Tr}\operatorname{sign}H_W .
$$

The adjoint product extended by the finite pinned image acts faithfully
on this sum. Use only the image on this orbit. Each face has operator
chord at most $1/60$ and the matrix log is the image of the common
corrected log. Thus [Common index, §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/common_index.md)
applies to the actual represented links, including finite transitions.
Here are checks of the two steps sensitive to this use.

* Slab gluing takes place by the given longitudinal isomorphism.
  Interpolating transverse edges by the principal log of the transported
  difference stays in the same component. Its incoming maximum chord $u$
  has update at most $\max(1.002u,u+3.58u^2)$ by (4) there.
  Four iterations from $1/60$ stay below $1/40$. On a face, the disk
  sweep has length at most $1/40$ in operator norm. The lift starts at
  identity and ends on the small sheet. In fact the log remains in the
  Lie algebra along the sweep by continuation of the local exponential
  inverse, whose differential is nonsingular for the whole small matrix
  ball. Thus the disk lift divided by the chosen edge product is the
  actual $C$ projected into the full simple centers. A large-rank chord
  condition alone would miss the logarithm requirement.
* On trisecting one direction, copy its transverse rows into all three
  slices. Each true row differs by a rectangle of area at most $2/3$,
  costing at most $4/40$ for the entire kernel. The slot rotation alone
  commutes with the copied transverse shifts. The remaining old
  longitudinal shift has commutator cost at most $1/40$. The copied gap is at least
  $\sqrt{1-30/40}=1/2$, also when the three-cycle rotates in $SO(3)$ to
  $\operatorname{diag}(1,-1,-1)$. The two extra kernels then contract
  to $\mathrm{chir}$ since the transverse Wilson increment has nonnegative
  real part. Keep the spin seam on the last child. Hence all refinements
  preserve the integer, with no change of physical integration variables.

On this one fixed smooth bundle the two-commutator term in the sign
resolvent is the first spin trace. Three commutators cost a bounded
multiple of the sixth power of the mesh, before summing sites. The
frozen shift symbol uses the map $(h,\sin p)/R$ of [Sign and locality](finite.md).
Its negative pole has only the origin as preimage, of degree $-1$.
For skew curvature $F$ in orientation $1234$ the scalar multiplier of
$\operatorname{tr}(F_{12}F_{34}-F_{13}F_{24}+F_{14}F_{23})$ is therefore

$$
 -\tfrac12\cdot 8\cdot\tfrac38\cdot
 \frac{-8\pi^2/3}{(2\pi)^4}=\frac1{4\pi^2},\qquad
 \nu_{\mathcal O}=\frac1{8\pi^2}\int\operatorname{tr}_{\mathcal O}(F\wedge F).
$$

The factors are the sign trace, the two Clifford orderings,
the integral of the third resolvent, and the signed sphere volume.
The real torus-color transport is flat, hence contributes zero even
for an orientation-reversing seam.

## An arithmetic formula including outer twists

For the indicated orbit let $Q^\vee,P^\vee$ be the sums of coroot
and coweight lattices. Their quotient is the product of simple centers.
Project $C$ there, giving the class $c$. A closed coweight lift exists
because the simple coroots form a permutation basis. Each transitive
summand is the integral cochain system of a finite torus cover. Thus
$H^3_A(Q^\vee)$ is torsion free and the connecting map from finite
$H^2_A(P^\vee/Q^\vee)$ vanishes. Explicitly lift the faces arbitrarily
to $w$, solve $d_A q=d_Aw$ in coroot coordinates, and take $w-q$.

On the one-cell-per-direction torus, let $y_{ij}$ be the projection of
these lifted periods onto the joint fixed space by averaging the finite
holonomy image. This represents the same real class. On any other
simultaneous character, contraction in a direction divided by its
nonzero character minus one contracts the cochain complex.
For the sum of the basic forms $(\ ,\ )$ put

$$
 P_A(c)=(y_{12},y_{34})-(y_{13},y_{24})+(y_{14},y_{23})\pmod1,
 \qquad \nu_{\mathcal O}\equiv-2h^\vee P_A(c)\pmod{2h^\vee}.
$$

Indeed the adjoint torus with the given diagram transitions admits a
reference bundle of the lifted class by the exponential sequence
(the real smooth sheaf contracts by partitions of unity). In unit
coordinates its curvature is represented by the constant $2\pi i y$.
Its trace integral equals the displayed right side before reduction.
For two bundles over the same component system the discrepancy over
the two-skeleton is precisely the difference of lifting classes.
It can be removed by changing the edge comparison. The extension over
the three-skeleton uses $\pi_2(S)=0$. Excision leaves a sphere clutch
lifting to the simply connected product, changing the integral by
$2h^\vee$ times an integer. In these conventions integrality follows
by attaching the clutch disk to the flag manifold along the projected
clutch, as in [Center, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/center.md).
The flag has no third homology and the basic torus polynomial is
minus half the coroot Gram form on the integral first Chern classes.
Its diagonal is even. This proves independence of the choices.
Sampling this reference, then changing the edge lifts to the prescribed
cochain, realizes each compatible class at sufficiently fine spacing.
Unit clutches in separate balls arise from a long-root $SU(2)$ since
its coroot has squared length two. This also shows why no extra cover
degree multiplies the formula.

For a useful reduction take the permutation cover of **one** factor.
Summing the trace over sheets gives precisely the orbit trace on the
base. The remaining diagram image is cyclic, since it is abelian in a
diagram group contained in $S_3$. An oriented integral change of basis
puts its generator $\delta$ on axis one alone. Writing $Z=Z(S)$, pair
the three entries $12,13,14$ in $Z/(\delta-1)Z$ with $34,24,23$ in
$Z^\delta$ with signs $+,-,+$. Invariance of the pairing kills
$(\delta-1)Z$ against the fixed triple. This reproduces the projection
formula without dividing a residue by the cover degree.

| Type | $d$ for one factor | $h^\vee$ | Center | Basic pairing on generators modulo one |
|---|---:|---:|---|---|
| $A_{n-1}$ | $n^2-1$ | $n$ | $\mathbb Z_n$ | $(n-1)/n$ |
| $B_n$ | $n(2n+1)$ | $2n-1$ | $\mathbb Z_2$ | $1$ |
| $C_n$ | $n(2n+1)$ | $n+1$ | $\mathbb Z_2$ | $n/2$ |
| $D_n$, odd | $n(2n-1)$ | $2n-2$ | $\mathbb Z_4$ | $n/4$ |
| $D_n$, even | $n(2n-1)$ | $2n-2$ | $\mathbb Z_2^2$ | diagonal $n/4$, off-diagonal $(n-2)/4$ |
| $E_6$ | 78 | 12 | $\mathbb Z_3$ | $4/3$ |
| $E_7$ | 133 | 18 | $\mathbb Z_2$ | $3/2$ |
| $E_8$ | 248 | 30 | 1 | 0 |
| $F_4$ | 52 | 9 | 1 | 0 |
| $G_2$ | 14 | 4 | 1 | 0 |

For $A$ take $(1-1/n,-1/n,\ldots,-1/n)$, for $B$ the first unit vector,
for $C$ the all-half vector in metric $2I$, and for $D$ the half vectors
with final sign $\pm$. The exceptional entries follow from the inverse
Cartan matrix on the two nontrivial simply laced centers. Low-rank
isomorphisms use the corresponding simple rows. A quotient restricts
these pairings to the actual correction classes. For example in
$SU(n)/\mathbb Z_k$ the least power trivial on all internal fluxes
is $k/\gcd(k,n/k)$. A diagonal kernel uses the sum of the pairings
of its projections, with independent angles retained. In $SU(3)$ the
residue for the two unit complementary periods is $-6(2/3)=-4=2\pmod6$.

## The original source law

Write $S=\mathrm{chir}(1-D)$ on an invariant block. From
$D\,\mathrm{chir}+\mathrm{chir}\,D=2D\,\mathrm{chir}\,D$,

$$
 S^TM_m+M_m S=2m C(1-D)\mathrm{chir}(1-D),\quad
 \operatorname{Tr} S=\nu .
$$

The change $\lambda\mapsto e^{i\alpha S}\lambda$ in the original
integral therefore inserts

$$
 m\lambda^TC(1-D)\mathrm{chir}(1-D)\lambda+\xi^TS\lambda-\nu
$$

with zero total integral. The trace counts the difference of chiral
kernel dimensions. Nonreal eigenvalues of $D$ are interchanged by
chirality, and eigenvalue one contributes zero. Each chiral kernel
has even dimension by spin conjugation. At zero mass add an independent
normalized block of skew matrix $-C$ and source the sum of both columns.
This implements precisely the contact subtraction. In that order,

$$
 L=\begin{pmatrix} S&\mathrm{chir}\\\mathrm{chir}\,D&0\end{pmatrix},\qquad
 (1,1)L=\mathrm{chir}(1,1),\qquad
 L^T\operatorname{diag}(CD,-C)+\operatorname{diag}(CD,-C)L=0 .
$$

The diagonal equation uses the preceding identity at $m=0$ and the
off-diagonal uses $D^TC=CD$. Its trace is $\nu$, so the subtracted
polynomial obeys

$$
 \widetilde P_0(e^{i\alpha\mathrm{chir}^T}\xi)=
 e^{i\alpha\nu}\widetilde P_0(\xi),\qquad k_+-k_-=\nu
$$

for a nonzero coefficient with $k_\pm$ chiral source slots.
Keep the inverse contact exponential for raw rows. An angle $\pi/h^\vee$
on a simple orbit gives phase $\exp(-2\pi iP_A(c))$. Equal angles on
component-related factors are necessary for a well-defined scalar rotation
of this kind. Multiply the phases of the holonomy orbits. At fixed sector
weights the surviving rotations are precisely those giving one for every
allowed internal class. Necessity follows by testing an open patch of the
chosen class and saturating all fields, averaging the patch over gauge
transforms. This remains valid when the empty massless integral vanishes.
In the external background this gives the corresponding termwise response,
without dividing by any twisted partition.
