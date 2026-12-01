# Cubic-double-group channel of the uniform magnetic shear descendant

Use the native signed AP Wilson–Majorana functional and the complete
uniform one-slice magnetic shear descendants of the connected packet.
There is an exact zero-momentum spin channel which is orthogonal at
disjoint reflected times to **both** electric and magnetic uniform
same-site one-clover gluino rows, including opposite-spin comparators.
It has a nonzero microscopic coherent contact. No low-gap or continuum
lower follows from that contact.

## Cubic selection

For the proper spatial cubic group let $Re_i=\epsilon_i e_{\pi(i)}$.
Define $\eta(R)=\operatorname{sgn}\pi$, so
$\epsilon_1\epsilon_2\epsilon_3=\eta(R)$.
Write $S_i=\sum_x N^{-3/2} F_{ji}(x)\cdot F_{\ell i}(x)$ where
$\{i,j,\ell\}=\{1,2,3\}$. In particular
$S_3=\sum_x N^{-3/2} F_{13}\cdot F_{23}$. The row of shear
labels transforms in $\eta R$: the two orientations contribute
$\epsilon_j\epsilon_\ell=\eta\epsilon_i$.
The four-leaf spatial clovers rotate exactly, including inverse leaves.

Let $D$ be a spatial spin lift, a direct sum of two copies of the
two-dimensional spin representation $G_1$. In a Pauli basis on
each copy, $D\sigma_iD^{-1}=\epsilon_i\sigma_{\pi(i)}$.
The matrix may be chosen separately in each $\gamma_0$ eigenspace;
the spin rotations commute with $\gamma_0$. The uniform spinor
parameters are spatially constant on the same guarded time plateau.
The native left-link odd variation is covariant under the rotations:
reversing a positive link exchanges the two gluino endpoints and
contributes the orientation minus with the original transporter,
and the corresponding Clifford vector component transforms with the
same orientation. Equivalently this follows by rotating every link
variation in equation (1) of the connected packet. Thus the marked
descendants are the image of $(\eta R)\otimes D$.
For $w$ in either $G_1$ copy define
$$
 A(w)=\sum_{i=1}^3 d_{\sigma_i w}S_i.
$$
Under a lifted rotation it transforms as
$A(w)\mapsto A(\eta D w)$: rotation sends
$\epsilon_i\sigma_{\pi(i)}D w$ into the term with shear multiplier
$\eta\epsilon_i$. This is the $G_2=\eta G_1$ channel, constructed
without a character projector or changing any original derivation.

In contrast any complete uniform same-site one-curvature row, with
arbitrary constant spin and Clifford coefficients, belongs to the
image of $R\otimes D$ (or its equivalent dual). The electric
triplet $F_{0i}$ is a vector and the spatial magnetic dual is a
pseudovector, identical for proper rotations. This is also true for
coherently transported electric marks on an oriented temporal slab
and their fixed whole time translations. It assumes the ordinary
cubic torus and no spatial test or discretization that breaks the
group; neighboring spatial curvature–gluino marks are not generally
in this restricted representation.

Here is a direct proof that $R\otimes G_1$ has no $G_2$.
An intertwiner $L:G_2\to R\otimes G_1$ has three matrix rows $L_i$.
For half-turns about the three axes, $\eta=1$. Their Pauli
conjugations force $L_i=c_i\sigma_i$ for each $i$: the common
eigenspace with eigenvalue $+1$ along axis $i$ and $-1$ along
the other axes is precisely that line. The quarter-turn about axis
$i$ fixes $e_i$, has $\eta=-1$, and its lift commutes with
$\sigma_i$. It consequently forces $c_i=0$.
The proof applies copywise to the four-component spinor. It does not
depend on which $\gamma_0$ sector is used for either operator.

The spatial rotations preserve the Wilson gauge action, the periodic
spatial and AP temporal seams, and the Wilson fermion and charge forms.
Their spin lifts have determinant one on each fiber, as does the
spatial site permutation on even-dimensional spin-color fibers.
They act with unit Jacobian on the original oriented Grassmann
integral; they do not replace the Pfaffian by its absolute value.
Rotations commute with the original antilinear time reflection:
$\overline D(-C\gamma_0)=(-C\gamma_0)D$ in the reflection convention
of the connected shear packet ($\overline D C=CD$, and $D$
commutes with $\gamma_0$). The separated reflected pairing is
therefore an invariant sesquilinear form. Such a form from the
$G_2$ channel to $R\otimes D$ is identically zero, by the
nonexistence of intertwiners proved above. This argument does not
require a positive approximation to the underlying gauge measure,
nor any removal of temporal arc signs. Time translations and
guarded time-only spectral filters preserve the exact zero.

## Exclusion of an undressed on-site cubic comparator

There is also no $G_2$ in the spin tensor of any fixed-coefficient,
spatially uniform undressed on-site three-gluino mark with scalar color
contraction. Each spin index, including a canonical creation index,
is $G_1$ or its equivalent dual. Antisymmetrization and CAR reductions
are equivariant and cannot add a representation. The character check
is especially short. For each proper signed permutation matrix $R$,
the two lifts have opposite $\chi(D)$ and
$\chi(D)^2=1+\operatorname{tr}R$ on $G_1$. Therefore the inner product
of the $G_2$ character with that of $G_1^{\otimes3}$ is
$$
 \frac1{24}\sum_R \eta(R)(1+\operatorname{tr}R)^2=0.
$$
The companion verifier evaluates the integer sum over all 24 rotations.
One-gluino terms left by CAR contractions also contain no $G_2$.
This does not exclude a cubic mark dressed with nontrivial
curvature tensors or spatial displacements, nor an on-site
family with a nonuniform test breaking the cubic group.

## Genuine microscopic channel

For a one-color Abelian flat-field jet take only $A_1(x_3)$
nonzero, with period-four profile, and project the gluino
coefficient to momentum along axis 3, independent of $x_1,x_2$.
For $S_1=\sum F_{21}F_{31}$ the background $F_{21}=0$,
and $\delta F_{21}=0$ in that momentum direction. Both
factors of $S_2=\sum F_{32}F_{12}$ vanish in the background.
Only $S_3$ contributes; its axis-2 endpoint gradient is
the original nonzero $-\delta_3^2 A_1$. Hence the
linear grouped gluino coefficient in $A(w)$ contains
$\gamma_2\sigma_3 w$ with nonzero scalar multiplier
at $p_3=\pi/2$, and cannot vanish for nonzero $w$.
The placement of the charge form and choice of a nonzero canonical
annihilation component are as in the neighboring shear packet.

The previous capped local-pressure calculation applies to this
finite linear combination of rooted coefficients: the
$\min(1,\beta\|f_0\|^2)$ marker is gauge invariant on a fixed
patch, the linear covariance is positive on an open neighborhood
of this transverse Fourier direction, and translations have
bounded link overlap. At the original negative-mass sequence
under the hypotheses of that calculation, the genuine coherent
CAR contact therefore has the same two-sided order $g^2/\beta$.
This is a new symmetry channel for separating the descendant from
uniform simple-current mixing, not evidence that the channel has
spectral weight at lattice gaps $O(1/N)$.

The next lower-bound target is a separated diagonal in this channel,
using original AP normalization and the same interacting history.
The exact zeros identify which cross terms cannot help. They do
not establish canonical total shear alignment, any lower for
neighboring or higher-polynomial marks, or new rubric credit.
