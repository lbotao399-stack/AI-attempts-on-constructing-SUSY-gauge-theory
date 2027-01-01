# Four scalar products before the physical instanton differential

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume the physical comparison of
[Point recovery](point-recovery.md), [Lift ranks](lift-ranks.md)
and [Filtered multiplication §§1–2](filtered.md), with the class
table of [Physical](../overlap_quantum_supercharge_rigidity_20261229/physical.md).
Use a common AP selection. The result is a set of convergent
estimators in **fixed physical coordinates**. All nontrivial
insertions in the measurements have dimension at most $9/2$.
The only input about the class table is the location, spin and
dimension of its lines. No identification of a perturbative
product under an unknown change of coordinates is used.

## 1. A consistent choice of cohomology bases

Use the fixed row coordinates of Lift ranks §1. Make them
separating as there, choosing exterior tests in a half space
at fixed time distance on the earlier side. This is possible by
[Condensate §2(a)](../overlap_quantum_supercharge_rigidity_20261229/condensate.md)
using approximation of its point centers by smooth compact
profiles, and then the exterior replacement of Low words §3
strictly in the half space. One may extend the finite set of
rows as necessary.

For each of the dimensions $w$ below take the orthogonal
complement to the image of $U_{w-1}$ in $U_w$ to represent the
top quotient. Equip it with the Euclidean metric from the rows.
Use the induced compact action to project to the required weight,
charge and opposite spin. Restrict the measured charge from
$w$ to $w+1/2$ on these quotients, denoting the resulting
diagonal differential by $q_0$. Here the subscript refers to
zero **filtration drop** in the full physical charge. Identify
its cohomology with the orthogonal complement of the incoming
image in the outgoing kernel on each block. To choose a basis
in a one-dimensional space project a fixed test vector with
nonzero projection there and normalize by the positive norm.
For $S$ use the calibrated physical field if its units are
required. These choices, once fixed, apply to every product and
charge. In particular the two outputs at dimension fourteen
must use the same line and phase.

One can perform the construction with errors $O(M^{-0.95})$
using solely the finite matrices of Lift ranks §1. To justify
this, at every step form images or kernels at a threshold
$M^{-1/2}$ in the coordinates of that step, including the
inclusions of the lower dimensions. For a fixed matrix $A$
and approximants $A_l=A+O(M^{-0.95})$, the singular values
change by at most this last norm. Thus the selected dimensions
are eventually correct. The selected image projector differs
from the true one by $O(M^{-0.95})$: any unit vector in the
selected image has a preimage of bounded norm, so its component
normal to the true image is of that order. Equal dimensions give
the reverse estimate by principal angles. Apply this also to
the adjoint for kernels. In forming the cohomology space one
can use the kernel of the stacked outgoing map and the adjoint
of the incoming map. This avoids assuming exact containment
of the measured image in the measured kernel. If coordinates
on a subspace are needed project a fixed basis minor and
orthonormalize. All these operations are stable at the chosen
nonzero minors. Use the fixed symmetry projector for the output
sector **before** taking the orthogonal cohomology projection,
as an arbitrary row metric need not be invariant.

Denote the lines as follows. Charges in the reflected convention
are $-r\bmod4$.

| Symbol | $(N,r)$ | $w$ | $n$ |
|---|---|---:|---:|
| $S$ | $(2,2)$ | $3$ | $0$ |
| $X$ | $(6,2)$ | $7$ | $2$ |
| $Y$ | $(10,5)$ | $25/2$ | $5/2$ |
| $C$ | $(10,2)$ | $11$ | $4$ |
| $Z$ | $(12,4)$ | $14$ | $4$ |
| $U$ | $(14,5)$ | $33/2$ | $9/2$ |
| $V$ | $(16,7)$ | $39/2$ | $9/2$ |

Choose a bounded lift of an input top vector to $U_w$ by
the orthogonal section, then the compact projection onto its
symmetries. This last operation preserves its class. The lifts
need only be closed on the diagonal.

## 2. A single direction for the scalar test

In the physical associated graded cohomology write
\[
          X^2=p Z,\qquad SC=u Z,\qquad
          YX=v V,\qquad SU=g V .                                    \tag{1}
\]
For each ordered input pair $(A,B)$ in (1), let $a,b$ be
their dimensions and put $d=a+b$. Use $R=1/\log M$ at large
$M$ or the small-power choice of Point recovery (3). On the
fixed rows for $U_d$ measure the connected column of
\[
     Y_{a,l}(A_l;z+R e_4)\;Y_{b,l}(B_l;z).                           \tag{2}
\]
Here the arguments $A_l,B_l$ are the lifted row coordinates
computed in §1. The center $z$ is integrated against the test
of each row. Subtract the scalar expectation of the **entire**
pair times the exterior expectation as well as retaining the
centering of each reconstructed insertion. Keep this order of
the two inputs, including for $Y$ and $U$. Use the inclusion
matrices to discard all dimensions $<d$, then the symmetry
and cohomology projections of §1 at the output. Take the
coordinate in the chosen $Z$ or $V$ line.

**Proposition.** The four numbers so obtained satisfy
\[
   (\widehat p,\widehat u,\widehat v,\widehat g)
       =(p,u,v,g)+O(R^{0.9}) .                                      \tag{3}
\]
In particular the zero test is eventually a comparison with
$R^{1/2}$ in these fixed coordinates. A nonzero answer is
bounded below in modulus by a positive constant eventually.

**Proof.** By Point recovery (3), replacing both factors by
their actual fixed point fields on the chosen lifts costs
$O(M^{-0.95} R^{-K})$ on every row for a fixed finite $K$.
The distances from the exterior stay positive, and the inner
supports fit well within the heat margins. Powers of $1/R$
cannot defeat the stated power of $M$ with our logarithmic
choice. The physical pair column is at most a fixed inverse
power of $R$ by Expansion (2), so the errors of the measured
output projections also cost $o(R)$.

Use Expansion through $d$ for the actual pair, with the number
separate. Integrating the center gives the physical row vector
of its local coefficient at $e_4$ up to $O(R^{0.9})$.
The opposite-spin group acts transitively on the unit sphere
of real directions by quaternion multiplication. Both inputs
are scalars under that group. Rotating the local coefficient at
$e_4$ therefore gives a valid coefficient at the rotated
direction with the same error on the finite probes. Indeed
the exterior and center profile can first be inversely rotated,
ranging over a bounded separated class. Haar averaging these
coefficients amounts to the opposite-spin scalar projection.
It is essential to project **the local output**, since the
exterior probes can break the symmetry. This gives the spherical
coefficient on that sector. The remaining commuting weight
and charge projections give the required sector.

Finally, by Filtered multiplication (3) the difference from
the chain product is a filtered Hom boundary plus an error
$O(R^{0.9})$. On the top quotients the part of that boundary
acting on an input variation vanishes on the diagonal cycles.
The remaining part is an ordinary incoming boundary which
the last projection kills. This proves (3). In particular
dropping the lower coordinates **after** these measurements
does not require truncated Ward identities for a product with
one exact full field. $\square$

## 3. Comparing the products to the three lifts

Write $d_1Y=k_X X$, $d_1 U=k_C C$ and $d_1V=k_Z Z$
for the first lowering differential in these units. The signs
and consistency checks are
\[
               v k_Z=p k_X,\qquad g k_Z=u k_C .                      \tag{4}
\]
They follow by applying $d_1$ to (1) on the two sources.
Here $X$ has no outgoing target, and $S$ is even. For example,
if $p k_X\ne0$ then $v\ne0$, and the formula $k_Z=p k_X/v$
uses the **measured** normalization of the odd partner. If
also $u\ne0$, one has $k_C=g p k_X/(u v)$. There is no
division by an untested product or a source known only modulo
a possible rescaling.

Under the additional hypotheses of [Weight four](weight-four.md)
and $\xi>0$, $k_X\ne0$. In the secondary units there
$k_X=-\xi$ if the generator is chosen to be $Y_{\rm sec}$.
The two weight-four arrows have equal ranks. Survival would
require **both** $u$ and $g$ nonzero, since the surviving pairs
at each weight must have an invertible chiral action on the
final cohomology, by [the filtration argument](tower.md) and
[Above four](above-four.md) at $9/2$. Thus any of
$p\ne0$, $u=0$ or $g=0$ suffices for lifting both. Conversely,
$p=0$ and $v\ne0$ would imply survival by (4). If both
$p,v$ vanish while both $u,g$ are nonzero, (4) alone does
not decide the ranks. The independent rank formula then still
applies.

These are alternatives on the physical measurements. Neither
the numerical coefficient of a formal product in other units
nor finite examples with arbitrary charge matrices determine
the alternatives on the selected AP trajectory.

## 4. Arithmetic of the readout

[physical_projections.py](physical_projections.py) implements
the right inverse of the full row matrix, the bilinear
contraction of the two inputs and the subtractions on real
rational coordinates. For complex readings the pairing is
bilinear, while orthogonal projection and minimum norm use
the Hermitian metric. The outgoing-kernel projection need
not be applied separately in a scalar reading if the final
line lies in that kernel. The routine takes a basis of the
discarded span and a line as input.

Run [test_np_projections.py](test_np_projections.py) with
Python in isolated mode. It varies the conditioning of the
two reconstructions and the divergent lower and exact terms,
uses an oblique symmetry projection, and independently changes
all seven line units in (4). These are arithmetic tests on
synthetic data, without a sector measurement.
