# A positive comparison on two link planes

## Boundary data of one sector

Use first the entire product of simply connected
simple groups upstairs in [the component count](count.md).
Allow commuting diagram and permutation holonomies with
identical representations, couplings and spin parameters
on identified summands, and a closed two-cochain in their
full centers with that local system. This enlarged set
of comparison data includes every projected physical
sector by [the lifting law](index.md). We shall need
restrictions of these data to subsets of the axes as
well. They need not all lift back to the physical group.
All references to a twisted integral in this calculation
use the **same untwisted divisor**.

Use axis 4 as time, of even length $2P$ with $P\ge2$.
The two open halves are $1,\ldots,P$ and $1-P,\ldots,0$,
with reflection $t\mapsto1-t$. Put the spin minus
and temporal automorphism $\alpha$ on the exit from
$P$ to $1-P$. Keep the three spatial automorphisms
on their seams independent of time. These frames
are obtained by parallel transport in a cut box.
Represent the spatial correction by $b$ at every
time and keep the remaining mixed corrections $c$
on exit faces. To see existence set the temporal part
of a relift one-cochain to one. On each spatial edge
start on the first slice and multiply the next value
by the given mixed face value or its inverse so that
the relifted mixed face is one. This is a recursion
on an interval, with the spatial endpoint action in
the twisted coboundary. Cube closure now makes all
successive spatial values equal, leaving the exit
condition that $\alpha(b)/b$ is a spatial coboundary.
No temporal primitive is asserted on the circle.
Choosing different cuts amounts to a common change
of frames and central relifts. These operations
preserve probability Haar and the adjoint hoppings.

At fixed crossing bonds set the entry links to one
and the connected part of every exit link to one by
connected gauges on the two distinct negative
boundary rows. Indeed the entry change at the initial
endpoint uses the inverse of that link. For an exit
$V\alpha$ at the final endpoint use $\alpha^{-1}(V)$.
These are independent choices at fixed crossing data.
Haar measures on every other link are preserved,
and each full half-word is invariant under these
gauges. Spin rotations are orthogonal on color,
with two copies on each filled Weyl space, so
the paired vacuum and filled bra have unchanged
orientations. Integrating the original crossing links
gives one. The remaining holonomy is still integrated.

For one simple group with the faithful $L$ of
[the finite action](finite.md), $l=\dim L$, define
the cut vector in Hilbert–Schmidt tensor powers by

$$
 \Xi(v)=\frac{L(v)\oplus\overline{L(v)}}{\sqrt{2l}},
 \qquad
 k(v)=f(v^{-1}\,\cdot\,)\otimes
 \bigoplus_{j\ge0}\sqrt{\beta_{\rm c}^j/j!}\,\Xi(v)^{\otimes j}.
$$

Here $\beta_{\rm c}\ge0$ is a comparison coefficient.
The kernel, linear in the second argument, is
$W_{\beta_{\rm c}}(u^{-1}v)$, since the second
factor uses $\operatorname{Re}\operatorname{tr}_L(u^{-1}v)/l$.
On several groups take the tensor product. For
tangential negative and positive links $u,v$ the
exit face in temporal-first orientation is

$$
 W(c\,\alpha(u)v^{-1})
       = W(u^{-1}\alpha^{-1}(c^{-1}v))
       = \langle k(u),k(\alpha^{-1}(c^{-1}v))\rangle .
$$

Here $W$ denotes the **product upstairs** of the
comparison weights, and $c$ includes the orientation
of this face. The spatial automorphism on that link
cancels because it commutes with $\alpha$. Centrality,
inversion and equality of the identified weights
give the first equality. The change of the second
vector extends to a unitary on the closed span,
as it and its inverse preserve the kernel. The entry
has identity action. The interior weights on the
two halves agree under reflection, including their
common corrections. This proves the gauge part of
the cut without commuting representatives of the
four holonomies in the original group.

## The two fermion channels

In the [paired space](frame.md) take
$\mathcal P=\exp((a^\dagger)^TJ a^\dagger/2)|0\rangle$,
the filled plus bra $\Omega_+$ and
$D_X=-X_{\rm op}^T C X_{\rm op}/2$ of
[the mass direction](refit.md). With an arbitrary
real insertion parameter $\mu$ and heat time $u\ge0$,
the comparison uses the ket

$$
 e^{\mu D_X}\bigwedge(e^{uH_W})\mathcal P .
$$

The formula is a product on invariant factor orbits,
so their two parameters can differ. For an ordered
centered field use $iX_{\rm op}$, and for a whole
raw word $i(a+J a^\dagger)$ with the actual order
of the [contact law](frame.md). Put
$R=\gamma_4\,\mathrm{chir}$ and $S=JR=C\gamma_4$.
Include site reflection in the following antilinear
multiplicative map on operators,

$$
 \Theta_p a^\dagger(v)=-i a(Rv),\quad
 \Theta_p a(v)=i a^\dagger(Rv),\quad
 \Theta_p X_{\rm op}=iS X_{\rm op}.
$$

Here creation is linear and removal conjugate linear
on vectors. The coordinate columns transform by
$iR a$ and $-iR a^\dagger$ respectively.
Use $R^T=-R$, $R^T R=1$ and $JR=RJ$.
The same column formula holds for $a+J a^\dagger$.
For $k$ letters of parity $q$, field reversal and
conjugation give
$A(\Theta F)=i^k(-1)^{k(k-1)/2}\Theta_p A(F)
=i^q\Theta_p A(F)$, with $A$ the field-order insertion.
Also $S^T C S=-C$, so the two restrictions of the
mass exponential are exchanged. Interior hopping
generators $A_+=d\Gamma(QH_W Q)$ and $A_-=\Theta_p A_+$
are the restrictions to the positive and negative
halves. Here $Q$ retains the positive sites and
$d\Gamma(K)=(a^\dagger)^T K a$. Indeed the reflected
interior matrix is $-R H_W R^T$ after site exchange
by [the reflected Wilson identity](block.md), and
reordering gives zero trace by the diagonal spin
trace.

For operators of parity $q$ supported in the positive
half use $[Y,Z]_q=i^q(\Theta_p Y)Z$. In an orthonormal
spin basis on a boundary site take
$v_{0j}=(1-\gamma_4)e_j/2$ at entry and
$v_{1j}=(1+\gamma_4)e_j/2$ at exit. Tensor with the
real color basis. If the color matrix at this cut is
$O$, sum the two types
$[a(v_{bi}),a(v_{bj})]_1$ and
$[a^\dagger(v_{bi}),a^\dagger(v_{bj})]_1$ against
its row-column entries, pairing the same spin and
site basis index. Here $i,j$ distinguish the two
colors for that spin index. Their unsummed value is

$$
 -a^\dagger(Rv_{bi})a(v_{bj})-
                         a^\dagger(v_{bj})a(Rv_{bi}).
$$

With $O=1$ at entry and the differential of
$\alpha^{-1}$ at exit the negative-row, positive-column
blocks and their adjoints are precisely

$$
 -\mathrm{chir}(1-\gamma_4)/2\otimes1,\qquad
 +\mathrm{chir}(1+\gamma_4)/2\otimes O .
$$

The backward exit hop has the extra spin minus,
and $R(1+\gamma_4)=-\mathrm{chir}(1+\gamma_4)$.
This verifies the entire $d\Gamma(H_W)$ including
the two crossing sums $C_0,C_1$ on all colors.

## Layer products and the cut inequality

On the positive half put
$Y=(a^T P_+J^*a+(a^\dagger)^T P_-J a^\dagger)/2$,
using the chiral projections. Then
$\mathcal P=e^{\Theta_p Y}e^Y\Omega_+$.
Indeed $1-a_1a_2$ adds the empty state to a
filled plus pair and $1+a_3^\dagger a_4^\dagger$
adds a filled minus pair to the empty state.
The even products commute and $R^T J R=J$.
The filled state factors over the halves.
Its annihilators $P_+a^\dagger,P_-a$ are exchanged
up to unitary transformations by $\Theta_p$.
Commuting them through a word gives conjugate half
matrix elements, with zero for odd words.

For $l'$ layers take the ordered product

$$
 \left[e^{r A_-}e^{r A_+}(1+r C_0)(1+r C_1)\right]^{l'},
                           \qquad r=u/l'.
$$

Each single-layer error is at most $C r^2$ at this
fixed lattice, uniformly on the compact links by
the exponential series. The norm of each factor is
at most $e^{C r}$. Thus the total error is at most
$C u^2 e^{C u}/l'$, also after integration at fixed
lattice. Use the product over orbits for distinct
parameters. Split the channel coefficients by
$\sqrt r$ on each side. Anticommuting operators
in the disjoint halves gives

$$
 [Y,Z]_q[Y',Z']_{q'}=[YY',ZZ']_{q+q'\bmod2} .
$$

In particular the minus for two odd terms cancels
$i^2$. At each layer use the direct sum of an
identity coordinate and the two channel spaces on
each boundary. The crossing operator is orthogonal
on this space and the product of all layers is
unitary on their tensor product. Half expectations
retain exactly the strings of the parity of their
insertion. A mixed-parity full expectation is zero.

For each channel string integrate the positive
half matrix element with its interior gauge weights
and the tensor product of the crossing gauge vectors.
Take the direct sum over strings. The negative half
integral on a reflected word is the conjugate vector,
by the preceding order calculation. With $v_F$ the
resulting vector for a positive half-word $F$, the
comparison integral at that layer count is

$$
 \widetilde I_{b,c,\alpha}((\Theta F)G)
     =\langle v_F,U_{c,\alpha}v_G\rangle ,
$$

where $U_{c,\alpha}$ is the tensor product of the
indicated unitaries. Spatial holonomies are implicit
in $b$ and unchanged. The squared norms are the
integrals with **temporal holonomy one and all exit
corrections one**, still antiperiodic in time.
The doubled spatial correction is closed because
the two spatial data agree and are independent of
time. Taking the layer limit proves

$$
 |\widetilde I_{b,c,\alpha}((\Theta F)G)|^2
 \le\widetilde I_{b,1,1}((\Theta F)F)\,
    \widetilde I_{b,1,1}((\Theta G)G).
$$

Both factors are nonnegative. This is the simultaneous
diagram and central correction version of
[the magnetic cut](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/flux_reflection.md)
and [the component cut](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/component_reflection.md).
It applies to arbitrary sums of half-words, with the
zero mixed-parity entries kept. A proper signed
permutation transports the calculation to any other
axis with its spin lift. All four spin seams are
preserved since the sum of winding numbers modulo
two is invariant under signed permutation.

In particular taking empty words and removing
one direction at a time gives
$|\widetilde I_{b,c,\alpha}(1)|\le\widetilde I_{1,1,1}(1)$
where the final integral has **all** twists trivial.
Already trivial directions can be left trivial
by choosing the spatial cochain pulled back from
the remaining directions. Equivalently each
replacement restricts the data to the spatial
subtorus and pulls them back constantly. It thus
commutes, on classes, with removing any further
direction. This estimate is on the comparison.
It will be transferred with its own scalar and
positive divisor.

## Positivity of the folded sum

For the full component statement one can instead
keep the actual cosets in [the finite action](finite.md).
Fix the three commuting spatial components
$\boldsymbol b$, put $L_0=C_F(\boldsymbol b)$ and
index the exit by the **inverse** of $f\in L_0$.
Take lifts $g\in G$ of $f$ in the inverse image
of this centralizer. Use connected gauges to set
the entry to one and exit to $g^{-1}$ as before.
The exit face weight now reads
$W(g^{-1}u g v^{-1})=W(u^{-1}g v g^{-1})$ on
the original cosets. The cut vectors of this
positive kernel carry $k(v)\mapsto k(g v g^{-1})$.
The spin action is $\operatorname{Ad}_{\rm ss}(g)$
on the semisimple Lie algebra. Use the actual group
multiplication here, with the central torus boson
included in the folded gauge weight. The paired
comparison can omit the central spin summand.

At each exit vertex a connected gauge rotates the
half vector by the same gauge on the tangential
kernels and the corresponding channel indices.
To see the index order, conjugate the half matrix
element back. The old vector $e_j$ becomes
$\operatorname{Ad}(h)^{-1}e_j$ for the vertex
change $h$. Its coefficient at $e_i$ is
$\operatorname{Ad}(h)_{ji}$. Thus invariance of the
interior integral puts $v_F$ in the fixed subspace
under the independent connected boundary gauges.
The action of $g$ preserves this subspace by normality.
Two lifts of the same element of $L_0$ act identically
there, since their difference is a constant connected
gauge at exit. Hence the action on this subspace is
a true representation of $L_0$, even for a nonsplit
extension. In particular for any subgroup $K$ of
$L_0$ and unitary representation $\rho$ of $K$,

$$
 |K|^{-1}\sum_{\substack{f\in K\\\mathrm{counting}}}
    \widetilde I_{(\boldsymbol b,f^{-1})}((\Theta F)G)
                            \otimes\overline{\rho(f)}
$$

is a positive kernel in $F,G$. At each layer this
is the orthogonal projector onto the invariants
of the tensor representation between the two
boundary vectors. The finite matrix inequalities
pass to the layer limit. The half-words must be
the same at all these temporal choices. In passing
to the physical theory one uses this conclusion
on the subgroup acting trivially on the torus,
where the central free spin integral is the same
factor. The other temporal choices require the
separate [central estimates](free_measure.md).
