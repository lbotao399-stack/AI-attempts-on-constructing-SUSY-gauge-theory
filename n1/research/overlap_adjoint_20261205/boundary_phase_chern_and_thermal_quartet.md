# A physical-scale gluino quartet on every admitted field

Issue #305, C14, input `0af958e29b4e44f5f0eec24c434706864b44e8c8`. Li Botao, operator. OpenAI Codex, calculation. Let $D$ be the original, massless, half-normalized adjoint overlap at the original antiperiodic thermal boundary condition, on a cubic lattice of side $N=32b$. Then its fourth smallest singular value satisfies
$$
 \boxed{\ \sigma_4(D)\le\frac{2\sqrt2\,\pi}{N},
        \qquad b\,\sigma_4(D)\le\frac{\sqrt2\,\pi}{16}<1.\ }        \tag{1}
$$
This is fieldwise on the entire original plaquette collar. The proof computes the degree-four Chern character of the positive Wilson spectral subspace over four **auxiliary** boundary phases. Its absolute value is three on every field. The fermionic measure and the operator in (1) use only the original thermal seam.

## The positive projection over the torus of boundary phases

Multiply each original complex covariant forward shift $T_\mu$ by $e^{i\theta_\mu/N}$ and its inverse by the conjugate phase. Write $H(\theta)$ for the Hermitian mass-one Wilson kernel and $P(\theta)=(1+\operatorname{sign}H(\theta))/2$. Every plaquette is unchanged, so $H(\theta)^2\ge1/2$. The parameter $\theta$ ranges over four circles of period $2\pi$. A period shift conjugates the site space by a fixed diagonal unitary (multiplication by a position-dependent scalar phase). These unitaries commute with one another and with chirality. They supply constant transition matrices for a flat ambient bundle. Equivalently, conjugate by a diagonal phase linear in the site coordinates to put each $e^{i\theta_\mu}$ on the wrapping links only. In these seam coordinates the matrices are genuinely periodic and the ambient bundle is trivial; the two descriptions give isomorphic projection bundles.

On the distributed-phase cube compute the second Chern character number by
$$
 -\frac1{8\pi^2}\int_{[0,2\pi]^4}
        \operatorname{Tr}\bigl(P(dP)^4\bigr).                         \tag{2}
$$
Here products of matrix-valued forms use exterior multiplication in the parameter directions. The connection obtained by projecting the flat derivative has curvature $P(dP)^2P$ because $P(dP)P=0$. The trace of its curvature square yields (2). The Chern–Weil formula makes this number independent of the connection, invariant under smooth projection homotopies and additive under direct sum. In particular its evaluation agrees in the two phase descriptions. These are the ordinary complex bundle and trace; the auxiliary phases need not preserve the real structure of the Majorana field.

At identity links Fourier transform splits the positive projection into one four-spin symbol per thermal momentum and color. In the mass-one symbol the five Hermitian anticommuting Clifford matrices are $i\,\mathrm{chir}\,\gamma_\mu$ for the four axes and $\mathrm{chir}$. The coefficients in the sign are the unit vector obtained by normalizing
$$
 (\sin k_1,\ldots,\sin k_4,\ \sum_{\mu\ {\rm axes}}(1-\cos k_\mu)-1).
$$
As the four phases run over their cube, all shifted momentum cells together cover the momentum torus once, with the temporal half-grid shift retained. For a single color the projection of this unit vector $n$ is $(1+n\cdot\Gamma)/2$, where $\Gamma$ lists those five matrices. Antisymmetrization eliminates repeated labels in the trace of its four derivatives; the term without $n$ vanishes, and the trace of the five distinct matrices is $\pm4$ in the chosen spin orientation. Hence the pulled-back four-form in the trace is $\pm\epsilon_{ijklm}n_i\,dn_j\,dn_k\,dn_l\,dn_m/8$, with labels of the oriented five-dimensional Euclidean Clifford basis. Its integral on the unit four-sphere before division by eight has magnitude $4!\,8\pi^2/3=64\pi^2$. The map has degree of absolute value one: its only preimage of the negative fifth axis is $k=0$, and the first four coefficients have independent derivatives there. Thus (2) has magnitude one for one color, three for the adjoint. Its sign is fixed by one common Clifford and momentum orientation.

## Comparison for arbitrarily small plaquettes

Consider any side-$n$ cubic lattice in the same complex adjoint representation with largest represented plaquette chord $e$, including all boundary phases. For a cell width $L$ dividing $n$, use the increasing-coordinate forests of [the translated-cell estimate](running_overlap_spectral_density.md). Each interior represented edge in the tree frame differs from identity by at most $3Le$, by adjacent interchanges and unitarity. Crossing edges are unrestricted and occupy a fraction $1/L$ in each direction. The thermal scalar seam is fixed in both comparisons. Thus in a gauge independent of the phases the normalized Hilbert–Schmidt differences of the shifts from the free shifts are bounded by $C(Le+L^{-1/2})$. Normalized here means divided by $\sqrt{12n^4}$ on the complete spin/color/site space. The same bound holds for $H-H_{\rm free}$ and for every $n\partial_{\theta_\mu}(H-H_{\rm free})$, since these are finite sums of the same forward and inverse shifts with bounded coefficients. It is uniform on the distributed-phase cube. All $n\partial_{\theta_\mu}H$ are bounded in operator norm independently of $n$.

For $e\le1/60$ use one closed Riesz contour around the positive spectral interval inside $[1/\sqrt2,7]$ staying a fixed distance from both spectral intervals. The resolvent identity bounds the normalized Hilbert–Schmidt difference of the resolvents by $C(Le+L^{-1/2})$ on this contour. Its integral gives the same estimate for $P-P_{\rm free}$. The differentiated projection is the integral of the resolvent times the differentiated kernel times the resolvent. Subtraction of the three factors gives that same difference bound for $n\partial P$, with a uniform operator norm bound for each separate $n\partial P$. Telescope the five factors of the trace in (2). A normalized trace of a product is bounded by the normalized Hilbert–Schmidt norm of any one factor times the operator norms of the others. The four derivatives contribute $n^{-4}$, canceling the site multiplicity in the full trace. The difference of the two **unnormalized characteristic numbers** is therefore at most
$$
 C(Le+L^{-1/2}).                                                      \tag{3}
$$

## Why the comparison computes the number on the original collar

Apply the represented-edge subdivisions of [the full-field index proof, sections 1–2](nonabelian_center_index.md). After $j$ complete rounds the side is $n=3^jN$ and $e\le4^{-j}/60$. For (2) one needs a homotopy for the entire parameter family at every split. In seam coordinates take the same parameter-independent SO(3) transverse geodesics as in that proof and put each scalar wrap factor on the appropriate terminal child link. In a split direction $\mu$ the longitudinal shift is the child three-cycle times $\operatorname{diag}(T_\mu(\theta),1,1)$ in the slot identification; transverse wrap phases and thermal signs are identical in all slots. The scalar factors commute with every represented link, and cancel from all plaquettes. Hence the true and copied transverse shift comparison has exactly the same operator-norm bound $4h(e_{\rm step})$, where $h(u)=2\arcsin(u/2)$ and $e_{\rm step}\le1/48$ is the intermediate plaquette bound. This is strictly below the copied Hermitian gap $\sqrt{1-30e_{\rm step}}$. Linear interpolation of the Hermitian kernels stays gapped uniformly in all phases.

Rotating the child three-cycle in $SO(3)$ to $\operatorname{diag}(1,-1,-1)$ preserves the same commutator gap, because the copied transverse shifts commute with the slot rotations. The endpoint is the original kernel and two extra kernels $\mathrm{chir}(1+W_\perp(\theta))$, where $W_\perp$ is the sum of transverse Wilson increments. The two extra kernels contract to $\mathrm{chir}$ by multiplying $W_\perp$ by a real scalar in $[0,1]$; the Hermitian part of $1+sW_\perp$ is at least one throughout. These homotopies are periodic in the seam phases. Functional calculus gives a homotopy of projection bundles to the direct sum of the original positive bundle and two constant positive chiral bundles. Thus (2) is exactly unchanged at each split, including its sign. This proves family invariance directly; constancy of the ordinary finite index alone would not compute (2).

In (3) take $L=3^{\lfloor j/2\rfloor}$. Both terms tend to zero while the original bundle number remains exactly constant. The free number on every refined lattice is the same signed three by the explicit momentum calculation. Hence the original number equals that signed three on every admitted field.

## Return to the original thermal operator

The donor identity $D(\theta)P(\theta)=P_+P(\theta)$ uses the constant positive chirality projection $P_+=(1+\mathrm{chir})/2$. On the complementary Wilson subspace $D(\theta)(1-P(\theta))=(1-P_+)(1-P(\theta))$. If $D(\theta)$ were invertible for every phase, its restrictions would give bundle isomorphisms onto the two fixed chiral subbundles: injectivity follows from invertibility, and surjectivity onto each summand follows by decomposing the inverse image of any vector in that summand. The positive chiral bundle is flat and has zero (2). The signed three forces a phase with a zero mode. [November overlap action on the projected columns](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L52-L63).

Represent that phase with all $|\theta_\mu|\le\pi$. In distributed coordinates the mass-one kernel changes from the physical kernel by at most $4\pi/N$: in each axis the forward and inverse terms act on complementary orthogonal spin projections and the shift changes by $|e^{i\theta_\mu/N}-1|\le\pi/N$. For two Hermitian kernels $H,H'$ with the common gap $g=1/\sqrt2$, the integral of their resolvent difference on the imaginary axis gives
$$
 \|\operatorname{sign}H'-\operatorname{sign}H\|
 \le\frac{\|H'-H\|}{\pi}\int_{-\infty}^\infty
                 \frac{du}{g^2+u^2}=\frac{\|H'-H\|}{g}.
$$
Apply $D(0)$ to a unit null vector at the selected twist and use the donor factor $1/2$. This bounds its least singular value by $2\sqrt2\pi/N$. Back at the physical seam every nonreal eigenpair has equal even multiplicities and equal singular value; an exact nullity is a multiple of four by the original center-index and quaternionic identities. The bound is strictly below one at the stated periods. These facts prove (1). Exact and nearly zero modes and their physical visibility still require the integrated C14 estimate.

Signed by OpenAI Codex.
