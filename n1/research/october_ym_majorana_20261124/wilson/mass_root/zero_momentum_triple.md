# Cancellation of the massless zero-momentum one-loop spatial triple

At external mass and momentum zero, the spin matrix in [the ordered-forest one-loop formula](one_loop_triple.md) is scalar on every finite periodic torus. In particular the [physical-refinement integral](physical_one_loop.md) has exactly zero coefficient of $\Gamma=\gamma_1\gamma_2\gamma_3$. The finite thermal counterexamples at nonzero momentum use the same ordered forest.

## Elimination of zero-average gradients on zero modes

In this periodic auxiliary one-loop calculation, $D=D_W(I,0)$, $P=Q^\dagger Q$, $G_0=(D+P)^{-1}$ and $F=Q^\dagger J_0$. Its columns are fine constant spinors, so $DF=0=F^\dagger D$ and $G_0F=F$, $F^\dagger G_0=F^\dagger$. For a real linearized gauge field $A$ over all fine links write $V(A)$ for the fine first variation of $D_W$; its entries contain only the identity and individual gamma matrices, with adjoint color generators included. Infinitesimal site gauge transformations act by the commutator $[D,\xi]$ when the orientation of the gradient is chosen accordingly. Here $\xi$ multiplies by the adjoint generator of a real site potential and acts as the spin identity.

Suppose the ordinary average of $\xi$ in each 81-site cell is zero. Since $F$ is constant, $Q\xi F=0=F^\dagger\xi Q^\dagger$. Hence
$$
 G_0D\xi F=G_0(D+P)\xi F=\xi F,\qquad
 F^\dagger\xi DG_0=F^\dagger\xi(D+P)G_0=F^\dagger\xi .
$$
On replacing $V=V(A)$ by $V+[D,\xi]$, the change in the ordered exchange term is exactly
$$
 F^\dagger(V+[D,\xi])G_0(V+[D,\xi])F-F^\dagger VG_0VF
 =F^\dagger(V\xi-\xi V-\xi D\xi)F.                              \tag{1}
$$
Every term on the right has Clifford grade at most one. On these external columns the tadpole has the same grade bound for every fine field. Thus all higher Clifford coefficients are invariant under a zero-cell-average gradient. The proof uses the complete lifted inverse even when $D$ has a kernel.

## Reflection-invariant coordinates for the quadratic contraction

Take the real Gaussian gauge field on the tree section, extended by zero to all its forest links. Orthogonally decompose it as $A=A_\perp+\nabla\tau$, with $\nabla^\dagger A_\perp=0$ and the fine site potential $\tau$ chosen with total average zero. Write $\eta_X$ for its ordinary mean in the cell $X$ and let $\eta$ denote its lift constant on each cell. The linear map $A\mapsto(A_\perp,\eta)$ is a bijection onto the full transverse fine space and all coarse site potentials of zero total mean. In fact, given $A_\perp$ and the cell means, the condition $A_\perp+\nabla\tau=0$ on the 80 tree edges fixes all differences of $\tau$ within each cell; its mean then fixes the additive cell constant. This constructs the inverse uniquely, also for the globally harmonic fine links.

For the original mean of all 81 length-three straight paths in tree gauge, telescoping the three oriented differences at each offset gives the exact identity $B\nabla\tau=\nabla_c\eta$. The normalized Gaussian in the new coordinates thus has density proportional to
$$
 \exp[-\tfrac12\|dA_\perp\|^2-\tfrac12\|BA_\perp+\nabla_c\eta\|^2]
$$
relative to Euclidean measure on those two subspaces. The bijection has constant Jacobian, which cancels in the normalized expectation. In (1) use the site potential corresponding to $\tau-\eta$, whose cell means vanish. This permits evaluation of every grade at least two with the auxiliary field $A_\perp+\nabla\eta$. The action on this auxiliary linear field, its fine transverse constraint and its cell-mean lift are invariant under the spatial reflection $x_i\mapsto2-x_i$ in **each** coordinate $i$. Indeed centered cells are permuted, their 81 offsets are permuted, and the set of their straight paths is sent to the appropriate forward paths or the corresponding reverse coarse edge. The Euclidean measures, including the mean-zero constraint, are preserved. The same statement holds in the time coordinate for periodic spin.

The free fine Wilson operator and the complete $Q$ at zero field are covariant under these reflections and the constant external wave is invariant on sites. The spin lift $\gamma_5\gamma_i$ negates $\gamma_i$ alone. Thus every positive Clifford grade in the auxiliary spin matrix has zero expectation. For the original matrix (1) transfers this conclusion to every grade at least two. Grade one of the original periodic zero-mode matrix vanishes directly from $K(0)^TC=CK(0)$ and charge conjugation of a single gamma matrix; the same coefficient identity holds order by order. Global adjoint invariance makes the color block the identity. The periodic zero-mode spin matrix is scalar for every compatible box, so its infinite-volume integral is scalar as well.

The finite-volume Bloch coefficient is uniformly differentiable in $m,q$ by the fixed-size inverses, their gaps and their finite Laurent phases in [the physical expansion](physical_one_loop.md). Comparing with $m=q=0$ on the identical coarse gauge grid bounds the triple's one-loop coefficient by $C(|m|+|q|)$. Combining this with the uniform $O(g^4)$ expansion and $|m_*|\le C(g^2+q_N^2)$ and $q_N=3\pi/N=o(g_N^2)$ yields a dimensionless $O(g_N^4)$ bound for the remaining triple on the physical thermal ray. Its contribution divided by the coarse lattice spacing is not controlled by this bound.
