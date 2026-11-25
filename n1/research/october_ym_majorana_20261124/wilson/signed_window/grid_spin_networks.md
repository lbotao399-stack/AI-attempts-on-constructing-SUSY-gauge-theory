# Spin networks and the trace law on a physical thin grid

For a finite cubic grid with the [joint physical thin-link law](physical_thin_grid.md), each positive edge has independent probability Haar in the limit. For an edge traversed repeatedly use the same edge variable each time, and use its inverse on reversal. This rule fixes all Wilson networks, including intersecting paths. Indeed, for each edge insert the tensor product of the unitary representation matrices of its positive traversals and the dual matrices of its negative traversals (the latter have their two contractions reversed). Its integral is the orthogonal projector onto the invariant tensors of that tensor product. Left invariance puts its image in the invariant subspace, inversion invariance gives self-adjointness, and the integral is the identity there. Contract these edge projectors in the prescribed order at the vertices. This is the exact limiting expectation. The total variation theorem gives the same expectation multiplied by the actual marginal of each allowed source coefficient or bounded averaged-history spectator, up to its stated error.

For a simple closed contour, Haar invariance gives a single Haar group element. Write $q=\operatorname{tr}_{\mathbf2}(W)/2$. With $\theta$ the eigenangle in $[0,\pi]$, Haar measure on the unit three-sphere has angular density $2\sin^2\theta/\pi$, and $q=\cos\theta$. Thus $q$ has density $2\sqrt{1-q^2}/\pi$ on $[-1,1]$. Reflection gives zero odd moments. Integration by parts, or the beta integral, gives
$$
 \mathbb E q^{2k}=\frac{2}{\pi}\int_0^\pi \cos^{2k}\theta\sin^2\theta\,d\theta
 =\frac{(2k)!}{4^k k!(k+1)!},\qquad k=0,1,2,\ldots .
$$
For a winding loop followed twice its normalized trace is $2q^2-1$, hence its expectation tends to $-1/2$. For two independent grid cycles meeting only at a vertex, let $A,B$ denote their independent Haar transports, at that common root. By Schur's lemma $\int ABA^{-1}dA=(\operatorname{tr}_{\mathbf2} B/2)I$. Consequently
$$
 \mathbb E\big[\operatorname{tr}_{\mathbf2}(ABA^{-1}B^{-1})/2\big]
 =\mathbb E q^2=1/4 .
$$
Independent finer-grid edges concatenate to independent coarse-grid edges when the coarse segments have disjoint interiors. All these moment prescriptions therefore agree on nested grids. They describe bare parallel transports; the local stress-trace test of the October continuum construction has its own physical normalization.
