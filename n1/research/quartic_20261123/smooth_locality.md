# Smooth-cell inverse bounds and locality at every fixed tree order

This is an analytic lemma for a separately proposed joint stationary block. It does not prove that a specified blocking functional is BV canonical, and does not establish the quartic Ward equation for the gauge action presently in the repository.

## Setting

Use a flat four-torus with positive integer periods, or Euclidean space with unit cells. All constants below are independent of the periods. Let rho be a nonnegative smooth function of integral one supported in [-1/16,1/16]^4, and set

$$
w=(8/7)^4\,\mathbf1_{[-7/16,7/16]^4}*\rho.
$$

Then w is smooth, supported in the unit cell, and has integral one. Write B for its cell-by-cell averaging operator, and B-dagger for its Hilbert-space adjoint. The construction is scalar in spin and color. The norms are continuum L2 and lattice ell2, as appropriate.

Young's convolution inequality gives

$$
\|w\|_2^2\le(8/7)^4=4096/2401<2,
\qquad
\|w-\mathbf1_{\rm cell}\|_2^2=\|w\|_2^2-1\le1695/2401<1.
$$

The disjoint cell supports give ||B||=||w||_2, and B-dagger maps ell2 to H^m for every nonnegative integer m, with a norm determined by the derivatives of w, independent of volume.

## The cell inequality

Let Pi denote ordinary unit-cell averaging only in this proof. Cell Neumann Poincare gives

$$
\|u-\Pi^\dagger\Pi u\|_2\le\pi^{-1}\|\nabla u\|_2.
$$

Since the mean of w is one,

$$
\|\Pi u\|_2\le\|Bu\|_2+
\|w-\mathbf1_{\rm cell}\|_2\,\|u-\Pi^\dagger\Pi u\|_2.
$$

Combining the two estimates with the triangle inequality proves

$$
\boxed{\|u\|_2\le\|Bu\|_2+(2/\pi)\|\nabla u\|_2.}
$$

## Bosonic and ghost inverse

On H2 let H=-Delta+2 B-dagger B. Its quadratic form obeys

$$
\|u\|_2^2\le2\|Bu\|_2^2+(8/\pi^2)\|\nabla u\|_2^2
\le\langle u,Hu\rangle,
$$

because pi^2>8. Thus H>=1 and ||H^{-1}||<=1. This applies componentwise to the Feynman-gauge vector operator and to the ghost propagator's scalar operator. Grassmann parity changes contractions, not this analytic estimate.

## Fermionic inverse

Let L=slash-partial+2 B-dagger B on H1, with anti-Hermitian Euclidean slash-partial. For a unit spinor set r=||Lu|| and b=||Bu||. The real part of the quadratic form gives 2b^2<=r. Moreover

$$
\|\nabla u\|_2=\|\not\partial u\|_2
\le r+2\|B^\dagger\|b\le r+4b.
$$

The cell inequality yields

$$
1\le\sqrt{r/2}+(2/\pi)(r+4\sqrt{r/2}).
$$

If r<=1/16 then sqrt(r/2)<1/5 and pi>3 would imply

$$
1<1/5+(2/3)(1/16+4/5)=31/40,
$$

a contradiction. The same argument applies to L-dagger. Closed range and the zero adjoint kernel imply surjectivity. Therefore ||L^{-1}||<=16, uniformly in volume.

## Weighted inverse bounds

Let phi be real and 1-Lipschitz. The diameter of a unit four-cell is two. The integral kernel of B-dagger B is nonnegative within a cell. Since w is bounded by 4096/2401 and has integral one, its row and column bounds are below two. Therefore the conservative bound

$$
\|2e^{\lambda\phi}B^\dagger B e^{-\lambda\phi}-2B^\dagger B\|
\le8(e^{2\lambda}-1)
$$

is valid. A smaller coefficient is possible but is unnecessary here.

For the Dirac operator, conjugation adds a bounded operator of norm at most lambda. With lambda=1/1024, use exp(1/512)<=512/511 to obtain

$$
\lambda+8(e^{2\lambda}-1)
\le8703/523264<1/32,
\quad
1/32-8703/523264=7649/523264.
$$

The inverse Neumann series gives

$$
\boxed{\|e^{\lambda\phi}L^{-1}e^{-\lambda\phi}\|\le32.}
$$

For H the conjugated Laplacian is not a bounded L2 perturbation. Use its H1 quadratic form instead. Integration by parts gives

$$
\operatorname{Re}\langle u,e^{\lambda\phi}(-\Delta)e^{-\lambda\phi}u\rangle
=\|\nabla u\|_2^2-\lambda^2\|u\nabla\phi\|_2^2.
$$

Consequently its weighted coercivity is at least

$$
1-\lambda^2-8(e^{2\lambda}-1)
\ge527433217/535822336>1/2.
$$

Lax-Milgram, or coercivity together with the adjoint argument, gives

$$
\boxed{\|e^{\lambda\phi}H^{-1}e^{-\lambda\phi}\|\le2.}
$$

On the infinite lattice first truncate phi and pass to the limit. On finite tori distance is the periodic distance. No second derivative of a Lipschitz phi is needed for the quadratic-form estimate.

## Fixed-order continuum tree coefficients

The bounds just proved are L2 bounds. Derivative locality follows by local elliptic estimates, using the smooth finite-range kernel B-dagger B; it should not be claimed by differentiating an arbitrary Lipschitz weight twice. On enlarged unit cells, elliptic bootstrap gives off-diagonal inverse bounds in any fixed Sobolev order, with the same exponential rate and volume-independent constants depending on w and that order.

For the physical sharp-cell version, the weaker regularities A,c,bar-c in H2 and psi in H1 already suffice for the ordinary renormalizable action. In four dimensions H1 embeds continuously in L4, while H2 embeds in every finite Lp. Hence A partial A, psi psi, partial(Ac), and A psi lie in L2; A^3 lies in L2 by H2 to L6. Laplace inverses restore H2 and Dirac inverses restore H1. This rules out an automatic tree divergence caused merely by sharp cell averages in the physical sector.

The smooth version also handles externally blocked antifields: B-dagger times any lattice antifield is smooth with controlled H^m norms. A convenient common function space is H4 for all differentiated continuum fields and antifield profiles. In dimension four H3 is a multiplication algebra. Every fixed polynomial interaction with at most one spacetime derivative has variational sources in H3. The Dirac inverse gains one derivative and the bosonic/ghost inverse gains two. Induction therefore gives well-defined coefficients for every fixed tree, including derivative vertices of the ordinary gauge-fixed extended BV action. Algebraic auxiliary fields should be eliminated or treated separately with their own regularity; their inverses do not gain derivatives. Rigid ghosts are retained as finite-dimensional formal parameters, not cell-averaged spacetime fields.

No loop integral occurs in this statement. It does not supply ultraviolet renormalization of quantum diagrams.

## Exponential bound in external tree length

At each fixed order there are finitely many tree topologies. Resolve each continuum integration into unit cells. Local Sobolev multiplication bounds control each vertex, and each inverse edge contributes an exponential in its endpoint cell distance. If the sum of edge lengths is denoted by the total length of that embedded tree, it bounds below the minimal connected tree length of the external cell centers, up to a fixed additive constant per edge due to cell diameters.

Split each edge exponential into two equal rates. One half supplies exp(-lambda times external-tree-length/2). The remaining half is summable over internal cell centers: orient the finite tree from one external cell and use the finite lattice sum of exp(-lambda distance/2) for each newly summed internal vertex. This gives a finite constant at each order, independent of torus volume. With the conservative chosen lambda, an available external decay rate is 1/2048. Constants may grow with the order; no all-order convergence claim follows from this estimate alone.

## Essential BV qualification

These analytic estimates establish that a properly specified stationary BV tree transfer has finite, exponentially local coefficients. They do not turn arbitrary Gaussian blocking penalties into a BV-canonical construction. A full claim must separately supply the odd symplectic pairing, the canonical blocking map or equivalent BV pushforward kernel, nonminimal fields and a legitimate gauge-fixing Lagrangian, and the treatment of rigid supersymmetry/translation ghosts. The Gaussian masses in H and L cannot simply be added to the original master action and presumed to preserve the classical master equation.

Likewise, an analytic transferred master action would still need its precise relation to the requested lattice supersymmetry transformations and gauge algebra established. This lemma does not solve the existing repository's quartic Ward obstruction by itself.

### A direct conditional stationary master identity

There is a concrete route to supplying the algebraic step. Start with a full gauge-fixed fine BV action satisfying the classical master equation. Restrict fine antifields to B-dagger applied to coarse antifields. Add an even, ghost-number-zero quadratic form in the difference between coarse fields and B applied to fine fields. Define the coarse action by stationary elimination of fine fields. This is a separate construction, and the Gaussian must pair ghosts with antighosts and use the correct antisymmetric form for Majorana components.

The stationary equations identify the derivative of the fine action in fine fields with B-dagger applied to the derivative of the effective action in coarse fields. The envelope theorem identifies the derivative of the effective action in coarse antifields with B applied to the derivative of the fine action in fine antifields. Their graded contraction is exactly the fine classical master equation. Thus the effective master equation follows, with no assumption that the Gaussian alone is supersymmetry invariant. Correct left/right derivative conventions and the pairing adjoint are essential.

A nonminimal gauge-fixed fine master action is still needed to realize the stated elliptic Hessians. Algebraic auxiliary fields may be eliminated by their stationary equations while their antifields are set to zero; the corresponding fine field derivatives then vanish in the master identity. This avoids assigning an unjustified smoothing property to an algebraic propagator. Rigid ghosts can be retained as unchanged finite-dimensional BV coordinates. The identity must include their contribution if they have nonzero BRST variation.
