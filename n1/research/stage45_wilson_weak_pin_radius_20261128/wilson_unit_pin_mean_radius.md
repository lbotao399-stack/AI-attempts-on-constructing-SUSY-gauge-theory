# Strict intrinsic source contraction at the original Wilson pin

Keep the original normalized ratio-three W5 step, including its unit
Majorana pin and physical coarse normalization \(\sqrt3\). Let
\[
 M(U,m)=D_W(U,m)+Q_U^\dagger Q_U,\qquad
 B(U,m)=\sqrt3 M(U,m)^{-1}Q_U^\dagger .
\]
Use a Euclidean operator norm on the complete spin-color block at a
site and sum the blocks in a row over their target sites.
This differs from the frozen canonical coordinate row, which is known
to fail for allowed flat root frames. The block norm is invariant under
those frames. There is a strict uniform contraction in this block
norm at the original unit pin, including a fixed small real intrinsic
curvature, complex Pauli coefficient, support-weight and mass domain.
It yields a common Gaussian Grassmann source radius with this invariant
norm. The exact normalized physical field and the pin are unchanged.

## An infinite-volume certificate at identity

On the infinite fine lattice set \(M_0=D_0+P\), where \(P=Q^\dagger Q\)
averages the \(3^4\) sites within each centered cell. At identity
the color factor is the identity and the remaining spin block is
four dimensional. In full spin-site block row norm the verifier
constructs an explicit compactly supported rational spin kernel \(J\)
and checks bounds on
\[
             \|J\|_{\rm row},\qquad
             \|M_0J-Q^\dagger\|_{\rm row}.
\]
The finite candidate is expressed in the sixteen Clifford monomials.
There are nine coarse displacement units in each direction from
its center. The arithmetic check includes the neighboring support,
all 81 fine cell offsets, all matrix entries and the complete
within-cell mean projection. It tests the original infinite
operator on this finite candidate, with zeros outside its support.
There is no approximate boundary condition in the residual test.
Finite Fourier computation is used only to choose the integer
candidate. All final norm bounds and residual identities use
integers or rational arithmetic.

The trial Clifford coefficients at the 81 offsets are assigned from
five arrays using signed permutations of the axes and the corresponding
spin gamma matrices. Each such Clifford change is induced by unitary
spin conjugation. Thus the spin operator norm of the trial kernel
is bounded by the maximum over the five arrays. The verifier bounds
the largest spin norm from the row sum of its Hermitian Gram matrix.
Rounding to the \(10^{-9}\) Gram input grid adds the explicit
per-matrix operator error used in the code. The residual is tested
independently at every offset, so exact invariance of the rounded
candidate under a stabilizer is unnecessary. The residual operator
norm is bounded by the sum of its absolute Clifford coefficients.

To convert the residual to a true mean bound, it suffices that
\(\|M_0^{-1}\|_{\rm row}<850\). Here is a direct real-space proof.
The Neumann energy of the internal bonds of a side-three cell is
at least \(1/2\) on the mean-zero subspace, by the one-dimensional
side-three spectrum and tensor addition. Thus
\(\operatorname{Re}M_0=W+P\ge I/2\).
Fix a fine site \(x_0\), let \(f(x)=\sum_\mu|x_\mu-x_{0,\mu}|\),
and set \(s=\log(10/9)\). On the exponentially conjugated precision
the change of the Hermitian Wilson part costs
\[
              4(\cosh s-1)+2\sinh s .
\]
The scalar symmetric adjacency factors in each of four directions
cost \(\cosh s-1\) per direction. The Hermitian parts gained from the
skew hops are gamma matrices times one-axis signed adjacency,
each of norm at most \(\sinh s\). The one-axis operators commute
across directions, since \(f\) is separable, and the gamma matrices
anticommute. Their joint norm is at most \(2\sinh s\).

For the cell pin, use the Hilbert–Schmidt bound per cell.
The squared absolute norm of its Hermitian change is at most
\[
 \tfrac12 b(2s)^8-2b(s)^8+\tfrac32,\qquad
 b(s)=\frac{1+2\cosh(s)}3 .
\]
Indeed the pin entries are \(1/81\); the squared Hilbert–Schmidt
bound is the cell average over \(x,y\) of
\((\cosh(s(f(x)-f(y)))-1)^2\).
For each coordinate of a cell, its three distance values are
monotone \(0,1,2\) up to a shift, or a cusp \(1,0,1\).
The even difference moments in the first pattern dominate those
in the second, as follows by counting the differences of magnitude
one and two. Independent coordinate differences are symmetric.
Their summed even moments, and then the entire nonnegative
Taylor series of the square, obey the same domination.
The monotone pattern gives the displayed expression by its
exponential moment \(b(s)^8\).
At \(e^s=10/9\) this squared cost is less than \((51/1000)^2\),
by rational evaluation. The conjugated accretivity is therefore
at least \(647/3000\), for either conjugation direction, and also
for the adjoint.

For each of the four unit spin vectors at \(x_0\), invert the
conjugated adjoint on that vector. Multiplication by \(e^{-sf}\)
is bounded on \(\ell^2\) and takes the result to the ordinary
inverse adjoint vector, by its finite-range equation and
uniqueness. Thus the weighted row has total Hilbert–Schmidt
\(\ell^2\) norm at most \(2/(647/3000)\).
Use Cauchy–Schwarz with
\(\sum_x e^{-2sf(x)}=(\coth s)^4\).
The spin operator row is bounded by
\(2(\coth s)^2/(647/3000)<850\).
Adding the exactly checked residual to the trial mean now gives
\[
 \big\|\sqrt3 M_0^{-1}Q^\dagger\big\|_{\rm row}
 \le \sqrt3\big(\|J\|_{\rm row}
             +850\|M_0J-Q^\dagger\|_{\rm row}\big)<3/4 .
\]
The infinite result is stronger than a fixed-torus check.
The certificate is reproducible with Python and NumPy using
`python3 -B certify_unit_pin_mean.py`.

## Curved real bases and a common radius

The covariant transfer argument in the
[small-pin analysis](wilson_weak_pin_mean_radius.md#uniform-covariant-transfer-of-the-margin)
uses only a strict free row margin and a fixed positive pin.
It applies at \(a=1\) with complete spin-color site blocks.
At all real gauge links the literal one-cell tree Poincaré inequality
and coisometry give a uniform small-mass accretivity gap for the
pinned reference. Covariantize the flat mean entries on connecting
paths on the cover. Their real block norms are unchanged by the
orthogonal color transports. The residual is bounded by the
intrinsic plaquette filling cost and the complex path coefficient
increments, both summable against the fixed exponential row.
The original gapped inverse corrects it in the supported analytic
row algebra. Consequently some \(\kappa<1\) holds uniformly on
a common fixed positive curvature, analytic mark, support weight
and signed mass neighborhood, with arbitrary holonomy and the
original thermal seam. This claims no contraction in arbitrary
canonical root coordinates.

For each site use the projective exterior norm on
\(\Lambda^r\mathbb C^{12}\), namely the infimum of sums of products
of vector norms over decompositions into simple wedges.
Take the projective tensor product between sites, sum occupations
with their radius powers, and retain the support and source weights.
Submultiplicativity follows by taking wedge products of the
decompositions. Local gauge transformations are isometries.
Within a simple wedge at each site use an orthonormal list,
absorbing the determinant into its coefficient.
Every covariance row in the absolute matching sum then meets
at most twelve vectors per distinct site. The hafnian-permanent
comparison in the [small-pin analysis](wilson_weak_pin_mean_radius.md#a-gauge-invariant-grassmann-norm-and-its-all-degree-bound)
gives the all-degree supported covariance cost \((12\Lambda)^{k/2}\)
for \(k\) integrated factors, where \(\Lambda\) bounds the complete
marked skew block row. This is a statement for the original
unreplicated polynomial in the retained and integrated variables.

If the full original linear source shift has chosen radius
row cost \(H_\eta\), the complete Gaussian transform costs
\((\sqrt{12\Lambda}+\kappa h+H_\eta)^n\) on an input degree \(n\).
The original coordinate-linear shift has a finite \(H_\eta\)
at any fixed finite source radius by the same inverse row bound.
Hence a fixed \(h\ge(\sqrt{12\Lambda}+H_\eta)/(1-\kappa)\)
gives the common input and output Gaussian Grassmann radius in
this invariant algebra. The exact canonical coefficients remain
present. The full nonlinear generated output, replicated interaction
norms and physical signed source scaling still require proof.
