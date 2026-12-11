# Even spatial slabs: a subvolume exponent for the exact native rejection oracle

Draft finite-cutoff sampler construction. No sampling run, native partition lower bound for a source, or score change is claimed. Use only the original overlap collar with proved central positive type, not a generic hard plaquette cut. The companion block-proposal note supplies the fermion interface envelope.

Take \(n\ge2\) equal spatial slabs of width \(L=N/n\), with \(n\) even. The three tangential directions include the AP fermion direction and retain that spin seam. Each independent slab contains its actual internal Wilson/collar factors and the positive modulus of its principal Wilson-block polynomial overlap determinant. Crossing links are independently Haar in the proposal. Rescale the plaquette weight by its fixed value convention \(W_\beta\mapsto e^{-\beta} W_\beta=e^{-\beta e}w\) on both sides; this field-independent factor cancels from the normalized target. Denote the rescaled weight by \(W\).

On the Hilbert space of tangential face links with normalized Haar, the between-face operator \(K\) obtained by integrating the actual crossing links is the tensor product of central convolution by \(W\), followed by the orthogonal projection onto invariant functions of the face gauge group. Indeed the crossing plaquette factor is \(W(h_xU'_eh_y^{-1}U_e^{-1})\), summed by Haar integration over each crossing link \(h\). The gauge projection commutes with the convolution, by centrality (and simultaneous face gauge transformations), so \(K\) is positive self-adjoint and trace class. Its eigenvalue on the normalized constant \(1\) is \(k_0=(\int W\,dH)^{3N^3}\).

Let \(A\) be the identical slab face kernel after integrating its interior links with all the internal factors. It is real and symmetric under switching faces. To check the fermionic part, a spatial coordinate reflection with spin unitary proportional to \(\gamma_5\gamma_{\perp}\) flips precisely the normal gamma matrix and flips \(\gamma_5\); pull back oriented links, inverting the reversed bonds. The Wilson Dirac operator is carried to its reflected principal block by conjugation. Accordingly the Hermitian Wilson kernel transforms with an extra minus sign, which the odd polynomial inherits and which cancels the sign from \(\gamma_5\) in \((I+\gamma_5p_k(H_b))/2\). The determinant modulus is unchanged; the tangential AP seam is unaffected. The face kernel is bounded at fixed cutoff. Here \(L\ge2\), so the two faces have separate link coordinates. Let \(Z_{\rm slab}=\langle 1,A1\rangle\).

The partition with block fermions and restored crossing gauge weights is the cyclic integral \(\operatorname{Tr}[(K^{1/2}AK^{1/2})^n]\). This follows by expanding the alternating face kernels; the smooth positive \(K\) is trace class and \(A\) bounded. For even \(n\), convexity of \(x^n\) and the spectral measure of the unit constant \(1\), as well as nonnegativity of every eigenvalue to the even power, yield
\[
 \operatorname{Tr}[(K^{1/2}AK^{1/2})^n]\ge
 \langle 1,K^{1/2}AK^{1/2}1\rangle^n
 =(k_0 Z_{\rm slab})^n .
\]
This does not assume \(A\) positive semidefinite and is not a reflection-positivity claim for the actual overlap theory.

Divide by \(Z_{\rm slab}^n\) and restore the true massive fermion factor. On the support of the stitched collar the companion two-sided boundary estimate, at polynomial positive mass and \(k\asymp\log N\), bounds this factor relative to the principal slab factors by \(\exp(\pm C(V/L)\log^2 N)\). A rejection envelope multiplies the positive correction bound by \(\|W\|_\infty^{3nN^3}\). The lower estimate just proved then gives outer acceptance at least
\[
 e^{-C(V/L)\log^2 N}\left(\frac{\int W}{\|W\|_\infty}\right)^{3nN^3}
 \ \ge\ e^{-C'(V/L)\log^2 N}
\]
for \(\beta\asymp\log N\); use the nondegenerate Wilson minimum and the strictly positive collar in a neighborhood of identity. This is relative to the actual productive cost of drawing slabs, not acceptance of Haar draws of complete fields. Every positive-measure original sector is included since the proposal support only imposed the internal restriction and its determinant is strictly positive at positive mass.

For existence of an elementary implementation, each slab can be independently sampled by finite-dimensional Haar rejection. All its links within a ball of radius \(c/\sqrt\beta\) of identity have probability at least \(e^{-C N^3L\log\beta}\); on that event the internal plaquette action/collar ratio costs at most \(e^{-C N^3L}\), and the massive determinant modulus floor costs at most \(e^{-C N^3L\log(1/m)}\). Thus the expected base-draw count for one exact native accepted sample is bounded, up to a slab-count prefactor, by
\[
  \exp\{ C[(V/L)\log^2N+N^3L\log N]\}.
\]
In the existing \(N=32\cdot3^j\) sequence one can take \(n=2\cdot3^{\lfloor j/2\rfloor}\), \(L=16\cdot3^{\lceil j/2\rceil}\), giving a subvolume exponent \(O(N^{7/2}\log^2 N)\). This does not assert the same construction on all cutoff sequences without the needed even equal factorization, or practical efficiency. Unlike fractional rejection from the temporal-tree model it changes the direct proposal and pays for most spatial and fermionic correlations up front. Exact arithmetic/enclosure implementation and an affordable native integration method remain separate.
