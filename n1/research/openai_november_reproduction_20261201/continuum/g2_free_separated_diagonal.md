# Separated free transfer diagonal of the native G2 shear jet

The linear field coefficient of the isolated native \(G_2\) magnetic shear descendant has a nonzero **transverse on-shell** one-gluon/one-gluino matrix element. In the quadratic AP reference at \(m=\mu/N\), its separated positive diagonal is of order \(g^2/(\beta N^6)\). This is a free benchmark for this exact jet, not an estimate for the original interacting AP measure. In particular the nonzero microscopic contact of the full descendant occurs at a different scale.

## The exact axial multiplier of the original clover jet

Use the spatial torus of side \(N\), \(V=N^3\), and the normalized uniform shear \(\sum_x V^{-1/2}F_{ji}^a(x)F_{\ell i}^a(x)\) for each omitted shear index \(i\), as in the \(G_2\) note. Use unitary spatial Fourier transforms. Evaluate the first nonzero field jet of \(\sum_i d_{\sigma_i w}S_i\) at identity: this is quadratic in the fields, one linearized gauge coordinate and one native gluino. All four clover leaves and both gluino endpoint terms are included. Normalize the link variation by \(g\) times its fixed native constant. In the axial momentum \(p=(0,0,k)\), take only the transverse link polarization \(A_1(p)\). The forward \(13\)-plaquette contributes \((1-e^{ik})A_1\). Four-leaf averaging multiplies by \((1+e^{-ik})/2\) since \(p_1=0\); hence \(F^{\rm lin}_{13}(p)=-i\sin k\,A_1(p)\). The same formula holds for the \(23\) clover with \(A_2\). Along axis 2 both endpoints of the antisymmetry-preserving native odd link rule have **plus** sign and the same Fourier phase because \(p_2=0\). Thus \(\delta A_2(-p)\) is the original nonzero constant \(\kappa g\) times the spin row \(\gamma_2\sigma_3 w\) applied to the native gluino, where \(\kappa\ne0\) includes overall generator, spin pairing and endpoint normalization conventions. The other two shears have no contribution: any \(12\) clover and its first variation vanish on axial momentum, and \(F^{\rm lin}_{32}\) vanishes on this transverse polarization. Therefore the projected quadratic mark is exactly
\[
 \frac{\kappa g}{\sqrt V}\sin^2 k
 \sum_a A^a_1(p)\,\ell_{\gamma_2\sigma_3w}\bigl(\lambda^a(-p)\bigr).
\]
A fixed charge form in \(\ell\) only changes the constant spin basis. The cubic projection does not discard this transverse state, since the formula applied the sum defining \(G_2\) before selecting any final state. At general momentum every clover linear term and its derivative in the varied link carry one spatial difference; averaging and the endpoint sum are bounded. Thus every finite matrix coefficient of the complete jet is bounded by \(C g\,|\widehat p|^2/\sqrt V\) with \(\widehat p_i=2\sin(p_i/2)\). The \(p=0\) term is exactly zero.

## Reference, vacuum residue and lower bound

Take the quadratic transverse Maxwell Wilson transfer with nonzero spatial momenta (remove harmonic gauge coordinates), tensored with the flat free Wilson–Majorana transfer with Wilson parameter one. Use the ordinary AP trace of period \(N\). One may impose the residual **global** color singlet projection; this is not the full nonlinear local Gauss projection. Let \(u\) be the separated lag on the torus. Test the sum of positive reflected diagonals over orthonormal \(w\)'s in both two-spin copies; this is a finite sum of fixed original \(G_2\) components, not a new mark. Fermion vacuum factors cancel in normalized traces.

For a transverse Gaussian link oscillator, the quadratic Euclidean action at momentum \(p\) has temporal kernel \(\beta(2-2\cos p_0+|\widehat p|^2)\). Its particle energy and squared vacuum creation amplitude are
\[
 E_b(p)=2\operatorname{arsinh}(|\widehat p|/2),\qquad
 \big|\langle1|A(p)|0\rangle\big|^2=\frac{1}{2\beta\sinh E_b(p)} .
\]
The second formula is the infinite-time decay coefficient of the inverse temporal kernel (or the one-step oscillator transfer residue). For the fermion put
\[
 B=1+m+\sum_i(1-\cos p_i),\quad s_i=\sin p_i,\quad
 \cosh E_f-1=\frac{(B-1)^2+|s|^2}{2B}.
\]
For \(E_f>0\) the positive-time free propagator residue after its standard temporal reflection spin form is, up to a fixed unitary spin convention,
\[
 R_+(p)=\frac{\sinh E_f\,I+(B-\cosh E_f)\gamma_0-
                       i\sum_i s_i\gamma_i\gamma_0}
                    {2B\sinh E_f}.
\]
Indeed the denominator of the free inverse is \(2B(\cosh E_f-\cos p_0)\) and the pole numerator follows by substituting \(p_0=iE_f\). The three \(-i\gamma_i\gamma_0\) and \(\gamma_0\) are anticommuting Hermitian involutions, and the pole equation gives \((B-\cosh E_f)^2+|s|^2=\sinh^2 E_f\). The residue is precisely \(P_+(p)/B\) for a rank-two orthogonal projector. Reverse time has the same rank and norm bound. In particular \(\gamma_2\sigma_3\) is invertible and isometric up to a fixed spin-pairing convention, when both spin copies are included. The axial spin-summed vacuum creation weight is strictly positive and comparable to \(B^{-1}\), with no vanishing spin factor at \(k=2\pi/N\).

The color sum creates the invariant two-particle vector \(\sum_a b^\dagger_{p,1,a} f^\dagger_{-p,j,a}|0\rangle\), whose squared color norm is three. Its energy is \(E_b(p)+E_f(p)\), which is \(O_\mu(1/N)\) at \(m=\mu/N\), \(p=(0,0,2\pi/N)\). The incoming vacuum weight is uniformly bounded below even in the unrestricted AP trace: the product of oscillator excitation partitions is bounded by the discrete sum of \(e^{-cN|p|}\) over \(p\ne0\), since \(NE_b(p)\) is bounded below at nonzero momentum, and the flat fermion partition uses the analogous finite spin-color sum including the zero modes. Restricting to global singlets cannot remove either the gauge-invariant vacuum or this intermediate invariant vector. Thus this state alone gives a positive diagonal lower
\[
 c_\mu\,\frac{g^2}{\beta V}\frac{\sin^4(2\pi/N)}{\sinh E_b(0,0,2\pi/N)}
 \ \ge\ c'_\mu\,\frac{g^2}{\beta N^6}
\]
for large \(N\) at \(0<u<N\); fixed \(O(1)\) centered time shifts only alter a bounded factor, if needed for comparison to a guarded free cut. At \(m=0\) possible fermionic zero-mode degeneracy only multiplies the reference excitation partition by a constant; a color-invariant ground vector may be chosen.

## Matching upper, including both thermal arcs

Fix \(0<\delta<1/2\) and \(\delta N\le u\le(1-\delta)N\). In the unrestricted AP reference the trace of a bilinear mark of one boson and one fermion factors into their two-point traces; translation orthogonality lets us sum over a single momentum. In finite-volume oscillator normalization the boson factor is exactly
\[
 \frac{e^{-uE_b(p)}+e^{-(N-u)E_b(p)}}
      {2\beta \sinh E_b(p)(1-e^{-N E_b(p)})}.
\]
Each fermion positive or reflected negative exponential similarly has length \(u\) or \(N-u\). Its AP denominator \(1+e^{-NE_f}\) and the free bounded residues give a uniform upper \(Ce^{-\delta NE_f(p)}\) on the reflected matrix norm. Equivalently both estimates follow from occupation numbers; this is not a zero-temperature replacement. For \(p\ne0\), \(1-e^{-NE_b}\) is uniformly bounded below. At all sufficiently small real \(m\), \(E_b\gtrsim|\widehat p|\), \(E_f\gtrsim |m|\), and \(\sinh E_b\gtrsim|\widehat p|\). The Wilson lower in \(m\) follows from the sine terms when \(|p|\) is larger than a fixed multiple of \(|m|\) and from \(|B-1|\ge|m|/2\) in the remaining ball; near nonzero sine-zero corners the Wilson term stays order one. Consequently the full diagonal is bounded by
\[
 \frac{C_\delta g^2}{\beta V}e^{-c_\delta N|m|}
       \sum_{p\ne0} |\widehat p|^3 e^{-c_\delta N|\widehat p|}
 \ \le\ \frac{C'_\delta g^2}{\beta N^6}e^{-c_\delta N|m|}.
\]
The three-dimensional discrete sum is \(O(N^{-3})\), using centered momentum index \(n\in\mathbb Z^3\) and summing \(|n|^3e^{-c|n|}\). Because the mark is invariant under constant color transformations, insertion of the commuting global singlet projection only decreases the unnormalized positive numerator. The ratio of unrestricted to singlet AP partitions is bounded by the same excitation partition estimate. Therefore the upper remains valid in the reference singlet trace.

At the free tuned mass \(m=\mu/N\) the natural amplitude normalization is \(N^3\sqrt\beta/g\) for the specified spatially normalized mark. At the original negative logarithmic **bare** mass \(m=-b/\log N\), \(b>0\), the same free separated reference vanishes after any polynomial rescaling; an interacting tuning mechanism must provide different low spectral weight. The result only addresses the exact first nonzero G2 field jet in a quadratic reference. The controlled interacting replacement by the exact neighboring mark at contact scale, and the cubic-group orthogonality, do not bound errors on the much smaller \(g^2/(\beta N^6)\) diagonal scale. A positive original interacting diagonal, stress/supercurrent alignment, and X3 remain open.

### Fixed-order centered time differences do not remove the scale gap

For a fixed \(r\ge0\), give the quadratic mark its \(r\)-fold native centered time difference in fine lattice units (divide each \(\pm1\) shift difference by 2, with no \(a^{-1}\)). The spectral matrix entry acquires \((\sinh E)^r\) up to an irrelevant sign, with \(E\) the relative energy gap. Each bilinear transition has \(|E|\le E_b+E_f\), and both one-particle energies are uniformly bounded on the free spatial Brillouin zone for the small mass range. Hence the squared factor is bounded by \(C_r(E_b+E_f)^{2r}\). It is absorbed into the preceding interior decay at cost \(C_{r,\delta}N^{-2r}\), keeping a fixed fraction of the exponential and of the mass suppression. On the axial vacuum-to-singlet transition \(E=E_b+E_f\asymp_\mu N^{-1}\), so the lower acquires the same factor. Thus the \(r\)-fold differenced diagonal is \(\Theta(g^2/(\beta N^{6+2r}))\) at \(m=\mu/N\). The known interacting neighboring-mark error instead is \(N^{-2r}o(g^2/\beta)\); these differences alone do not bridge the six missing powers of \(N\).
