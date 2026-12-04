# Selected native Wick entries without a global vacuum projector approximation

Keep the static native Wilson–Majorana transfer and Nambu convention of AP_NATIVE_SPARSE_PENCIL_WICK_LOCALITY. Write \(B=S-I\) and let \(\Pi=(I+\operatorname{sgn}B)/2\), with midpoint at an exact zero mode; choosing any zero-mode projection changes the estimate by at most the local spectral mass of the kernel. For \(0<\epsilon\le1/3\), let
\[
 D_\epsilon(B)=\frac12 I+\frac1{2\pi}\int_\epsilon^\infty
 [ (B-it)^{-1}+(B+it)^{-1}]\,dt .
\]
Define the three-cutoff operator
\[
 \widetilde D_\epsilon=\tfrac52D_\epsilon-2D_{2\epsilon}+\tfrac12D_{3\epsilon}.
\]
It is used only to subtract selected Wick contractions, never as an exact quasifree vacuum. The coefficients sum to one and annihilate both the first and third powers of cutoff scale. In scalar spectral variable \(\lambda\ne0\), the single-cutoff error \(\Pi(\lambda)-D_{j\epsilon}(\lambda)\) is \(\pi^{-1}\arctan(j\epsilon/\lambda)\). The elementary identity
\[
 \arctan z-z+z^3/3=\int_0^z\frac{t^4}{1+t^2}\,dt
\]
gives
\[
 |\Pi(\lambda)-\widetilde D_\epsilon(\lambda)|
 \le C\min\{1,(\epsilon/|\lambda|)^5\}.
\]
This bound also holds at zero in the midpoint convention or with a specified zero occupation, assigning the right hand side its saturated value. The fifth power matters: direct imaginary-gap truncation yields only first-power error and does not isolate the dimension-three local low-energy mass.

## Sparse approximant and local error

For \(t\ge\epsilon\) the exact local pencil \(K_{1+it}=(S-1-it)Q\) from the pinned calculation has range two. Its scaled singular value satisfies \(\sigma_{\min}(K_{1+it}/(130+t))\ge \epsilon/1048\) for \(\epsilon\le1\), independently of the spectrum of \(B\). Apply the same Chebyshev inverse to \(K^\dagger K\), now using \(\epsilon\) instead of a real gap, and integrate only its scalar coefficients from each lower cutoff to \(T\). The omitted integral is bounded uniformly by \(C/T\) in norm because the exact paired resolvent is \(2B(B^2+t^2)^{-1}\). For truncation \(T\asymp N^M\) and degree \(O_M(\epsilon^{-1}[\log N+\log(1/\epsilon)])\), this gives a Hermitian gauge-covariant operator of that range, \(\widetilde D_{\epsilon,\mathrm{loc}}\), approximating the filtered operator to norm \(O(N^{-M})\). No real gap is used.

Suppose the original field's per-site low-energy density obeys, for every unit vector \(u\) supported in a selected site block (or only for the selected finite list of local test vectors),
\[
 \langle u,\mathbf1_{[-r,r]}(B)u\rangle\le C_0(r+N^{-1})^\nu\quad (0<r\le1),\qquad 0<\nu<5.
\]
For two such vectors \(u,v\), decompose \(|\lambda|\le\epsilon\) and dyadic annuli \((2^j\epsilon,2^{j+1}\epsilon]\). On each annulus, the absolute matrix element of the error operator is bounded by its supreme spectral multiplier times the square root of the two local spectral masses. Summing \(2^{-5j}\cdot 2^{\nu j}\) and using the uniform high-energy error \(O(\epsilon^5)\) gives
\[
 |\langle u,(\Pi-\widetilde D_{\epsilon,\mathrm{loc}})v\rangle|
 \le C_\nu(C_0+1)(\epsilon+N^{-1})^\nu+O(N^{-M}).
\]
The site blocks can be equal or distinct; this proof cannot be upgraded to full operator norm. In particular it controls the actual onsite covariance entries used by single cubic Wick linear counterterms. For \(\epsilon=N^{-1+\alpha}\), \(0<\alpha<1\), range divided by \(N\) tends to zero and the selected errors are \(O(N^{-\nu(1-\alpha)})\).

## Actual flat commuting spatial torons, physical mass window

For the free Wilson transfer with flat commuting spatial torons, the original adjoint shifts diagonalize in color and Fourier momentum, with each color giving a shifted momentum grid. A diagonalizing gauge can make the links constant: commuting \(SU(2)\) torus holonomies have commuting roots, and conjugation preserves the local bounds. At \(m=\mu/N,|\mu|\le1\) the exact one-body energies satisfy
\[
 \cosh E(p)-1
 =\frac{(m+w(p))^2+\sum_i\sin^2p_i}{2(1+m+w(p))},
 \qquad w(p)=\sum_i(1-\cos p_i).
\]
When \(|e^{\pm E}-1|\le r\) and \(r\) is smaller than a fixed numerical constant, \(|E|\le 2r\), and the energy formula forces \(|m+w(p)|\le C r,\ |\sin p_i|\le Cr\). It eliminates all doubler corners: if some cosine is negative then \(w(p)\ge1\), and \(|m+w(p)|\ge1-1/N\), which is inconsistent for small enough numerical \(r\), uniformly for \(N\ge2\). Thus every such momentum lies within \(C'r\) from the origin modulo \(2\pi\), coordinatewise. The number of points on any shifted grid in that cube is at most \(C(1+Nr)^3\), uniformly in torons. A unit site vector's momentum weights in each color have sum at most \(N^{-3}\) per momentum across its internal spin components, after gauging into the flat constant frame; summing the finite color multiplicity gives the local density bound with \(\nu=3\). For larger \(r\) it follows by enlarging \(C_0\). This includes genuine mass \(m=1/N\), where global operator norm approximation to the full projector needs range \(\Omega(N)\); it does not contradict that result.

The theorem supplies a local *entrywise* static approximation (with a checked free/flat family and a precise sufficient hypothesis on more general fields). It does not prove that bound on interacting tuned histories, does not claim the error small enough after all physical source powers have been included, and does not control AP buffered pair products or prove any continuum or scoring gate. Flat-condition cancellation of particular spin/color contractions, if useful, should be checked separately rather than assumed.
