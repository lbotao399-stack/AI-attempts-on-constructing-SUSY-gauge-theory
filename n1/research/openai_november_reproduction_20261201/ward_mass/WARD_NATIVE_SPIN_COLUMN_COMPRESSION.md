# Exact spin compression of the native four-link Ward fixture

The 48-dimensional interaction matrix in the coupled pair reconstruction has two spin columns per color and endpoint. At fixed endpoint \(j\), the two `tv` columns differ by the exact sign \(\eta_j=(-1)^j\). This is visible directly in the oriented Wilson projector: the first depends on the sum of the two row entries on an even endpoint, and the second on the same sum; on an odd endpoint the first uses their difference and the second its negative. This relation holds also with the magnetic reader in `tv`, since only its external row changes.

Write the native correction \(UV\) by keeping the first column of each spin pair in \(U\), and put
\[
 (Vx)_{jc}=x_{j,0,c}+\eta_j x_{j,1,c}.
\]
Then
\[
 \det(I_{48}+UV)=\det(I_{24}+VU),\qquad
 V(I_{48}+UV)^{-1}b=(I_{24}+VU)^{-1}Vb.
\]
The first equality is valid at singular matrices too. Every scattered term in the original marked readout closes on \(Vx\), since its `tv` column has the same orientation sign. The unscattered AP term, source clovers, and both thermal arcs stay unchanged. In particular the positive-inverse proof or the native cofactor itself must not be replaced by an unrelated \(24\)-component observable. A bordered determinant gives the polynomial continuation of \(\det(I+UV)\,R\,V(I+UV)^{-1}b\) through singularities; equality on the regular domain therefore gives equality as polynomials.

For a four-link fixture the compressed rank is at most 24, independent of the massive ambient AP Fourier mesh. This reduces the cubic elimination dimension by a factor of two and likewise halves the number of spin components in each right-hand side. It makes no assertion that computational time, conditioning, the physical Markov chain, or the accepted score improves by the corresponding factor. The companion verifier tests determinant and multi-RHS/actual projected-reader algebra over a prime, including deliberately singular full and reduced matrices. It passed 360 exact checks, with 12 singular tests. Native directed integrations are a separate check.
