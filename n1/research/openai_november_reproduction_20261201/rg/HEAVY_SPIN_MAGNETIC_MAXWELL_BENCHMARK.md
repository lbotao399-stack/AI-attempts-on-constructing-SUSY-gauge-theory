# An integrated magnetic Maxwell benchmark for the heavy-spin mark

The [near-flat fixed-field obstruction](HEAVY_SPIN_NEAR_FLAT_ACTUAL_CURRENT_OBSTRUCTION.md) uses curvature that selects a high gluino momentum. In a solvable independent **linearized magnetic Maxwell times free Wilson–Majorana** comparator, spatially summed same-current propagation instead suppresses the jointly selected high momenta. This is a benchmark for a native estimate, not a replacement of the signed Wilson gauge measure.

Use the four-dimensional noncompact Gaussian Maxwell covariance in Coulomb gauge, with periodic time, and the centered spatial four-leaf linear magnetic clover in midpoint Fourier coordinates. The \(ij\) symbol on the spatial mode \(k\) is
\[
 \cos(k_i/2)\cos(k_j/2)i(\widehat k_i A_j-\widehat k_j A_i),
 \qquad \widehat k_i=2\sin(k_i/2).
\]
Its transverse polarization covariance is real symmetric after contracting the spatial Gaussian covariance. Its trace \(q(k)\), after omitting common coupling conventions, obeys \(0\le q(k)\le C|k|^2\) for shortest momentum representatives, with \(q(2\pi e_1/N)\ge c/N^2\). The mode \(k=0\) is absent from the centered clover. For \(k\ne0\) the positive temporal magnetic trace factor is
\[
 W_g(k,t)=q(k)\frac{e^{-\omega t}+e^{-\omega(N-t)}}{2\sinh\omega(1-e^{-N\omega})},
 \qquad \omega=2\operatorname{arsinh}(|\widehat k|/2).
\]
In the original magnetic spin contraction the three spatial bivectors anticommute in pairs and commute with \(\gamma_0\). The symmetric covariance then reduces the even spatial-fermion spin tensor to this trace weight times its scalar and \(\gamma_0\) parts; odd spatial gamma terms cancel between \(k\) and \(-k\). Spatial summation pairs the actual magnetic factor and the gluino at opposite momenta, not an independently chosen test spinor.

At \(m=-1/2\), write \(w_i=1-\cos k_i,\ W=\sum_i w_i,\ A=1/2+W\). For the AP free fermion let
\[
 \cosh E=\frac{A^2+1+\sum_i\sin^2 k_i}{2A},
 \quad a=A-\cosh E,\quad s=\sinh E .
\]
The even-in-\(k\) separated spinor is
\[
 C_f(k,t)=\frac{e^{-Et}(a+s\gamma_0)-e^{-E(N-t)}(a-s\gamma_0)}
                   {2As(1+e^{-NE})}.
\]
The heavy-spin mark here differentiates the fermion factor, \((\nabla^c_t-3\gamma_0/4)C_f\), with the same magnetic covariance. The identity
\[
 \cosh E-\tfrac54= [W/2+2\sum_{i<j} w_iw_j]/(2A)
\]
gives \(E\ge E_0=\log2\), with \(E-E_0=O(|k|^2)\). At \(k=0\) the mark cancels in both images separately. Smoothness of the coefficients in \(W,\sin^2 k_i\) then bounds it in each image by \(C|k|^2[e^{-Et}+e^{-E(N-t)}]\) in Hilbert–Schmidt norm.

Use \(t=N/3\). The denominator has a lower bound from the \(P_-=(1-\gamma_0)/2\) projection: \(a-s=A-e^E\le0\), whereas \(a+s=A-e^{-E}\ge0\), since \(e^E\) and \(e^{-E}\) bracket \(A\) from the defining dispersion. Both projected AP images therefore have the same nonpositive sign under the magnetic factor. The first nonzero mode gives \(\gtrsim e^{-E_0t}/N\), up to the identical spatial Fourier and coupling normalization of the numerator. Since \(\omega\gtrsim |k|\) and \(N\omega\gtrsim1\) on all nonzero modes, the numerator is bounded by \(Ce^{-E_0t}\sum_{k\ne0}|k|^3e^{-c|k|t}\le Ce^{-E_0t}N^{-3}\) by comparison to the infinite shortest-index shell sum. Thus the full same-current relative heavy-spin contribution is \(O(N^{-2})\). If one differentiates the entire current instead, the additional shifted Maxwell images have differences \(O(|k|)\) relative to their own image kernels, giving \(O(N^{-1})\) with the same lower bound. Both periodic magnetic and AP fermion images are retained.

The native supplier would have to insert covariant spatial momentum bands in the **changed curvature–gluino source before propagation**, then estimate marked thermal norms relative to the original propagated current. A near-flat pointwise gauge bound or kinetic mean on the unchanged source does not imply the shared momentum suppression shown here. The Gaussian benchmark supplies no credit for the original endpoint sign.
