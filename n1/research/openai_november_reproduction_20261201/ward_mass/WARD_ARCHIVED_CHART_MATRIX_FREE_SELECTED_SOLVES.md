# Certified matrix-free selected solves on native archived charts

On an AP \(N^4\) torus the free Wilson symbol has squared singular value
\[
 (m+s)^2+\sum_\mu\sin^2p_\mu
 =m^2+2(1+m)s+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu),
 \quad s=\sum_\mu(1-\cos p_\mu).
\]
For \(m>-1\) it is at least \(m^2+2(1+m)(1-\cos(\pi/N))\), since the AP coordinate has \(|p_0|\ge\pi/N\) modulo \(2\pi\). Equality is attained with minimum AP momentum and zero spatial momentum. If \(r_\mu=\sup_x\|\operatorname{Ad}U_\mu(x)-I\|\), the forward and backward shifts carry the same AP seam as the free shifts. In direction \(\mu\) their differences act on orthogonal constant Wilson spin projections; hence the direction operator discrepancy is at most \(r_\mu\). It follows that \(\sigma_{\min}(D)\ge s_*=\sigma_{\mathrm{free}}-\sum_\mu r_\mu\). For archived heavy near-flat charts with \(1/2-\sum r_\mu>0\) this improves the earlier sufficient bound. Near the pole, at \(m=-1/2592\), the AP free gap at \(N=36\) is approximately \(0.08722\); the archived radii must be checked separately.

Whenever \(s_*>0\), compute selected endpoint or pin solves using the original matrix-free stencil. A certified residual \(R\) for the 24 orthonormal endpoint right-hand sides gives \(\|\Delta(J^\top M_0^{-1}J)\|_2\le\|R\|_{\rm F}/s_*\) (with the unitary charge conjugation between skew and Dirac conventions included). For source augmentation eliminate the original base first and leave the pin coordinates in the bordered Pfaffian; avoid inverting the augmented matrix just to compute a coefficient that may vanish. For an even skew matrix of size \(2j\) and error at most \(\epsilon\) in spectral norm,
\[
 |\operatorname{Pf}(S+E)-\operatorname{Pf}(S)|
 \le j\epsilon(\|S\|_2+\epsilon)^{j-1}.
\]
At each point on the straight path apply unitary skew pair reduction: each nonzero derivative term is one variation entry times a product of the other \(j-1\) skew-block entries. Integrate the resulting uniform bound. It works even at a zero target Pfaffian.

At \(N=36\) one spin-color complex-double vector costs \(322,486,272\) bytes, so stream one RHS at a time, retaining endpoint and pin contractions. Fundamental four-real-coordinate links at eight bytes per coordinate cost \(214,990,848\) bytes. This is a memory bound for the data, not a demonstrated run time or solver convergence. Separately certify any vacuum sign and log magnitude used for actual ensemble reweighting. In particular normalized fixed-field rows alone do not supply a signed sample likelihood. No production integration or solver execution is claimed here.

The same restricted free chart admits a signed partition reference. With \(A=D_{\mathrm{free}}^{-1}(D-D_{\mathrm{free}})\), certify \(q=\sum r_\mu/\sigma_{\mathrm{free}}<1\). Then the Pfaffian sign is its flat sign by continuity along the invertible affine skew path, and a degree-\(L\) trace-log approximation to the log absolute Pfaffian ratio has tail at most
\[
 \frac{12N^4 q^{L+1}}{2(L+1)(1-q)}.
\]
Here the approximation is \(\frac12\operatorname{Re}\sum_{j=1}^L (-1)^{j+1}\operatorname{Tr}(A^j)/j\); free FFT solves can apply \(A\), but evaluating the trace with certified absolute error is a separate cost. This does not let the complementary configurations be omitted.
