# Actual N36 AP Fourier mesh: one seam link and a separated ordered pin pair

Use \(N=36,\ m=-1/2\), site order \((t,x_1,x_2,x_3)\). All links are identity except the forward temporal hop from \((35,0,0,0)\) to \((0,0,0,0)\). Its adjoint matrix on color columns is
\[
 \begin{pmatrix}3/5&-4/5&0\\4/5&3/5&0\\0&0&1\end{pmatrix},
\]
with transpose on reversal and the native minus sign on both AP seam hops. Take \(\gamma_0=\begin{pmatrix}0&I\\I&0\end{pmatrix}\), \(\gamma_j=\begin{pmatrix}0&i\sigma_j\\-i\sigma_j&0\end{pmatrix}\), \(C=\gamma_2\gamma_0\) and \(M=CD\). The original Wilson diagonal is \(4+m\), and directed Wilson hop blocks are \(-(I\mp\gamma_\mu)/2\) times that directed covariant shift. Append elementary pins in order \(b=e_{(12,0,0,0),\,{\rm spin}\,0,\,{\rm color}\,0}\) and \(c=e_{(0,0,0,0),\,{\rm spin}\,1,\,{\rm color}\,0}\), using zero-based indices and bordered array \(\begin{pmatrix}M&b&c\\-b^\top&0&0\\-c^\top&0&0\end{pmatrix}\).

Only selected free inverse blocks at common spatial position are needed. At directed time displacement \(d\) the direct AP Fourier sum for \(D_0^{-1}\) is \(A_d I+B_d\gamma_0\), with
\[
 A_d=N^{-4}\sum_k\frac{(m+\sum_\mu(1-\cos p_\mu))\cos(dp_0)}
 {(m+\sum_\mu(1-\cos p_\mu))^2+\sum_\mu\sin^2 p_\mu},
 \quad
 B_d=N^{-4}\sum_k\frac{\sin p_0\sin(dp_0)}
 {(m+\sum_\mu(1-\cos p_\mu))^2+\sum_\mu\sin^2 p_\mu}.
\]
Here \(p_0=(2k_0+1)\pi/N,\ p_j=2\pi k_j/N\), \(k_\mu=0,\ldots,N-1\). Then \(M_0^{-1}=-D_0^{-1}C\). Embed the 24 endpoint columns first at \(t=0\) then \(t=35\), spin before color; \(W\) is the corresponding skew difference \(M-M_0\). Use the [bordered reduction](WARD_ONE_LINK_RANK_REDUCED_PFAFFIAN.md) with \(Q=J^\top M_0^{-1}J,\ B=[b,c]\). The augmented small array has diagonal source block \(B^\top M_0^{-1}B\), cross block \(B^\top M_0^{-1}J\), and endpoint auxiliary blocks \(Q,I,-I,W\); the source-to-auxiliary block is zero. Evaluate value and mass derivative (of both free mode sums and small skew eliminations) in the same actual mesh.

The floating-point benchmark gave relative vacuum \(\operatorname{Pf}M/\operatorname{Pf}M_0=0.9515099667159\) and derivative \(0.0586464343817\); relative ordered cofactor \(4.5890108680\,10^{-7}\) with derivative \(6.0851570197\,10^{-6}\). Thus the divided pin read was \(4.8228720965\,10^{-7}\) with slope \(6.3655377309\,10^{-6}\). A centered mass displacement \(2^{-16}\) gave slope \(6.3655452619\,10^{-6}\). These are actual \(36^4\) mode sums with only 48/50-row reduced skew arrays, not an extrapolation from a small lattice. They are still floating point, not an outward enclosure. Rational trig enclosures on the \(\pi/36\) grid and verified small pivots would certify the values without increasing the physical matrix storage. A coordinate pin on one fixed field is not the complete gluino–glue row or the original signed Haar integral.
