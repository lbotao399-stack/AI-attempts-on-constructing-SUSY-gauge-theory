# A forward Peter–Weyl trial with area-scale native inverse norm

The [forward-dressed inverse cost](WARD_PHYSICAL_TRANSFER_COLLAR_PW_INVERSE_COST.md) still needed a lower native \(A=vF\) metric for a concrete trial. On a spatial \(N^3\) slice at the heavy mass (and throughout a uniform positive spatial-metric mass range), choose \(n\asymp\sqrt\beta\) and
\[
 \phi(U)=\left(\prod_{\text{positive spatial plaquettes }p}
      [\chi_{n/2}(U_p)/(n+1)]^2\right)\zeta
\]
for any fixed unit gauge-singlet Fock section \(\zeta\), e.g. the vacuum. Use the spatial weight \(v=e^{-\beta E_{\rm sp}}\) and product kinetic convolution normalized to have constant eigenvalue one per link. State any further transfer rescaling separately. The balanced ratio and form estimates are
\[
 \frac{\|\phi\|^2}{\langle\phi,A\phi\rangle}\le e^{C V},
 \qquad
 \frac{\|T^{-1/2}A^{1/2}\phi\|^2}{\|A^{1/2}\phi\|^2}\le e^{CV},
 \qquad V=N^3 .
\]
The color section and the finite spin polynomial are gauge covariant in the actual physical slice.

For the numerator lower in the \(A\) metric, fix a spatial tree using all nonwrap \(x\)-links, then nonwrap \(y\)-links at \(x=0\), then nonwrap \(z\)-links at \(x=y=0\). The \(2V+1\) non-tree links have independent Haar. Put each in an identity cap of radius \(c/n\), with fixed small \(c\). Each plaquette then has angle \(O(c/n)\), giving a fixed positive normalized-character fourth-power lower bound and \(\beta E_{\rm sp}\le CV\). The spatial one-body Wilson metric is uniformly bounded and positive; the two spatial pairing exponentials cost at most \(e^{CV}\) in the inverse Fock norm (a sum of uniformly bounded local quadratic terms), so \(F\succeq e^{-CV}I\). The cap measure is at least \((c' n^{-3})^{2V+1}\). Therefore \(\langle\phi,A\phi\rangle\ge e^{-CV}n^{-3(2V+1)}\).

For the upper \(L^2\) bound discard all character factors except the \(xy,xz\) plaquettes at \(x=0,\ldots,N-2\) and all \(y,z\). In tree gauge those \(2V-2N^2\) plaquettes are consecutive relative \(y,z\)-links along the \(x\) direction. Integrate backwards in \(x\) from \(N-1\) through 1: each selected \(y,z\) link appears only in the last remaining factor on its line, and Haar invariance gives the common scalar integral \(\int|\chi_{n/2}/(n+1)|^4 \le Cn^{-3}\). For the latter use the \(\sin^2\theta\) Haar density and the bound \(\min(1,[(n+1)|\sin\theta|]^{-1})\), splitting caps at both ends. All unused links integrate freely. Comparing upper and lower costs \(n^{3(2N^2+1)}e^{CV}\le e^{C'V}\), using \(\beta=4\log N\). The argument uses the actual same \(vF\) product in the lower bound, not tail asymptotics for \(Z\) or a normalized proxy vacuum.

At most four retained factors in the original definition of \(\phi\) touch each link, with doubled spin at most \(2n\) per squared factor, hence cap \(8n\). The normalized kinetic inverse ratio is bounded by \(\exp[O(V n^2/\beta)]=e^{O(V)}\) by the exact Bessel eigenvalue estimate. Combine with the forward form identity. This supplies an area-scale inverse norm for a concrete native physical trial. It does not show any lower overlap with the complete current: a second odd section and quantitative \(\langle\phi_1,A K L_\chi K A\phi_2\rangle\) remain necessary.
