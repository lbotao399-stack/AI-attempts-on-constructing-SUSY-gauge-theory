# The exact linear Maxwell calendar does not run the leading stiffness

Consider the Gaussian Maxwell comparator with initial coupling parameter \(\beta\), the literal linearized scale-three connection transport modulo the frame gradient, and independent centered isotropic additive tangent link noises with variance at most \(C/\beta\) at each stage. This computes the Gaussian effective action on transverse coarse links; it is not the interacting signed Wilson–Majorana action.

Let \(B=3^r\), \(H_{B,i}(q_i)=\sin(Bq_i/2)/(B\sin(q_i/2))\), \(H_B=\prod_iH_{B,i}\), and let \(q=(p+2\pi\ell)/B\) denote principal fine aliases. Using bond origins and unitary four-dimensional Fourier transforms, the transport from each alias to the coarse link is
\[
 D_B(q)=B^{-1}H_B(q)^J\operatorname{diag}
 \bigl(e^{i(B-1)q_\mu/2}H_{B,\mu}(q_\mu)\bigr)
\]
modulo an output gradient. This follows from the \(B^{-2}\) restriction on unitary transforms, the \(B\) path length and the same window telescope as the [curvature filter](NATIVE_CURVATURE_FILTER_BENCHMARK.md). If \(d_f(q)_\mu=e^{iq_\mu}-1\) and \(d_c(p)_\mu=e^{ip_\mu}-1\), the identity
\[
 D_B(q)d_f(q)=B^{-2}H_B(q)^J d_c(p)
\]
is exact by summing each geometric sequence (including the alias phases through \(e^{iBq}=e^{ip}\)). Thus after transverse projection \(\Pi_c\), fine longitudinal projector terms and the output frame gradients both vanish.

In the normalized comparator the input covariance is \(\beta^{-1}\Pi_f(q)/|d_f(q)|^2\) for nonzero \(q\); the flat harmonic mode is set to zero. For the main alias \(q_0=p/B\), the centered window and path factors have squared moduli \(1+O_J(|p|^2)\) uniformly in \(B\). In this covariance the path phases disappear because \(\Pi_cD_B\Pi_fD_B^*\Pi_c=\Pi_cD_BD_B^*\Pi_c\). Also \(B^2|d_f(p/B)|^2=|p|^2+O(|p|^4)\). This alias therefore contributes \(\beta^{-1}|p|^{-2} I_{\operatorname{ran}\Pi_c}+O_J(\beta^{-1})\) on the transverse subspace. Other aliases give total \(O_J(\beta^{-1})\): \(|H_{B,i}(q_i)|\le C/(1+|\ell_i|)\) and \(B^{-2}|d_f(q)|^{-2}\le C/(1+|\ell|)^2\) when \(\ell\ne0\) and \(p\) is small. A fresh white link noise propagated \(r\) further stages has covariance \(O_J(3^{-2r}/\beta)\) by the transport factor and the uniform squared window sum. Its cross-stage contributions add by independence. Thus for every depth the transverse coarse covariance and its inverse are
\[
 C_{\rm eff}(p)=\frac{I}{\beta |p|^2}+O_J(\beta^{-1}),\qquad
 K_{\rm eff}(p)=\beta |p|^2I+O_J(\beta |p|^4)
\]
at sufficiently small nonzero retained \(p\). All operators in these displays act on \(\operatorname{ran}\Pi_c(p)\). Adding the noises increases covariance and lowers precision in Loewner order but leaves the coefficient of the leading quadratic inverse unchanged. The apparent scalar link noise therefore cannot supply gauge running in this linear approximation. The nonlinear action cumulants and fermion determinant on the real signed history remain necessary.
