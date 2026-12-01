# A negative thermal Wilson Pfaffian on logarithmic mass sequences

For every fixed \(K,\alpha>0\) and all sufficiently large even \(N\), there exist four constant fundamental \(SU(2)\) links on the ordinary gauge torus with antiperiodic fermion time, and a negative Wilson bare mass \(-t_N\), such that the adjoint Majorana Pfaffian is negative and
\[
 t_N=\frac{\alpha K}{\log N}+O((\log N)^{-2}),\qquad
 \max_p\|I-U_p\|=O((\log N)^{-1}).
\]
In particular, one may take \(g_N^2=t_N/\alpha=K/\log N+O((\log N)^{-2})\). On the exact choice \(g_N^2=K/\log N\), the construction chooses a bare mass in an \(O(g_N^4)\) interval about \(-\alpha g_N^2\). The unweighted plaquette action is of order \(N^4/(\log N)^2\). This gives a deterministic small-curvature sign obstruction along sequences with any positive leading mass coefficient.

## The target mass crossing

Use the rational amplitudes, continuum kernel and analytic retuning from the [small-momentum construction](asymptotic_homogeneous_sign.md). Write \(p_0=(2,0,0,3/2)\) and absorb the small parameter \(s>0\) directly into the links \(U_\mu=\exp(is a_\mu(s)\cdot\sigma/2)\) and the physical target momentum \(p=s p_0\). The local calculation at this Fourier block makes sense for every sufficiently small real \(s\). At bare mass \(-t_*(s)\), \(t_*(s)=\tau_0s^2+O(s^4)\), the two-dimensional Schur complement for \(\Gamma D(p)\) is \((\tfrac12 d_3 s^4+O(s^6))I\) with \(d_3\ne0\).

Keep these links fixed and vary the mass as \(t=t_*(s)+s^4 z\). The high block of \(\Gamma D(p)\) has inverse of order \(s^{-1}\), and its coupling to the low block has norm of order \(s^2\). The derivative of \(\Gamma D(p)\) with respect to \(t\) is \(-\Gamma\), which commutes with the low and high projections. Consequently the derivative of the low Schur complement is \(-\operatorname{diag}(1,-1)+O(s^2)\). After dividing by \(s^4\), the low Schur matrix is
\[
 \frac{d_3}{2}I - z\operatorname{diag}(1,-1)+O(s^2)
\]
locally uniformly in bounded \(z\), with the same error for the first \(z\) derivative. The limiting determinant has two simple real roots \(z=\pm d_3/2\). Each persists as a simple real mass crossing for sufficiently small \(s>0\), by the implicit function theorem. Both stay simple and real under sufficiently small real variations of the four links because \(\det D(p,t)\) is a real polynomial in the real mass variable.

A target determinant alone gives no global sign when the momentum grid is dense on the \(s\) scale. A generic homogeneous perturbation separates its crossings from all other momentum pairs. The following argument proves this separation for each finite lattice without bounds on its other low gaps.

## Separation of Fourier-block spectra

Use physical momenta modulo \(2\pi\), centered in \([-\pi,\pi)^4\). Suppose \(p\ne0\), \(|p|<\pi/16\), and \(p_\nu=0\) in some direction \(\nu\). For every \(q\ne\pm p\), the mass characteristic polynomials of the two homogeneous Wilson blocks at \(p\) and \(q\) are disjoint on an open dense set of links.

Indeed, their resultant is a real analytic function of the four constant fundamental links. It suffices to exhibit one choice of links with disjoint spectra. Take adjoint rotations about color \(e_3\) with angles chosen so that the free Wilson spectra on the three color weights \(b=0,\pm1\) are the two eigenvalues
\[
 \lambda_\pm(k+b\theta)=w(k+b\theta)\pm i\sigma(k+b\theta),\qquad
 w(x)=\sum_\mu(1-\cos x_\mu),\quad
 \sigma(x)=\sqrt{\sum_\mu\sin^2x_\mu}.
\]
Each sign has spin multiplicity two when \(\sigma\ne0\). For generic \(\theta\), all cross-momentum comparisons involving a charged block have unequal real parts. A charged real part is nonconstant in \(\theta\). If two charged real parts agreed identically, matching the sine and cosine coefficients in each angular variable would force \(q=p\) for equal charges and \(q=-p\) for opposite charges. Thus commuting links suffice unless the two neutral blocks share the same free eigenvalues, \(w(q)=w(p)\) and \(\sigma(q)=\sigma(p)\).

In that case put \(\theta_0=-2p\). At \(p\) one charged block has momentum \(-p\), and its two spin eigenvalues coincide with the corresponding neutral ones at \(p\). The other charged block has momentum \(3p\), with \(w(3p)>w(p)\). At \(q\) neither charged block can share its neutral real part. To see this, \(w(q)=w(p)\) gives \(|q|\le(\pi/2)|p|\) by the centered sine lower bound. So \(q\), \(q+2p\), and \(q-2p\) lie in the cube where every component has absolute value below \(\pi/2\) and \(w\) is strictly convex. If \(w(q-2p)=w(p)\), then \(q\) and \(2p-q\) have the same real part \(w(p)\) and midpoint \(p\). Strict convexity forces \(q=p\). The other sign similarly forces \(q=-p\).

Perturb the link in direction \(\nu\) by multiplying its adjoint rotation by \(\exp(-\delta L_{e_1})\), where \(L_a v=a\times v\). At \(\theta=\theta_0\) that unperturbed rotation is the identity and \(p_\nu=0\). The derivative of the Wilson block at momentum \(p\) is \(i\gamma_\nu\otimes iL_{e_1}\), which is anti-Hermitian. On spin, \(\gamma_\nu\) anticommutes with \(\sum_\mu\gamma_\mu\sin p_\mu\) and maps each neutral spin eigenspace isometrically to the same complex eigenvalue spin eigenspace in the charged block at \(-p\). On color, \(iL_{e_1}\) maps the neutral unit vector \(e_3\) to each charged line with projected norm \(1/\sqrt2\). The product of the two resonant transition blocks of the derivative is therefore \(-I/2\) on each two-dimensional neutral spin eigenspace.

To separate the spectra, take generic \(\theta\) approaching \(\theta_0\), moving the charged eigenspace away from the neutral one. Also avoid equality of a neutral real part with a charged real part at its own momentum, since each charged real part varies with \(\theta\). For fixed such \(\theta\), let \(A(\delta)=A_0+\delta V+\delta^2 B+O(\delta^3)\) denote the massless Wilson block at \(p\) or \(q\). At \(\delta=0\) the block is normal. For either neutral eigenvalue \(\lambda\), let \(P\) be its neutral spectral projection and \(Q=1-P\). There is no first-order neutral term, \(PVP=0\), since the perturbed color generator sends the neutral line into charged lines. The two eigenvalues near \(\lambda\) have second-order coefficients given by the spectrum of
\[
 T=PBP+PVQ(\lambda-QA_0Q)^{-1}QVP.
\]
This follows by taking the Schur complement for \(A(\delta)-\zeta I\) and scaling \(\zeta-\lambda=\delta^2 u\). For fixed \(\theta\), the zeros in that cluster have bounded \(u\), and every limit of \(u\) is an eigenvalue of \(T\).

At \(p\), writing \(\lambda_c(\theta)\) for the approaching charged eigenvalue of the same sign, one has
\[
 T=\frac{-I/2+o(1)}{\lambda-\lambda_c(\theta)}+O(1)
 \qquad (\theta\longrightarrow\theta_0).
\]
The numerator is the resonant transition product just computed. The remainder is bounded because the other charged momentum and opposite spin sign stay separated from \(\lambda\). Hence both eigenvalues of \(T\) at \(p\) diverge in absolute value. At \(q\), all complement eigenvalues stay separated from \(\lambda\), so the two coefficients remain bounded. Choose such a generic \(\theta\) close enough that both second-order coefficient sets are disjoint, for each sign of \(\lambda\). For sufficiently small nonzero \(\delta\), the formerly equal neutral eigenvalues then separate. All the other cross-momentum comparisons remain disjoint by continuity. This exhibits the required links.

The resultant is thus not identically zero on connected \(SU(2)^4\), so its complement is dense by real analyticity. For finitely many lattice momenta one can impose all these open dense conditions at once, while perturbing the links by arbitrarily little.

## The logarithmic sequence

Let \(h=2\pi/N\) and take \(M_N\) to be a nearest positive odd integer to
\[
 h^{-1}\sqrt{\frac{\alpha K}{\tau_0\log N}}.
\]
Set \(s_N=hM_N\). Because \(M_N\) is odd, \(p=s_Np_0\) belongs to the ordinary antiperiodic thermal momentum grid for all sufficiently large even \(N\). Take the retuned constant links at \(s_N\). Next perturb them by at most order \(s_N^4\), choosing them close enough to keep the target simple mass crossings within the same \(O(s_N^4)\) interval, and use the open dense conditions to separate these crossings from the spectra at all other momentum pairs. The pair \(p,-p\) contributes one determinant and that determinant changes sign at each of its simple roots. At a separated crossing all other pair determinants stay nonzero, so one side has negative global Pfaffian. Choose the mass there, still within \(O(s_N^4)\) of \(t_*(s_N)\). Then
\[
 t_N=\tau_0 s_N^2+O(s_N^4)=\frac{\alpha K}{\log N}+O((\log N)^{-2}).
\]
The commutator expansion from the small-momentum construction shows the plaquette curvature is of order at most \(s_N^2\). The perturbation of link order at most \(s_N^4\) does not change its leading term. Since the base has noncollinear amplitudes, the action is asymptotic to a strictly positive constant times \(N^4 s_N^4\).
