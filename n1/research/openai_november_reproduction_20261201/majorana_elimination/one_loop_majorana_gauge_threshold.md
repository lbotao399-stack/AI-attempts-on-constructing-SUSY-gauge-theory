# Majorana transverse threshold as momentum crosses the bare mass

Continue the [same normalized Majorana vacuum Hessian](one_loop_majorana_transverse_gauge_log.md), external temporal momentum \(p=(p_0,0,0,0)\) and polarization in direction one. Let \(p_0=2\pi j/N\to0^+\), \(j\to\infty\), so the AP internal grid becomes fine on the momentum scale under comparison. Let \(m/p_0\to z\in\mathbb R\) with the two coefficients compared on the same finite lattice before taking the limit. Then the mass-dependent part of the subtracted stiffness has the universal threshold
\[
 \lim \frac{\Pi^F_{11,N}(p;m)-\Pi^F_{11,N}(0;m)
               -\Pi^F_{11,N}(p;0)+\Pi^F_{11,N}(0;0)}{p_0^2}
 =-\frac{T_{\rm adj}}{4\pi^2}\int_0^1
     u \log\!\left(1+\frac{z^2}{u}\right)dx,\qquad u=x(1-x).
\]
It is strictly negative for \(z\ne0\). This is a relative matter threshold, not the pure-gauge running or an equality of compact ensembles. It is not the fixed-first-momentum regime \(j=1\).

Here the zero-momentum subtraction cancels the original momentum-independent quadratic link vertex at each mass. In the remaining exchange, average over \(p\) and \(-p\) (the exact finite probe Hessian is even). On \(r=|k|\ge Mp_0\) for large \(M\), the mixed derivative \(\partial_m\partial_{p_0}^2\) of the Wilson exchange integrand is bounded by \(C r^{-5}\): each derivative raises the degree of the resolvent at most by one, and the vertices are smooth. Thus the normalized mass difference of that tail is \(O(|m|/(M p_0))=O_z(M^{-1})\), uniformly in the sufficiently fine AP grid. Away from zero the same estimate has no singularity. On the inner region \(k=p_0\ell\), both exact Wilson vertices and propagators converge to the continuum exchange at the rescaled momentum and mass. The only local singularities of the massless comparison are resolved by the integrable \(1/|\ell|^2\) or \(1/(|\ell|\,|\ell+e_0|)\) bounds. The AP grid has minimum time distance \(\pi/(Np_0)\) to each such center. Shell counting gives a uniform \(O(\epsilon^2)\) contribution of balls of radius \(\epsilon\) for the stronger singularity. This justifies taking the continuum limit at fixed \(M\), then \(M\to\infty\).

In the continuum combine denominators with \(x\in[0,1]\) and shift \(q=k+xp\). One may shift after taking the mass difference at fixed \(p\), whose \(O(|k|^{-4})\) tail makes the displacement of a large radial cutoff negligible. Set \(\Delta=m^2+u p_0^2\). After angular integration and omitting an odd trace term, the spin trace is
\[
 4\left[\frac{q^2/2+\Delta}{(q^2+\Delta)^2}
          -\frac{2u p_0^2}{(q^2+\Delta)^2}\right].
\]
The first term is a radial divergence (its expression inside brackets is \(\frac14\nabla\cdot(q/(q^2+\Delta))\)). Its boundary value cancels in the double mass and momentum subtraction: the leading constant is common and the finite cutoff term is linear in \(\Delta\). In the second term multiply the spin coefficient by the original charge–Majorana factor \(-T_{\rm adj}/2\). The convergent radial squared-denominator difference integrates to \(-\log(\Delta_m/\Delta_0)/(16\pi^2)\). This yields the displayed threshold without a choice of additive gauge counterterm.

Two checks on the function: as \(z\to0\) the integral is \(z^2+o(z^2)\) by \(\log(1+y)\le y\) and dominated convergence; as \(|z|\to\infty\) it is \(\frac13\log|z|+5/18+O(z^{-2})\), since \(\int u\,dx=1/6\) and \(\int u\log u\,dx=-5/18\). The large-ratio coefficient agrees with the \(\log(1/|m|)\) matter stiffness of the same bare normalization. This controlled perturbative matched difference does not identify a dynamical massless trajectory.
