# Why the generated Pfaffian endpoint is not fresh Wilson

Use literal #157 at pin `dcca26f87e9dd50114da3be53f0aa06591ec14cc`, with \(L=3^d\), \(c=(1-1/L)/2\), AP time and P space.

## Temporal harmonic mode, nonzero bare mass

Keep the spatial-zero sector, invariant under a constant Cartan temporal connection with total adjoint eigenangles \(0,\pm\theta\). Choose fine/coarse temporal link angles \(\theta/(Ln),\theta/n\) for coarse period \(n\). Transformation to unit links on the cover puts the twist in the boundary condition; all block contact paths transform at both endpoints, including seam-crossing transports. Hence \(q=(2\pi(k+1/2)\pm\theta)/n\) in the charged sectors. A toron is not gauge-equivalent on the torus to a trivial holonomy.

Put \(a=1+m\), \(y=a^L\), \(C_0=cy+A\), \(C_1=B-c\), where
\[
 A=L^{-2}\sum_{j=0}^{L-1}(L-j)a^{L-1-j},
 \qquad B=L^{-2}\sum_{j=1}^{L-1}ja^{L-1-j}.
\]
The exact generated \(\gamma_0=\pm1\) branches are \((y-e^{\mp iq})/(C_0+C_1e^{\mp iq})\), with spin multiplicity two. Against fresh Wilson with the same pole \(m_W=y-1\) and arbitrary holonomy-independent wave rescaling, each quotient is a constant times \((C_0+C_1e^{\mp iq})^{-1}\). For \(r=(-C_1/C_0)^n\), the AP products are \(C_0^n(1+r e^{\pm i\theta})\). Taking the continuous log relative to \(\theta=0\), the spatial-zero logPf difference, up to a constant, is
\[
 -2\log(1+r e^{i\theta})-2\log(1+r e^{-i\theta}),
 \qquad
 \partial_\theta^2\Delta\log\operatorname{Pf}\big|_0
   ={4r\over(1+r)^2}.
\]
The two equal spin components cancel the factor \(1/2\) from passing from determinant to Pfaffian; neutral terms are angle-independent. This is differentiation by total **adjoint** angle, not a link-amplitude derivative; no square-root orientation is inferred from the determinant alone.

On the physical cap \(a>0\), \(B(0)=c\), \(B'(m)>0\) for \(L\ge3\), and hence the correction is nonzero for \(m\ne0\). The cap invoices \(|C_0-1|\le(7/3)|Lm|,\ |C_1|\le|Lm|,\ |Lm|\le1/432\) give \(|C_1/C_0|\le 3/1289<1/400\). The correction is therefore at most \(5\cdot400^{-n}\) in absolute value, uniformly in \(L\). A gauge-independent wave Jacobian cannot remove it. This is a direct finite gauge-quadratic response in one sector; it is not a noncancellation result for the full determinant.

## Mixed low momentum, massless flat symbol

For real \(0<|q|\le1/4\) with physical AP/P periods, exact unitary alias resolution gives
\[
 D'_L(q)^{-1}=c+L^{-1}\sum_{\alpha}w_\alpha(q)
       D_W((q+2\pi\alpha)/L)^{-1}.
\]
Here \(w_\alpha\) is the product of four normalized box sinc-squared weights (sums over aliases equal one). For nonprincipal aliases some fine component \(p_j\) is at least \(\pi/L\) from \(2\pi\mathbb Z\); using \(\sin^2p_j+(1-\cos p_j)^2\) in the Clifford norm gives \(\sigma_{\min}(D_W(p))\ge2|\sin(p_j/2)|\), so \(L^{-1}\|D_W(p)^{-1}\|\le1/2\). Their total contribution to the inverse is at most \((1-w_0)/2=O(|q|^2)\) uniformly in \(L\). The principal-only endpoint \(E=L D_W(q/L)(w_0+c L D_W(q/L))^{-1}\) has norm \(O(|q|)\) uniformly since the real part of its denominator is at least \(w_0\). The resolvent identity then gives \(D'_L(q)-E=O(|q|^4)\) uniformly near zero.

Set \(C=\sum_\mu\gamma_\mu q_\mu\), \(C^2=|q|^2\), and \(\alpha=(1-L^{-2})/12\); \(w_0=1-\alpha|q|^2+O(|q|^4)\) uniformly. Expanding the principal quotient gives
\[
 E=iC+\tfrac12|q|^2-\frac{i}{6L^2}\sum_\mu\gamma_\mu q_\mu^3
    +iC|q|^2(\alpha-c/L-c^2)+O(|q|^4),
\qquad \alpha-c/L-c^2=-(1-L^{-2})/6.
\]
Consequently
\[
 D'_L(q)-D_W(q)=-\frac{i(1-L^{-2})}{6}
        \sum_\mu\gamma_\mu q_\mu \sum_{\nu\ne\mu}q_\nu^2+O(|q|^4).
\]
Matching constant and linear terms fixes zero mass and unit wave factor. For \(q=t(1,2,0,0)\), compatible with equal coarse periods and \(t=\pi/n\), the remaining cubic coefficient is nonzero. This mixed-direction discrepancy vanishes on every axis, consistently with the exact massless axial symbol. Gauge covariance fixes the longitudinal linear gauge vertex by finite difference of the two symbols (with midpoint link conventions, contract with \(2\sin(k_\mu/2)\)). Neither this flat-symbol computation nor the preceding harmonic-mode Hessian gives the generated endpoint's transverse linear or quadratic source response; those are required for the full X2b estimate.

Replays: `python lattice-chiral-rg/replay_generated_toron.py`, `python lattice-chiral-rg/replay_generated_mixed_symbol.py`.
