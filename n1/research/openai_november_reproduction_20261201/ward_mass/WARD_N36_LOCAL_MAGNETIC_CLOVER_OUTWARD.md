# N36 fixed-field gauge-invariant magnetic clover with outward intervals

On the original \(N=36\) lattice at \(m=-1/2\), take temporal AP and periodic spatial boundaries. The only nonidentity forward links are direction one based at \((t,x_1,x_2,x_3)=(0,0,0,0)\) and \((12,0,0,0)\). Both have fundamental unit quaternion \((399,0,0,40)/401\). The local read sites \(y=(0,0,1,0)\), \(x=(12,0,1,0)\) have \(F_{12}\) defined by the average of the imaginary quaternion part of the four oriented leaves. Exactly one oriented leaf is active at each site, in the same orientation, so \(F_{12}=(10/401)e_2\) in zero-based color axes.

The local source \(O=\gamma_1\gamma_2 F_{12}^a\psi^a\) is gauge invariant. Use the explicit divided projection
\[
 \operatorname{tr}_{\rm spin}\!\left[P_\sigma\Gamma(F_x^\top D^{-1}(x,y)F_y)\Gamma^\dagger\right],
 \quad P_\sigma=(1+\sigma\gamma_0)/2,\quad\Gamma=\gamma_1\gamma_2.
\]
The third color is exactly neutral on this field, and \(\Gamma\) commutes with \(\gamma_0\). Thus the divided read is exactly \(2(10/401)^2(A_{12}+\sigma B_{12})\) with the full AP Fourier kernels defined in the [earlier pin fixture](WARD_N36_AP_SELECTED_PIN_MEASUREMENT.md). The complete oriented Pfaffian is positive: the link geodesic back to flat has directional adjoint perturbation at most \(80/401<1/2\), which is below the heavy free singular-value floor throughout. The divided read is therefore the actual gauge-invariant fixed-field cofactor divided by its original Pfaffian.

The full AP mesh was evaluated with directed integers at scale \(10^{40}\). These endpoints are to be divided by that scale:
\[
\begin{array}{c|rr}
 & \text{lower}&\text{upper}\\\hline
 +&7810843383820368841340874772526&7810843383820368841340874772527\\
 -&-20785975044714298608698270394172&-20785975044714298608698270394171\\
 \partial_m+&27843342626768403503634718502062&27843342626768403503634718502064\\
 \partial_m-&-196054971631590136859934247000617&-196054971631590136859934247000616
\end{array}
\]
This establishes nonzero opposed spin projections and their signed mass slopes in this local clover convention. It adds neither a full spatial sum nor a centered Ward clock derivative or two independently integrated histories. No conversion to the repository Ward sign or full Haar expectation is assumed.
