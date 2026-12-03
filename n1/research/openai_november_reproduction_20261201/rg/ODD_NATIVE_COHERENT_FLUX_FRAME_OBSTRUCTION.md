# A coherent-flux obstruction to improving the native odd clock from face moments and frame choice alone

This is an exact configuration/ensemble control for the covariant derivative estimate in [the native quarter-power odd-clock proof](ODD_NATIVE_WEIGHTED_ANGULAR_QUARTER_CLOCK.md). It is not a claim for the physical Wilson–Majorana ensemble or an upper bound on its odd AP propagation. The control can have the same angular accretivity margin as the actual near-pole analysis.

## Quantized coherent spatial flux

On the periodic \(N^4\) lattice choose \(\beta=4\log N\), \(\theta_N=2\pi k_N/N^2\), where \(k_N\) is the nearest integer to \(N^2/(2\pi\sqrt\beta)\). Thus \(\theta_N\sqrt\beta\to1\). In directions 1 and 2 with coordinates \(x,y\in\{0,\ldots,N-1\}\), write \(g(a)=\mathrm{diag}(e^{ia},e^{-ia})\) and set
\[
 U_1(x,y)=g(-\theta_N y),\qquad
 U_2(x,y)=\begin{cases}g(N\theta_N x),&y=N-1,\\I,&y<N-1.\end{cases}
\]
These links are independent of directions 3 and 4. Every positively oriented \(12\)-plaquette is exactly \(g(\theta_N)\), also at both seams, because \(N^2\theta_N\in2\pi\mathbb Z\). A check can be made entirely in integer exponents mod \(N^2\). The adjoint Cartan axis is neutral, with complexified charges \(\pm\) carrying holonomy phases \(e^{\pm2i\theta_N}\).

Let \(T_\mu\) be the covariant unitary shift on adjoint site sections. In either charged space the plane relations are \(T_1T_2=e^{\pm i\varphi}T_2T_1\), \(\varphi=2\theta_N>0\), irrespectively of links in the other directions. For \(p=\lfloor\varphi^{-1/2}\rfloor\) and large \(N\), \(p^2\varphi\in[1/4,1]\). On a vector \(q\) in either charge sector, by telescoping each unitary power against \(q\),
\[
 |1-e^{\pm i p^2\varphi}|\|q\|
 =\|(T_1^pT_2^p-T_2^pT_1^p)q\|
 \le2p(\|(I-T_1)q\|+\|(I-T_2)q\|).
\]
Consequently \(W_{12}\succeq c\theta_N P_{\rm ch}\), where \(W_{12}=\tfrac12\sum_{\mu=1,2}(I-T_\mu)^*(I-T_\mu)\) and \(P_{\rm ch}\) is the rank-two sitewise charged color projection. This estimate holds for any section, however it was selected. For three covariant rows of the form \(q_j(z)=\chi_z e_j^{\mathsf T}R_z\) with arbitrary \(R_z\in SO(3)\) and \(\sum_z\chi_z^2=1\), Parseval gives \(\sum_j\|P_{\rm ch}q_j\|^2=2\). Therefore
\[
 \sum_{j=1}^3\sum_{\mu=1}^4\|(I-T_\mu)q_j\|^2\ge c'\theta_N.
\]
This lower bound is independent of wavepacket width or shape and of the gauge-adaptive frame algorithm. For the pure Abelian background (no extra links), it even holds for any globally orthonormal gauge-equivariant adjoint packet based at one root, without assuming pointwise frame structure: constant Cartan transformations fix the background, so gauge equivariance forces each map from root color to site color to intertwine the Cartan action. The two charged root directions have total charged site norm two by global orthonormality. Conversely, a smooth bump in a local trivialization of diameter \(L\asymp\theta_N^{-1/2}\) with the third and fourth links identity attains \(O(\theta_N)\): on a seam-free bump centered at bounded \(y/L\), the link angle is \(O(\theta_N L)\), the bump difference energy \(O(L^{-2})\). This shows the order is sharp in the pure-flux frame model. The zero-field transfer is not substituted anywhere.

## Adding the angular good margin

The pure Abelian example alone has a neutral soft mode. To enforce the same angular good margin as the native near-pole estimates, keep the preceding 1,2 links and put a constant fundamental link \(V=\exp(i\alpha\sigma_1)\) in direction 3, with \(\alpha=3/\sqrt\beta\), and identity in direction 4. In adjoint it is a rotation \(R\) by angle \(2\alpha\) about a perpendicular axis. The crossed fundamental plaquette commutators have chord \(\|U_i VU_i^{-1}V^{-1}-I\|\le2\|V-I\|\le2\alpha\). This is true even at the torus seams and requires no smallness of the original \(U_i\). Every elementary face then has squared chord \(O(\beta^{-1})\), hence its fundamental Wilson action-defect satisfies \(D_p^j=O_j(\beta^{-j})\) pointwise at every fixed moment order \(j\).

Fourier transform only along direction 3, allowed because the 1,2 links are independent of it. Write \(q=q_0+q_{\rm ch}\) for the neutral/charged decomposition in any real-momentum Fourier block. If \(|1-e^{ik}|\ge4\alpha\), then \(\|(I-e^{ik}R)q\|\ge2\alpha\|q\|\) by \(\|R-I\|\le2\alpha\). Otherwise \(\|P_{\rm ch}(I-e^{ik}R)P_{\rm ch}\|\le6\alpha\), whereas \(\|P_{\rm ch}(I-e^{ik}R)q_0\|=\sin(2\alpha)\|q_0\|\ge\alpha\|q_0\|\) for large \(\beta\). If \(\|q_{\rm ch}\|\le\|q_0\|/12\), the charged component alone is at least \(\alpha\|q_0\|/2\), so \(W_3\ge\alpha^2/9\) on that vector since \(\|q_0\|^2\ge(144/145)\|q\|^2\). If not, the exact \(12\)-plane inequality gives energy at least \(c\theta_N\|q\|^2/145\), exceeding \(\alpha^2\|q\|^2/9\) eventually. Thus \(W\succeq\alpha^2/9=1/\beta\) on the original finite lattice, with the AP fourth direction contributing a nonnegative form. In particular \(\operatorname{Re}D_m\succeq.52/\beta\) at \(m=-.48/\beta\). The pointwise frame obstruction survives unchanged because it used only directions 1 and 2; the stronger assertion for arbitrary root-equivariant packets used the Abelian stabilizer and is not asserted after adding direction 3.

Averaging this test field over lattice translations, independent site gauge transforms and spatial axis rotations/reflections preserves the bound and all moment/angle-margin data. The charged projection merely transforms with the field; at each site an orthogonal frame still has charged mass two. Thus homogeneous gauge-invariant face moment bounds, even upgraded to all orders and combined with an angular good margin, cannot suffice to derive an \(o(\beta^{-1/4})\) root-mean-square covariant difference for transport-frame blades. A better proof must use properties of the actual exterior weights that suppress coherent dressed flux, or change the physical trial class away from such frames. This does not show that the true AP norm falls at any specific clock: the previous half-density error estimate is an upper estimate in terms of the covariant difference, not a converse. No physical \(N/3\) claim and no score credit.


## Why color-adaptive rank one is a different question

On these test fields a gauge-covariant real line exists sitewise: take the oriented Cartan axis \(n(z)\) from the signed \(12\)-plaquette vector. On the displayed representative \(n\) is the constant neutral axis, fully preserved in directions \(1,2,4\); in direction 3 its change is \(O(\alpha)\). The one-row packet \(q(z)=\chi_z n(z)\) for a real normalized bump of radius \(L\) has covariant difference norm \(O(L^{-1}+\alpha)\). In the deformed example \(L\asymp\sqrt\beta\) thus gives \(O(\beta^{-1/2})\), beating the frame lower bound, and the corresponding real Clifford row is Hermitian, gauge invariant, odd, and squares to identity on the nondegenerate test configurations. This also shows why the frame obstruction cannot be stated as a universal obstruction to arbitrary odd trials. Using the local normalized plaquette axis on the actual ensemble would additionally require estimates near its zeros and angular derivative costs: differentiation of the unit-axis map can cost \(O(1/|\operatorname{Im}U_p|)=O(\sqrt\beta)\) already at the flux witness. Suppression of that kinetic cost, for example by a genuinely smooth native color-adaptive center, is a separate missing estimate.


[Exact replay](verify_odd_coherent_flux_torus.py): 112 seam plaquettes and 784 adjoint Weyl rectangles in integer exponents.
