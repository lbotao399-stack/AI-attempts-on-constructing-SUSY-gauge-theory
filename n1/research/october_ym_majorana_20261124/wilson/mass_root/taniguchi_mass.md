# The on-shell one-loop mass in the original Wilson normalization

OpenAI Codex. Take the repository's [fundamental trace, Wilson operator and hopping variable](../../../stage30_20261124/wilson/ward/current_and_ward.md), with $r=1$, $\beta=4/g^2$, and $m=(2\kappa)^{-1}-4$. In Taniguchi's action the sum over oriented planes gives $-2\operatorname{Re}\operatorname{tr} U_p/g^2$ per unoriented plaquette. The gluino's color trace supplies the Majorana factor $1/2$ for generators with fundamental trace normalization $1/2$ in the Hermitian convention. Consequently his dimensionless $M$ is the repository's $m$, and his bare $g$ is its $g$. The two-component spinor doubling of an ordinary Dirac determinant contributes no extra factor to an open adjoint-gluino line. [Taniguchi, (II.1)–(II.14), (IV.16)–(IV.18), (V.19), (V.31)–(V.35), Tables I–II](https://arxiv.org/pdf/hep-lat/9906026)

For the exact one-loop pole/axial scalar coefficient at zero external momentum use Feynman gauge and the fine physical Wilson plaquette gluon kernel, without a block constraint. Write $W(k)=\sum_{\mu\,{\rm axes}}(1-\cos k_\mu)$ and $D(k)=W(k)^2+\sum_{\mu\,{\rm axes}}\sin^2 k_\mu$. Each Cartesian color and link component has scalar propagator $1/(2W)$ in midpoint coordinates. The first hopping derivative of the Wilson matrix from the external zero mode to $k$ and back has vertex $s_\mu+i\gamma_\mu c_\mu$, with $s_\mu=\sin(k_\mu/2)$ and $c_\mu=\cos(k_\mu/2)$, after removing the common color generator. The quadratic link derivative contributes $1/2$ per direction. The scalar part of the ordered double linear derivative with the internal free propagator is
$$
 \frac{\operatorname{tr}_4[(s_\mu+i\gamma_\mu c_\mu)^2
          (W-i\sum_{\nu\,{\rm axes}}\gamma_\nu\sin k_\nu)]}{4D}
 =\frac{-W\cos k_\mu+\sin^2 k_\mu}{D}.
$$
The inverse-propagator correction is the quadratic link term **minus** that exchange. At zero mass its complete per-color integrand is
$$
 \frac1{2W}\left[2-\frac{-4W+D}{D}\right]
      =\frac1{2W}+\frac2D .
$$
Here the adjoint quadratic Casimir is two. Thus the order-$g^2$ mass term which cancels the open-line scalar, and the corresponding order-$g^2$ hopping shift, are exactly
$$
 m_{\rm pole}^{(1)}=-2g^2\int_{[-\pi,\pi]^4}
      \left[\frac1{2W(k)}+\frac2{D(k)}\right]\frac{d^4k}{(2\pi)^4},
 \qquad \kappa_{\rm pole}^{(1)}-\tfrac18=-\frac{m_{\rm pole}^{(1)}}{32}.
 \tag{1}
$$
The integral is infrared convergent because $W$ and $D$ vanish quadratically only at zero. Under normalized Brillouin integration $\int W=4$, $\int W^2=18$ and $\int\sum_\mu\sin^2k_\mu=2$. Convexity of $1/x$ gives $-m_{\rm pole}^{(1)}/g^2\ge 2(1/8+2/20)=9/20$. In particular this perturbative location is outside the proved [signed rare-mode wedge](../signed_window/sign.md) at weak coupling.

Taniguchi's axial critical mass is $M=\Sigma_0$, with negative $\Sigma_0$. The supersymmetry Ward amplitude has renormalized mass $Z_D(M+T_D^{\rm add.})$. In units $g^2N_c/(16\pi^2)$ its independent Table II integrations report magnitudes $51.4346(1)$ for the axial calculation and $51.4345(5)$ for the supersymmetry calculation at $r=1$. They agree within the paper's quoted numerical integration errors. Its on-shell transverse-current mixing has coefficient $3N_cg^2/(16\pi^2)$, hence $6g^2/(16\pi^2)$ for this regulator. The numerical comparison does not prove an exact identity between the four supersymmetry diagrams and the integral in (1). Taniguchi fixes gauge and takes the massless external gluino on shell; (V.33) also retains the displayed gauge-variant off-shell insertions before that projection. This gives no volume-uniform bound on higher orders of an actual signed thermal Ward estimator.

There is an independent perturbative Ward identification. In Suzuki's local lattice formulation $M$ is dimensionful and the two power-divergent subtraction conditions are $aM-Z_P(g,aM)/2=0$ in the axial identity and $aM-Z_\chi(g,aM)=0$ in the supersymmetry identity. The generalized BRS consistency condition proves $Z_\chi(g,0)=Z_P(g,0)/2$ as a formal series. Its coefficient of $g^2$ fixes the same critical shift in both identities, since the counterterms start at this order and the tree mass slope is one. The Wilson plaquette and adjoint nearest-neighbor Wilson operator here have the requisite gauge invariance, hypercubic and reflection symmetries and classical action. The consistency theorem is a perturbative bulk continuum-limit statement at vanishing dimensionless mass, with the local mixing and renormalizable insertion hypotheses of that work. It identifies the common leading mass counterterm, independently of Taniguchi's numerical diagram comparison, without bounding a thermal signed-measure remainder. In particular the [certified interval](ward_mass_quadrature.md) applies to the common one-loop critical-mass coefficient. [Suzuki, (3.10), (4.21)–(4.22), (6.17) and especially (7.1)–(7.4)](https://arxiv.org/pdf/1202.2598)

For any bare sequence *chosen* to equal (1), the [signed transfer](../../../stage35_followup_20261124/sources/wilson_source_compatibility.md) applies as soon as its magnitude falls below $1/2592$. The restricted [physical spacetime source bounds](../signed_window/full_time_restricted_sources.md) and [temporal Wilson insertions](../signed_window/temporal_plaquette_transfer.md) then apply in the same signed measure, including the coincident Majorana contacts. A mass selected by the first coarse scalar condition or by the finite-volume commutator probe is governed by its own defining observable. Equality to the universal interacting soft-mass trajectory remains open.

## What the October pure-gauge matching fixes for this coefficient

The transferred [October curvature-kernel theorem](../../october/wilson_majorana_three_moments.md) says that two local plaquette Hessian kernels with equal zero-frequency matrix give a difference of link Hessians annihilating every offset polynomial of total degree at most two. The additive fermion mass assigns a different linear test to the gauge covariance. Here is an exact quantitative distinction at one loop.

On the cover consider the auxiliary positive plaquette kernel $P_t=(I+t\Delta)I_6$, $t\ge0$, with scalar positive nearest-neighbor Laplacian $\widehat\Delta(k)=2W(k)$. It has finite support and the same zero-frequency plaquette coefficient $I_6$ as $P_0$. Its change in the link Hessian is $t d^T\Delta d$, which in fact annihilates all polynomials through degree three because its symbol vanishes through that order at zero. The unmodified transverse gauge propagator is multiplied by $(1+2tW)^{-1}$. This perturbation is realizable as the quadratic part of the sum of squares of differences between adjacent gauge-covariantly transported plaquette curvature matrices, with its prefactor chosen to give $t d^T\Delta d$. This comparison family is used to test the sufficiency of the October matching hypothesis.

The pole mass integrand is exactly transverse even before momentum integration. For $\widehat k_\mu=2\sin(k_\mu/2)$ the vertex contraction is $\sum_\mu\widehat k_\mu(s_\mu+i\gamma_\mu c_\mu)=W+i\sum_\mu\gamma_\mu\sin k_\mu$. Thus the spin-scalar exchange restricted to the longitudinal projector gives $W/(2W)=1/2$, cancelling its tadpole $1/2$. Multiplying only the transverse covariance consequently changes the integrand in (1) by the full factor $(1+2tW)^{-1}$. If $c(t)$ denotes the magnitude of the resulting order-$g^2$ coefficient divided by $g^2$, then
$$
 c(0)-c(t)=2t\int\frac{1+4W/D}{1+2tW}\frac{d^4k}{(2\pi)^4}
 \ge\frac{2t}{1+16t}>0\qquad(t>0).
$$
In particular $-c'(0)>2$. The exact October moment identities survive this finite deformation, whereas the one-loop Wilson mass counterterm changes. They can fix low-momentum gauge subtractions without identifying the unlifted physical Ward mass from those subtractions alone.
