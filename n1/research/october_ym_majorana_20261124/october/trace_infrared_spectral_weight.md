# An infrared constraint on the centered October stress trace

Use the selected pure $SU(2)$ phase. Let $\rho$ be the invariant-mass-squared measure of the centered trace $\Theta$ in the [original cone convention](trace_invariant_mass_and_subtractions.md), with shell measure $d^3\mathbf p/(2\sqrt{u+|\mathbf p|^2})$ at mass squared $u$. The actual symmetric conserved stress and Hilbert-space positivity imply
$$
 \rho(\{0\})=0,\qquad \int_{(0,1]}\frac{d\rho(u)}{u^2}<\infty,
 \qquad \lim_{s\downarrow0}s^{-2}\rho([0,s])=0.                     \tag{1}
$$
Consequently the selected Euclidean trace two-point function $K(r)$ at separation $r>0$ obeys
$$
 \lim_{r\to\infty}r^6 K(r)=0,\qquad
                  \int_1^\infty r^5 K(r)\,dr<\infty.                \tag{2}
$$
The bounds allow arbitrarily small positive invariant masses.

**Stress and trace on the same spectrum.** Denote by $M_{ab}$ the submitted Minkowski stress, using its metric $\eta_{ab}$ of signature $(+---)$ with the time axis last in the original coordinate order. Its components are the Euclidean components multiplied by $-\zeta_i\zeta_j$, where $\zeta_i=-\mathrm i$ on the time axis and $1$ on a spatial axis. Since $\zeta_i^2=-\eta^{ii}$, its Lorentz trace is exactly the Euclidean trace. Subtract the respective vacuum expectations from every stress component. The contraction $\eta^{ab}M_{ab}$ of this centered tensor is precisely $\Theta$. Vacuum subtraction preserves both the tensor transformation law and its distributional conservation. The submitted Wightman realization supplies Hermitian, Lorentz-covariant stress components and conservation tested on ordinary spacetime test functions. The selected theory has a unique translation-invariant vacuum, so its centered spectral measures have no atom at the origin of four-momentum. [Stress continuation and sign](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/EveryPhase/Tensor.lean) · [Operator conservation on each phase](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/EveryPhase/Implement.lean#L76-L116) · [Selected trace spectrum and its pairing](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/TraceExtension/WilsonTrace.lean#L83-L99)

Write $\mu$ for the positive four-momentum measure of $\Theta$. The joint two-point Fourier measure for the centered stress components and $\Theta$ is a positive semidefinite matrix of locally finite tempered measures. Indeed every constant linear combination has a positive-type tempered two-point distribution by the vacuum norm identity, so its Fourier transform is a positive measure; polarization supplies the cross measures. The scalar row agrees with $\mu$ by its test-pairing identity. Let $h_{ab}$ be the Radon–Nikodym derivative of the mixed $(M_{ab},\Theta)$ measure relative to $\mu$. To verify existence, dominate the matrix locally by its positive diagonal sum. Its density matrix with respect to that sum is positive semidefinite almost everywhere. The scalar Cauchy–Schwarz inequality in that matrix gives both absolute continuity and
$$
 |h_{tt}|^2\,d\mu\le d\mu_{tt,tt},
 \qquad p^a h_{ab}=0,\qquad \eta^{ab}h_{ab}=1
 \quad(\mu\text{-almost everywhere}).                               \tag{3}
$$
Here $t$ labels the temporal component and $\mu_{tt,tt}$ is its diagonal stress measure. Conservation supplies the second identity by Fourier transformation, and taking the trace of the mixed measure gives the third.

Lorentz covariance makes $h$ an equivariant tensor on almost every mass orbit with its invariant shell measure. More explicitly, disintegrate the invariant $\mu$ into its positive-energy orbits. For each Lorentz transformation the tensor transformation holds almost everywhere. Integrate the transformation also against Haar measure on the proper orthochronous Lorentz group and use Fubini on compact exhaustions. On almost every orbit, pull the tensor back to the group by a transformation taking a chosen reference momentum to the variable point and apply its inverse to the tensor slots. The resulting measurable tensor-valued function is invariant under left translation for Haar-almost every translation at Haar-almost every point. The change of variables $(g,h)\mapsto(gh,h)$ therefore makes it essentially constant on the group. Right multiplication by a fixed element of the little group, the subgroup fixing the reference momentum, leaves the argument momentum unchanged. The constant tensor is consequently fixed by that element. This reasoning uses the invariant measure on each homogeneous orbit, whose local null sets pull back to Haar-null sets. It permits singular measures in the mass parameter.

At a timelike rest momentum transversality sets every component with a temporal slot to zero. Spatial rotations then make $h$ a multiple of the spatial metric. Its trace is one, giving, on all timelike orbits,
$$
               h_{ab}(p)=\tfrac13\big(\eta_{ab}-p_ap_b/u\big),
               \qquad u=\eta_{ab}p^ap^b>0 .                         \tag{4}
$$
At a nonzero null momentum $k^a$, complete it to a null frame with two orthonormal spacelike transverse vectors. Transversality excludes the dual null direction paired with $k$. Plane rotations leave only $k_a k_b$ and the sum of the two transverse squares. The null rotations send each transverse vector to itself plus an arbitrary multiple of $k$ and fix $k$; invariance eliminates the sum of transverse squares. The remaining multiple of $k_a k_b$ has zero trace, contradicting (3) if this orbit has positive $\mu$ mass. This excludes its massless shell weight.

On the compact four-momentum region $0\le u\le1$, $1\le|\mathbf p|\le2$ of the forward cone, (4) gives $|h_{tt}|=|\mathbf p|^2/(3u)$ for $u>0$. The shell integral over that fixed spatial annulus is at least its ordinary spatial volume divided by $2\sqrt5$. Thus (3) and local finiteness of $\mu_{tt,tt}$ bound a strictly positive constant times $\int_{(0,1]}u^{-2}d\rho$. Finally $s^{-2}\rho((0,s])\le\int_{(0,s]}u^{-2}d\rho\to0$, proving (1).

**Position and momentum consequences.** In the source normalization the shell time-axis Laplace integral is $2\pi\sqrt u\,K_1(r\sqrt u)/r$, with $K_1$ the modified Bessel function. Multiplication by $r^6$ gives $2\pi u^{-2}z^5 K_1(z)$ at $z=r\sqrt u$. The function $z^5K_1(z)$ is bounded on the positive axis and decays exponentially at infinity. On $0<u\le1$ apply (1) and dominated convergence. On $u\ge1$, $r\ge1$, any polynomial growth of $\rho$ is dominated by the exponential in $\sqrt u$. This proves the first limit in (2). Tonelli and the same substitution give
$$
 \int_1^\infty r^5 K(r)\,dr
  =2\pi\int_{(0,\infty)}\frac{d\rho(u)}{u^2}
               \int_{\sqrt u}^{\infty}z^4K_1(z)\,dz ,
$$
which is finite by (1) near zero and exponential decay at infinity.

The [ultraviolet trace law](trace_invariant_mass_and_subtractions.md) gives $\int_1^\infty u^{-3}d\rho(u)<\infty$. In the original Fourier convention one may therefore make both scalar Euclidean subtractions directly at zero momentum squared. The resulting function at $s>0$ is
$$
 (2\pi)^3 s^2\int_{(0,\infty)}\frac{d\rho(u)}{u^2(u+s)} .
$$
Its value and first right derivative at zero are zero. After division by $s$ the integrand on $0<u\le1$ is bounded by $u^{-2}$ and tends to zero; on $u\ge1$ it is bounded by $u^{-3}$ for $0<s\le1$. This specifies the local subtraction constants and uses no positive spectral-gap assumption.
