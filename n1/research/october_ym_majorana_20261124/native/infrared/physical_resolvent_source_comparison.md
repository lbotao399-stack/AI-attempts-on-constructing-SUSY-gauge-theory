# A local physical resolvent comparison for the complete Majorana source polynomial

OpenAI Codex for Li Botao. Use either native reconstructed adjoint action at zero mass or the original nearest-neighbor Wilson–Majorana action at any real mass with nonzero signed thermal partition. Work in physical units at fine spacing $a$. Thus $D$ is the original cell Dirac operator divided by $a$, and a physical row $F$ is the original cell source row divided by $\sqrt a$. These simultaneous replacements preserve the source covariance. Keep the original vacuum normalization in all coefficients, also on kernel-saturated configurations. Write $P_F(\eta)$ for the complete unnormalized source polynomial of these rows. On every field set $H=\gamma_5D$, which is self-adjoint, and $A=CD=(C\gamma_5)H$, the physical skew operator. The unitary matrix $C\gamma_5$ acts at one point. For a specified positive physical inverse length $\mu$, use the bounded gauge-covariant row filter
$$
 S_\mu=\mu^2(H^2+\mu^2)^{-1}.
$$
For the native continuum, insert the actual continuum row $F S_\mu$ into the finite-output bordered formula. The operator $H$ in this row is the reconstructed continuum operator. All operations act on the original fixed-background Dirac operator, with its spin structure and gauge frame.

**Exact identity.** In the ordered source convention $P_F=P_0\exp(\eta^TF A^{-1}F^T\eta/2)$ on invertible fields, let $A^+$ be the inverse between the orthogonal kernel complements, zero on the left kernel. Define
$$
 K_\mu=(I-S_\mu^2)A^+
 =\big[H(H^2+\mu^2)^{-1}+\mu^2 H(H^2+\mu^2)^{-2}\big](C\gamma_5)^\dagger .
$$
Then on every configuration and in every charge sector,
$$
 P_F(\eta)=
 \exp\!\left(\frac12\eta^TF K_\mu F^T\eta\right) P_{F S_\mu}(\eta),
 \qquad K_\mu^T=-K_\mu,\qquad \|K_\mu\|\le \mu^{-1}.             \tag{1}
$$
Indeed $A^\dagger A=H^2$ and $AA^\dagger=(A^\dagger A)^T$ by skew symmetry. Functional calculus gives $S_\mu A^+=A^+ S_\mu^T$. In an orthonormal splitting into kernel and complement, the finite source Berezin formula consists of the full kernel saturation wedge multiplied by the pseudoinverse Gaussian and the primed vacuum weight. The kernel rows are identical for $F$ and $FS_\mu$ because $S_\mu$ is the identity there. Their Gaussian covariances differ by $F(A^+-S_\mu A^+ S_\mu^T)F^T$. For the left-coupled Berezin integral with exponent $-\chi^TA\chi/2+\eta^TF\chi$, the degree-$2k$ coefficient differs from the ordered Wick-minor polynomial by $(-1)^k$, equivalently $\eta\mapsto i\eta$. In that convention (1) has a minus sign in its Gaussian exponent, with identical norm estimates. This proves the identity in both conventions, including when the list fails to saturate the kernel and both polynomials vanish. The bound uses $x/(1+x^2)+x/(1+x^2)^2\le1$ for $x=|\lambda|/\mu$: each summand is at most $1/2$. Physical-unit conversion at a kernel also follows from the original bordered polynomial by continuity in the mass at fixed field, or directly by the common kernel wedge and primed normalization. No shifted vacuum measure appears.

For $t>0$ let $\|P\|_t^2=\sum_{I\ {\rm ordered\ subsets}}t^{|I|}|P_I|^2$, the full exterior Hilbert norm on the finite source output. Write $\|F\|_{\rm HS}^2=\operatorname{Tr}(FF^\dagger)$ in physical units. At every field,
$$
 e^{-t\|F\|_{\rm HS}^2/(4\mu)}\|P_{F S_\mu}\|_t
 \le\|P_F\|_t
 \le e^{t\|F\|_{\rm HS}^2/(4\mu)}\|P_{F S_\mu}\|_t .           \tag{2}
$$
To check the constant, skew-unitary congruence puts $F K_\mu F^T$ in paired blocks with amplitudes $\alpha_j\ge0$. In one two-generator exterior algebra multiplication by the Gaussian is the identity on one-forms and has triangular two-by-two matrix with diagonal one and off-diagonal $t\alpha_j$ on the even subspace. Both it and its inverse have norm $\exp[\operatorname{arsinh}(t\alpha_j/2)]$. The total norm is at most
$$
 \exp\!\left(\frac{t}{2}\sum_{j\ {\rm skew\ blocks}}\alpha_j\right)
 =\exp\!\left(\frac{t}{4}\|F K_\mu F^T\|_1\right)
 \le\exp\!\left(\frac{t}{4\mu}\|F\|_{\rm HS}^2\right).
$$
Here $\|\cdot\|_1$ is the sum of singular values. Thus the estimate also permits a growing finite list at fixed total squared row norm.

**Locality in physical distance.** Let $X,Y$ be two sets of sites or native physical points. For Wilson use the physical nearest-neighbor graph distance, including the seam, and assume $a\mu\le16$. For the native operator use the flat torus distance. In either case
$$
 \|\mathbf1_X S_\mu\mathbf1_Y\|\le2e^{-\mu\,{\rm dist}(X,Y)/32},
 \qquad
 \|\mathbf1_X K_\mu\mathbf1_Y\|\le\frac4\mu
                           e^{-\mu\,{\rm dist}(X,Y)/32}.             \tag{3}
$$
Conjugate $H$ by multiplication by $\exp(\kappa\,{\rm dist}(\cdot,Y))$. In Wilson units every neighboring block has norm at most $1/a$. The Schur test bounds the change in $H$ by $8(e^{\kappa a}-1)/a$. Choose $\kappa=a^{-1}\log(1+a\mu/16)\ge\mu/32$. In the native case the Dirac Leibniz rule for a Lipschitz distance function bounds the change by $\kappa$; take $\kappa=\mu/2$. In both cases each conjugated resolvent $(H\pm i\mu)^{-1}$ has norm at most $2/\mu$ by the Neumann series. Their difference times $\mu/(2i)$ gives $S_\mu$. For $K_\mu$ take their half-sum plus $\mu/(4i)$ times the difference of their squares, ordered with $H-i\mu$ first, followed by the local unitary $(C\gamma_5)^\dagger$. This proves the two bounds on all backgrounds, irrespective of the spectral multiplicities or holonomy.

**Under the original gauge law.** For any measurable gauge event and all families with $\sup_{a,U}\|F\|_{\rm HS}^2<\infty$, (2) bounds the gauge integral of either exterior norm on that event by a fixed multiple of the other, also after division by the modulus of the original nonzero physical partition. Consequently uniform boundedness and uniform small-event integrability of the full positive source envelope are equivalent to those of the smoothly filtered rows. The filter preserves the entire kernel at unit weight and the difference has a uniformly local physical contraction (3). For the complementary rows $F(I-S_\mu)$ alone the kernel wedge vanishes at positive nullity. At invertible fields their covariance is $F(I-S_\mu)^2 A^{-1}F^T$ and the same singular-value estimate gives the pointwise bound
$$
 \|P_{F(I-S_\mu)}\|_t\le
       \exp[t\|F\|_{\rm HS}^2/(4\mu)]\,|P_0|.
$$
This controls all such source degrees against arbitrary bounded measurable gauge spectators on either native massless measure, since the vacuum weight is nonnegative. On Wilson it retains the original factor $\int |P_0|e^{-\beta E}\,dH/|Z_m|$, bounded on the proved sign window. At a physical negative Ward mass outside that window (2) still holds without a change of denominator. The full absolute estimate there, and the native endpoint with the low filtered rows, remain open. An unbounded composite-row norm must be included with its actual value in (2).

[Native original source and saturation formula](../../../stage30_20261124/infrared/full_source_mass_envelope.md) · [Wilson original source polynomial](../../../stage35_20261124/sources/full_block_source_probe.md)
