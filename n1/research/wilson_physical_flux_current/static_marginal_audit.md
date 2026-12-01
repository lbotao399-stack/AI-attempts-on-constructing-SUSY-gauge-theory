# One temporal plaquette at signed Wilson mass

Independent calculation by OpenAI Codex. Use the signed-mass $SU(2)$ Wilson–Majorana thermal torus, $|m|\le1/2592$ and $\beta=4/g^2\ge4$. Let $W$ be an original based temporal plaquette, $k_\beta(W)=\exp[-\beta(1-\operatorname{tr}W/2)]$ and $dW$ normalized Haar measure. Write $Q(l)$ for the one-bond kinetic-slice probability of spin $l/2$, $\chi_{l/2}$ for its character, and $\lambda_l=2e^{-\beta}I_{l+1}(\beta)/\beta$ for the convolution eigenvalue. The [box estimates](screening_audit.md) give $\mathbb E_Q[l(l+2)]\le C\beta$ and $Q\{u_l\ge h\}\le Ce^{-ch}$ for $h\ge A\beta$, with $u_l=\log(\lambda_0/\lambda_l)$.

## Original signed marginal

The change of variables by a site gauge rotation at the base conjugates $W$. The Haar links, oriented adjoint Berezin measure and thermal seam are invariant. Thus every scalar test can be replaced by its conjugacy average. For a class test $f$, replacing one kinetic kernel by $k_\beta f$ gives the eigenvalue $\int k_\beta f\chi_{l/2}\,dW/(l+1)$ at spin $l/2$. The normalized original functional is therefore

$$
\langle f(W)\rangle_m=\int f(W)k_\beta(W)h(W)\,dW,\qquad
h(W)=\sum_{\substack{l\ge0\\\mathrm{spins}\ l/2}}
\frac{Q(l)}{(l+1)\lambda_l}\chi_{l/2}(W).
$$

It suffices first to test $f=\chi_{j/2}/k_\beta$, which changes the convolution only on one representation. The static-pair bound $Q(l)/\lambda_l\le (1+l)^d\exp[C\beta-c u_{\lfloor (l-4)_+/6\rfloor}]$ implies compact convergence of this character series on $SL(2,\mathbb C)$: a compact set of matrices of norm at most $B\ge1$ has $|\chi_{l/2}|\le(l+1)B^l$ by the symmetric-power representation, and $u_j\ge c j\log(1+j/\beta)$. Character completeness now proves equality of the original finite signed measures and hence equality for all bounded Borel tests, including noncentral ones by conjugation averaging. The normalization is $\int k_\beta h\,dW=\sum_l Q(l)=1$. The deweighted integral is instead $\int h\,dW=Q(0)/\lambda_0$.

## Local angular insertions

Write $W=q_0\mathbf1-i\,\mathbf q\cdot\boldsymbol\sigma$ in the Pauli frame, so $q_0^2+|\mathbf q|^2=1$. Uniform conjugation averages give $\langle\mathbf q\rangle_m=0$ and the two-component moment equals $\delta^{ij}\langle1-q_0^2\rangle_m/3$ in this orthonormal frame. The Laplacian of the unit three-sphere obeys $\Delta q_0=-3q_0$, $|\nabla q_0|^2=1-q_0^2$ and $\Delta\chi_{l/2}=-l(l+2)\chi_{l/2}$. Integration by parts gives

$$
\langle q^i q^j\rangle_m
=\delta^{ij}\left(
\frac{\langle q_0\rangle_m}{\beta}
-\frac{\mathbb E_Q[l(l+2)]}{3\beta^2}\right).
$$

For the original clover in one temporal plane, each of its four oriented imaginary quaternions enters with coefficient $1/2$. The diagonal-leaf part of its color-summed square therefore has mean $4(1/2)^2\langle1-q_0^2\rangle_m=3\langle q_0\rangle_m/\beta-\mathbb E_Q[l(l+2)]/\beta^2$. Translation, reversal and conjugation preserve each single-leaf scalar. This determines the four diagonal temporal-leaf contributions to the local curvature-square Dirac contact per plane. Cross-leaf terms require their joint law. [Four clover leaves and source normalization](../wilson_temporal_clover_sources/operator_review.md)

For every fixed polynomial $f$ in the four real quaternion coordinates,

$$
|\langle f(W)\rangle_m-f(\mathbf1)|\le C_f/\beta .
$$

Indeed the conjugacy average of $f$ is a polynomial in $q_0$: its odd spatial moments vanish, and degree $2j$ spatial moments are constants times $(1-q_0^2)^j$ by spherical averaging. For powers of $q_0$ define $J_l=e^\beta\lambda_l$ as a function of $\beta$. The multipliers after dividing by $\lambda_l$ are $J_l^{(n)}/J_l$ for $q_0^n$. The modified Bessel equation gives

$$
\frac{J_l'}{J_l}=\frac l\beta+\frac{I_{l+2}}{I_{l+1}},
\qquad
J_l''+\frac3\beta J_l'-
\left(1+\frac{l(l+2)}{\beta^2}\right)J_l=0 .
$$

The successive Bessel ratio between $\exp[-\operatorname{arsinh}((l+2)/\beta)]$ and $\exp[-\operatorname{arsinh}((l+3/2)/\beta)]$ bounds $|J_l'/J_l-1|$ by $C/\beta+C l(l+2)/\beta^2$. In particular $0\le J_l'/J_l\le1+l/\beta$. On $l\le A'\beta$, for fixed $A'$, repeated differentiation of the ODE gives $|J_l^{(n)}/J_l-1|\le C_{n,A'}(\beta^{-1}+l(l+2)/\beta^2)$: the undifferentiated coefficient of $J_l$ differs from one by $l(l+2)/\beta^2$, the coefficient of $J_l'$ costs $3/\beta$, and each derivative of either coefficient costs at least one additional inverse power of $\beta$. The same induction without restricting $l$ gives $|J_l^{(n)}/J_l|\le C_n(1+l/\beta)^{2n}$. For $A'$ sufficiently large the box tail above $A'\beta$ absorbs this polynomial with error at most $C_n e^{-c'\beta}$. On the other labels the kinetic second moment supplies the asserted $C_n/\beta$ error.

A finite noncentral exponential source also has an exact formula. Take a real parameter $s_0$ and a real spatial Pauli-frame vector $\mathbf s$, with $|s_0|+|\mathbf s|\le T$ for fixed $T$. For $\beta\ge2(T+1)$ put $r=\sqrt{(\beta+s_0)^2+|\mathbf s|^2}$ and $\theta=\arccos((\beta+s_0)/r)$. Translating the central weight of coupling $r$ by the unit quaternion with coordinates $((\beta+s_0)/r,\mathbf s/r)$ and taking its conjugacy average gives

$$
\left\langle e^{s_0(q_0-1)+\mathbf s\cdot\mathbf q}\right\rangle_m
=e^{r-\beta-s_0}
\sum_{\substack{l\ge0\\\mathrm{spins}\ l/2}}Q(l)
\frac{\lambda_l(r)}{\lambda_l(\beta)}
\frac{\chi_{l/2}(\theta)}{l+1},
\qquad
\left|\left\langle e^{s_0(q_0-1)+\mathbf s\cdot\mathbf q}\right\rangle_m-1\right|
\le C_T/\beta .
$$

Here $0\le r-\beta-s_0\le T^2/\beta$ and $\theta\le2T/\beta$. Averaging $1-\cos[(l-2j)\theta]$ over the $l+1$ weights gives $|1-\chi_{l/2}(\theta)/(l+1)|\le l(l+2)\theta^2/6$. On $l\le A'\beta$, integrating $\partial_b\log\lambda_l(b)=J_l'(b)/J_l(b)-1$ between $b=\beta$ and $b=r$ bounds the modulus of the logarithmic ratio by $C_T(\beta^{-1}+l(l+2)/\beta^2)$. It stays bounded there, so its exponential has the same difference estimate. At $l>A'\beta$, use $|\partial_b\log\lambda_l(b)|\le1+l/b$ and the box tail. Indeed the resulting factor $e^{C_T(1+l/\beta)}$ is absorbed by $e^{-c l\log(1+l/\beta)}$ upon increasing the fixed $A'$. This proves the displayed bound using the kinetic second moment.

## Ward scope

For one-plaquette polynomial tests $f,g$, $|\langle fg\rangle_m-\langle f\rangle_m\langle g\rangle_m|\le C_{f,g}/\beta$ by the polynomial estimate and $f(\mathbf1)g(\mathbf1)=(fg)(\mathbf1)$. More generally multiplying the original integrand by $e^{sf(W)}$ gives at $s=0$ the exact derivative of a normalized bounded probe $O$ as $\langle f(W)O\rangle_m-\langle f(W)\rangle_m\langle O\rangle_m$, by differentiation of the original numerator and denominator. For a gluino probe these expectations use its original Berezin-saturated coefficient. The marginal supplies the mixed term only if the full insertion already depends solely on $W$.

For example, from any one-plaquette marginal $\mu$ above construct the conjugation-invariant signed two-variable measures $\mu\otimes\mu+t\chi_{1/2}(W)\chi_{1/2}(V)dW\,dV$. Both one-body marginals agree for all $t\in\mathbb R$, while their cross-character covariance changes by $t$ by character orthonormality. This tests the logical implication from one-body data. To control a ghost-linear supersymmetry Ward defect requires estimates on the joint original plaquette and gluino insertions which enter its variation.

The assumptions on $Q$ also permit a single-variable counterexample to the stronger bound $|\langle(1-q_0)^2\rangle|\le C/\beta^2$. At integer $\beta\ge4$, assign probability $1-1/\beta$ to $l=0$ and $1/\beta$ to $l=\beta$, and use the character formula above. The Casimir expectation is $\beta+2$. Both the threshold tail and the static-pair estimate hold for fixed constants: at the sole nonzero label $u_\beta\le C\beta$ and $\lambda_0^{-1}\le C\beta^{3/2}$ by restricting the defining Haar integral to a ball of radius $\beta^{-1/2}$. The $l=0$ contribution is nonnegative since its density is $k_\beta/\lambda_0$. At $l=\beta$ the contribution before weighting equals

$$
2+\frac{l(l+2)}{\beta^2}
-\left(2+\frac3\beta\right)\frac{J_l'}{J_l}.
$$

The two successive Bessel ratio bounds squeeze $J'_\beta/J_\beta$ to $\sqrt2$ as the integer $\beta$ tends to infinity (the prime differentiates the coupling with the label held fixed). The last display consequently tends to $3-2\sqrt2>0$. The full second deficit moment is at least $(3-2\sqrt2)/(2\beta)$ for all sufficiently large integer $\beta$. This is an example within the spectral bounds, not an identification of the Wilson thermal law.

The same test family can have exponentially growing total variation. Write $q_0=\cos\theta$ and restrict to the class interval $4\pi/3\le(\beta+1)\theta\le5\pi/3$. There $\chi_{\beta/2}(\theta)/(\beta+1)=\sin[(\beta+1)\theta]/[(\beta+1)\sin\theta]\le-c$, the Haar volume is at least $c'\beta^{-3}$, and $k_\beta\ge e^{-C/\beta}$. Since $\lambda_\beta/\lambda_0=e^{-u_\beta}\le e^{-c''\beta}$, the density on this interval is at most $-c'''/(\beta\lambda_\beta)$ for all sufficiently large integer $\beta$. The total variation thus exceeds $c\,e^{c''\beta}/\beta^4$, using $\lambda_0\le1$. In particular the static-pair hypotheses alone do not imply a coupling-uniform bound for all bounded plaquette tests.
