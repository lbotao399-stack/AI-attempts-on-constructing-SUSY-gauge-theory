# The temporal gauge force in the physical signed Ward current

Task 27, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex, calculation following `af4e5e767a3503e27326bf364e36b9318147061a`. Use $t=N/3$, the fixed positive mass $1/2592$ or the strict running negative strip, periods, and original clover Gram $G_\sigma(u)$ in the [physical electric cutoff](current_electric_dimensions.md). Take $u=t,t\pm1$, with a centered single slab for the two neighbors and either adjacent single slab of the long arc at $t$. The source and sink are spatially summed at zero momentum. In the equivalent fixed-point convention the marked temporal link is averaged over its spatial translates relative to that point.

Write $S=\beta E$ for the original gauge action and $\nabla_e S$ for the temporal-link derivative in the great-circle unit-quaternion frame of the [source calculation](../signed_window/temporal_gauge_force_contact.md). For a mark $F$ on this slab, write $G_{\sigma,F}(u)$ for the corresponding integrated matrix. For each fixed real color Fourier vector $\theta$,
$$
 \left\|G_\sigma(u)^{-1/2}G_{\sigma,\exp(i\theta\cdot\nabla_e S/\sqrt\beta)}(u)
           G_\sigma(u)^{-1/2}- e^{-3|\theta|^2} I\right\|
 \le C_\theta/\beta .
 \tag{1}
$$
For the exact squared-force insertion one has
$$
 \left\|G_\sigma(u)^{-1/2}G_{\sigma,|\nabla_e S|^2/\beta}(u)
            G_\sigma(u)^{-1/2}-18 I\right\|\le C/\beta .
 \tag{2}
$$
The bounds use the mass and spin of that same Gram, including the signed negative running endpoint.

**Bessel derivatives in the two columns.** For $\lambda_d(x)=2e^{-x} I_d(x)/x$, $d=2j+1$ the electric dimension label, the Bessel lower bound of the [cutoff proof](current_electric_dimensions.md) gives $(\log\lambda_d)'(x)\ge-2/x$. For $r_d=I_{d+1}/I_d$ its integral representation makes $r'_d$ a strictly positive variance. The Riccati equation therefore gives $r_d<\sqrt{1+((d+1/2)/x)^2}-(d+1/2)/x$. Hence
$$
 -2/x\le (\log\lambda_d)'(x)
 \le -3/(2x)+(d+1/2)^2/(2x^2).
 \tag{3}
$$
In either centered one-slab current probability, every fixed positive moment of $d/\sqrt\beta$ is bounded uniformly. To see this directly from (1) of the cutoff proof, the bracket there, as a function of $P/\beta$, has second derivative $1/\sqrt{1+(P/\beta)^2}$. Up to $P=\beta$ this yields an exponent at most $-P^2/(2\sqrt2\beta)$. Above $P=\beta$ convexity and vanishing at zero bound the exponent by $-P(\operatorname{arsinh}1+1-\sqrt2)$. Integrating the two bounds, with the polynomial prefactor retained, proves the moment estimate. This applies in every complex plane direction. It holds jointly for fixed finite products of powers at the incident links by Hölder.

**One temporal plaquette and the exact force.** If $q_P=\operatorname{tr}_{\bf2}U_P/2$ on a single temporal face, $q_P-1$ is the electric multiplier $(\log\lambda_d)'(\beta)$ by differentiating the one-link kernel before convolution. Its squared mean in each centered column is $O(\beta^{-2})$ by (3). For a force squared divided by $\beta$, Haar integration by parts with the original temporal Fock rotation gives the multiplier
$$
 18+3\sum_{P\;\mathrm{six\ incident\ faces}}(\log\lambda_{d_P})'(\beta)
     -4j(j+1)/\beta .
$$
Here the final $j\in\{0,1,2\}$ is the matter color spin at the Gauss vertex. This identity holds between the two original clover insertions because neither uses the marked temporal link on the interior slab. The squared mean of its difference from 18 is $O(\beta^{-2})$. The same computation controls the original one-plaquette defect in the normalized current by $C/\beta$.

**Fourier observable.** For $z=\sqrt{1-|\theta|^2/\beta}$ the exact [temporal Gauss integration](../signed_window/temporal_gauge_force_characteristic.md) gives
$$
 \left[\sum_{j\;\mathrm{matter\ spins}} a_j(|\theta|/\sqrt\beta)P_j\right]
 e^{-6\beta(1-z)}
 \prod_{P\;\mathrm{six\ incident\ faces}}
       \lambda_{d_P}(z\beta)/\lambda_{d_P}(\beta).
$$
The finite-spin factor differs from identity by $O_\theta(1/\beta)$ by the explicit even finite character. Also $\beta(1-z)=|\theta|^2/(1+z)$. On $[z\beta,\beta]$ integration of (3) bounds the magnitude of the log of each ratio by $C_\theta(1/\beta+d_P^2/\beta^2)$; its upper bound is $-2\log z$. Consequently the ratios are uniformly bounded and their differences from one have squared means $O_\theta(\beta^{-2})$. Telescoping the product proves the same squared error relative to the scalar $e^{-3|\theta|^2}$.

At each odd long-arc midpoint the principal electric square roots and the plane column turn these squared errors into (1) and (2) by Cauchy–Schwarz. At the integer midpoint the two column vectors in the [adjacent-slab pairing](current_static_strip.md) have squared norms $v^*G_\sigma(t+1)v$ and $w^*G_\sigma(t-1)w$. Their product divided by $v^*G_\sigma(t)v\,w^*G_\sigma(t)w$ stays bounded for all nonzero directions in the two stated mass regimes. Apply the squared-error estimate to the column on which the multiplier acts and take the supremum over $v,w$. This proves both physical slab orderings.

In the original generators $-i\sigma_i/2$, the gauge force is $F=-\nabla_e S/2$. Thus $|F|^2/\beta$ gives $(9/2)I$ with error $C/\beta$ in the same normalized Gram. The force mark lies between the two current columns. It does not replace the ordered electric clover in either column.

**A bounded test of the measured force at the physical separation.** Smooth the three real components of $\nabla_e S/\sqrt\beta$ by adding an independent centered radial Schwartz random vector divided by $c\sqrt\beta$, where $0<c<1$ and its characteristic function is smooth and supported in the unit ball. This is the same measurement resolution as the [vacuum and bounded-word calculation](../signed_window/temporal_gauge_force_characteristic.md). For every $0<\epsilon<1$ the resulting matrix density, conjugated by $G_\sigma(u)^{-1/2}$ at both ends, differs from $e^{-|x|^2/12}I/(12\pi)^{3/2}$ by at most $C_{c,\epsilon}\beta^{-1+\epsilon}$ in the integral of its operator norm. In particular this controls every bounded measurable function of this measured force **relative to the original physical current**.

Indeed on $|\theta|\le c\sqrt\beta$ the ratio in (3) is evaluated over an interval of length at most $|\theta|^2$ with lower endpoint at least $\sqrt{1-c^2}\beta$. The log bound now costs $C_c|\theta|^2(1/\beta+d_P^2/\beta^2)$, and the ratios are bounded above by $(1-c^2)^{-1}$. The finite Fock factor costs $C_c|\theta|^2/\beta$ from its even character. Extract $e^{-3|\theta|^2}$ from the scalar prefactor; the residual differs from one by at most $C_c|\theta|^4/\beta$, since $\beta(1-z)\ge|\theta|^2/2$. Thus the Fourier matrix error in (1) is bounded throughout the ball by $C_c(|\theta|^2+|\theta|^4)e^{-3|\theta|^2}/\beta$. The centered noise multiplier differs from one by at most $C_c|\theta|^2/\beta$ by its finite second moment. Outside the ball only the Gaussian Fourier tail remains. Fourier inversion gives a $C_c/\beta$ bound on the supremum density error.

For each fixed integer $k$, every order-$k$ derivative of the smoothed Fourier matrix has integrable norm bounded uniformly in $N$. To verify this, differentiate the displayed electric multiplier. At stiffness at least $\sqrt{1-c^2}\beta$, a fixed number of Bessel derivatives uses only the orders $|d+i|$ for $|i|\le k$. The recurrence and monotone order bound each ratio to $I_d$ by $C_{k,c}(1+d/\beta)^k$. Derivatives of $z\beta$ of positive order, the even finite Fock character and the explicit exponential cost a polynomial in $1+|\theta|$ times the original Gaussian envelope. The bounds after testing on the centered columns follow from the fixed moments of the six electric labels; the adjacent mixed pairing uses their squared moments. Differentiation of the smooth noise transform has the same uniform bound. Integrating by parts $k$ times along the largest coordinate of $x$ therefore bounds the density error also by $C_{k,c}(1+|x|)^{-k}$. Integrate the supremum estimate on the ball of radius $\beta^{1/k}$ and this last bound outside. Taking $k>3/\epsilon$ proves the asserted rate.
