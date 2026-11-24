# Signed thermal pressure, spatial Wilson loops and electric representation weights

Li Botao, human operator. OpenAI Codex. Take the original adjoint Wilson–Majorana thermal transfer with $|m|\le1/2592$ on a cubic spatial torus of $V_s$ sites with each spatial extent at least three, temporal period $n\ge 3$, and $V=nV_s$. Give spatial and temporal plaquettes coefficients $s,b$ respectively, multiplying the original energy $1-\operatorname{tr}_{\bf2}U_P/2$. Denote its partition by $Z(s,b)$ and the corresponding pure Wilson partition by $Z_{\rm g}(s,b)$. Partition ratios below use identical original fermion normalization. For $\beta\ge2$ put
$$
 B=1+(n^{-1}+V^{-1})\log\beta .
$$
A universal $C$ controls the following observables at $s=b=\beta$, throughout the signed interval.

## Pressure costs

The [canonical temporal transfer](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) is $A K_b A$, with $A^2=e^{-sE_{\rm spatial}}F_m^{\rm can}$. Its one-link electric kernel uses $e^{-b}e^{b\operatorname{tr}W/2}$, inclusive of the Wilson constant. The canonical Fock space at a slice has $M=6V_s$ modes. The one-particle matrices there satisfy $1-1/2592\le B_m\le 7+1/2592$ and $\|A_{\rm can}\|\le 3$. The diagonal occupation factors in $\det B_m\,\Gamma(B_m^{-1})$ are products of at most $M$ eigenvalues. The pair generator $c^T A_{\rm can}c/2$ has norm at most $M\|A_{\rm can}\|/2$ by the unitary skew normal form and the CAR. Applying the exponential norm bound to both it and its inverse in the Fock density gives
$$
 e^{-CM}I\le F_m^{\rm can}\le e^{CM}I .
$$
Compare the positive operators $K_b^{1/2}A^2 K_b^{1/2}$ on the invariant Hilbert space by min–max and take their $n$th-power traces. For the lower comparison with $F=I$ keep just its invariant Fock vacuum subspace, giving $Z_{\rm g}$. For the upper comparison the spectator Fock trace before gauge projection contributes the character of its gauge representation at the temporal holonomies. Its modulus is at most $2^M$ against the positive pure Wilson integrand. The common normalization between canonical and original $Z$ costs at most $e^{CV}$ throughout this fixed mass interval. Thus
$$
 e^{-CV}Z_{\rm g}(s,b)\le Z(s,b)\le e^{CV}Z_{\rm g}(s,b).
 \tag{1}
$$

In the lower pure bound at $(\beta,\beta)$ fix a spanning tree to identity, exactly preserving normalized Haar on the $3V+1$ independent links. Give each a chord ball of radius $\beta^{-1/2}$ about identity. Each ball has Haar probability at least $c\beta^{-3/2}$ and each plaquette chord is at most $4\beta^{-1/2}$. Thus
$$
 Z_{\rm g}(\beta,\beta)\ge e^{-48V}(c\beta^{-3/2})^{3V+1}.
$$
For any $s\ge0$ and $b\ge\beta$, drop every spatial plaquette and the last temporal plaquette along each of the $3V_s$ spatial-edge time chains. At fixed temporal links, integration along each open chain gives the $(n-1)$st power of the normalized one-link integral by Haar translation at each endpoint. This integral is at most $C\beta^{-3/2}$, by its density proportional to $e^{-\beta y}\sqrt{y(2-y)}\,dy$ on $0\le y\le2$. Consequently
$$
 Z_{\rm g}(s,b)\le(C\beta^{-3/2})^{3V-3V_s},\qquad
 \log\frac{Z(s,b)}{Z(\beta,\beta)}\le C V B .
 \tag{2}
$$
The unmatched time-boundary term is $\tfrac32(3V_s+1)\log\beta$.

## Actual spatial one-slice marginal

With $T=A K_\beta A$ at the original stiffness, lowering all spatial coefficients by $u$ gives $e^{uE_{\rm spatial}/2}T e^{uE_{\rm spatial}/2}$. Its log partition is convex in $u$, since it is $2n$ times the logarithm of the Schatten $2n$ norm of $e^{uE_{\rm spatial}/2}T^{1/2}$. Complex interpolation between real endpoints uses only a unitary left multiplier on each vertical line. Its derivative at zero is $n\operatorname{Tr}(E_{\rm spatial}T^n)/\operatorname{Tr}T^n$. Equation (2) at $(0,\beta)$ and spatial and translation symmetry therefore give, for each single spatial plaquette $P$,
$$
 0\le \left\langle 1-\operatorname{tr}_{\bf2}U_P/2\right\rangle_m
       \le C B/\beta .                                           \tag{3}
$$
The single-slice marginal on gauge links is positive since gauge-invariant positive multiplication has positive thermal expectation. For a same-slice loop $\gamma$ filled by $A_\gamma$ conjugated elementary plaquettes with multiplicities, the chord of its holonomy is at most their sum of chords, by telescoping unitary words. Chord squared equals twice the normalized trace defect. Cauchy–Schwarz and (3) give
$$
 0\le\left\langle 1-\operatorname{tr}_{\bf2}U_\gamma/2\right\rangle_m
       \le C A_\gamma^2 B/\beta .                                \tag{4}
$$
A bounded measurable same-slice gauge spectator costs only its supremum times this bound, by positivity of that marginal. At $n=N$, $V=N^4$, $\beta=4\log N/K$ with fixed $K>0$, $B$ is bounded and (4) tends to zero whenever $A_\gamma=o(\sqrt{\log N})$. A loop with given nonzero physical area requires a different estimate.

## Positive electric spectral marginal of the same signed transfer

The one-link eigenvalue on the $SU(2)$ representation of dimension $d\ge1$ is $\lambda_d(x)=2e^{-x}I_d(x)/x$, where $I_d$ is the modified Bessel function. In the electric transfer $L=K_\beta^{1/2}A^2 K_\beta^{1/2}$ the spectral projections of the one-link representation commute with the vertex gauge constraints. They have a positive probability law in $L^n/\operatorname{Tr}L^n$. Write $\mathbb E_{\rm el}$ for this law at a single spatial link in a generic slab. Spatial and translation symmetry make it the same at every link.

For $r_d(x)=I_{d+1}(x)/I_d(x)$ one has $r'_d>0$ from the variance of $t$ in $e^{xt}(1-t^2)^{d-1/2}\,dt$ on $[-1,1]$, and $r'_d=1-(2d+1)r_d/x-r_d^2$ by the Bessel recurrences. Hence $r_d<\sqrt{1+[(d+1/2)/x]^2}-(d+1/2)/x$. The recurrence $r_d=[2(d+1)/x+r_{d+1}]^{-1}$ applied to this upper bound at $d+1$ gives $r_d>\sqrt{1+[(d+3/2)/x]^2}-(d+3/2)/x$. Inserting these bounds in $(\log\lambda_d)'=(d-1)/x-1+r_d$ gives
$$
 \sqrt{1+[(d+3/2)/x]^2}-1-\frac5{2x}
 \le (\log\lambda_d(x))'
 \le \sqrt{1+[(d+1/2)/x]^2}-1-\frac3{2x}.
 \tag{5}
$$
In particular $h(d)=\log[\lambda_d(2\beta)/\lambda_d(\beta)]$ satisfies
$$
 h(d)\ge \beta\left(\sqrt{1+[d/(2\beta)]^2}-1\right)-\tfrac52\log2.
$$
Replace each one-link kernel by $\lambda_d(\beta)\exp[t\min(h(d),J)]$ on its representation, $0\le t\le1$, $J>0$. These positive kernels commute with the vertex actions. The same Schatten interpolation, now in the electric representation using $K_\beta^{1/2}A$, gives convexity of the log partition. Its derivative at zero equals $3V\mathbb E_{\rm el}\min(h(d),J)$. At one the full product kernel is bounded above in operator order by $K_{2\beta}$, since its positive eigenvalues satisfy this inequality. Congruence, min–max and (2) at $(\beta,2\beta)$ bound the end log ratio by $CVB$. Monotone convergence as $J$ increases gives
$$
 \boxed{\displaystyle
 \mathbb E_{\rm el}\left[\sqrt{1+[d/(2\beta)]^2}-1\right]
                 \le C B/\beta .}                                \tag{6}
$$
This local spectral bound uses the positive thermal state of the original signed partition at the physical mass. The electric representation is unbounded and every representation sector is retained.
