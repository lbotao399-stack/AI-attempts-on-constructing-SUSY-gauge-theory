# Electric and magnetic currents at separated physical times

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input `d3cc28ae64e5c5168b384c188b6ff6170cb71083` and the companion [complete commutator proof](reviews/complete_commutator_propagation.md). Fix $K_0>0$, $3\mid N$, spatial volume $V=N^3$, $\beta=4\log N/K_0$, and $|m|\le1/2592$. All estimates are uniform in this mass cap for sufficiently large $N$.

For electric and magnetic source labels $i,j\in\{E,B\}$, let $G_{ij}(t)$ be the Hilbert–Schmidt inner product (conjugate-linear in its first argument) of the corresponding four propagated current rows, divided by the original $VZ_N$. The row for output $\alpha$ and source $i$ is $T^{t/2}Q^i_\alpha T^{(N-t)/2}$, with $TQ^i_\alpha T$ the original two-step mark and $Z_N=\operatorname{Tr}_{\rm phys}T^N$. This uses the original spinor, spatial sum, electric derivatives and magnetic clover leaves. Write $J=\lceil240\log N\rceil$. At every separated time of the original dictionary,
$$
 \lambda_{\min}(G(t))\ \ge
 \frac{c N^{-20}}{V\beta^6}\exp[-(2N+3t)J].                              \tag{1}
$$
In particular, at $t=N/3$ this applies to every complex electric–magnetic linear combination, including the combination minimizing its propagated norm.

## Electric coefficient visible in the commutator

Write $Q_\alpha=aQ^E_\alpha+bQ^B_\alpha$ with complex coefficients $|a|^2+|b|^2=1$. Its normalized propagated norm squared is the corresponding quadratic form of $G(t)$. In the notation of the companion proof, $f$ is the half-trace of one spatial plaquette, $A_\alpha$ its bounded electric commutator test, and $\rho=T^N/Z_N$. Since the magnetic vertex is multiplication,
$$
 [Q_\alpha,f]=a[Q^E_\alpha,f].
$$
For $|a|\ge N^{-10}$ use $(a/|a|)A_\alpha$ as the test. Equation (2) of the companion proof gives a real pairing at least $c|a|\beta^{-3}$. Its graph-form bound (6) holds separately for the electric and magnetic vertices, hence uniformly for these combinations. Set $Y=\log(C_T/T)$ with $C_T$ the same kinematic upper bound as in that proof. Project the three test outputs to the input energy interval of width $J$ and its two neighbors. The removed pairing has modulus at most
$$
 C(1+V)^{13}e^{-J/4}\le C' N^{-21}.
$$
For large $N$ this is below half the original pairing, uniformly in $a,b$. Equations (9)–(11) of the companion proof bound the modulus of the retained pairing by $C\exp[NJ+3tJ/2]$ times the square root of $V$ times the quadratic form. Squaring gives (1). This step uses the actual directed spectral weights and requires no reflection of the complex combination.

## Small electric coefficient

For a physical transfer eigenstate $s$ of eigenvalue $\lambda_s>0$ put $Y_s=\log(C_T/\lambda_s)$ and $w_s=\lambda_s^N/Z_N$. Retain pairs $(r,s)$ with $|Y_r-Y_s|\le J$. Measure their squared row norm with weights $w_s$, summed over the four original outputs. The [magnetic window](magnetic_spectral_window.md#explicit-exponent-on-the-full-cap) places weight at least $cV/\beta$ on $Y_r-Y_s\le10\log N$. Removing $Y_s-Y_r>J$ costs at most $CV e^{-NJ}$, since $w_s\le w_r e^{-NJ}$ there and the four magnetic operator norms squared sum to at most $CV$. Thus the magnetic norm on the retained pairs is at least $c\sqrt{V/\beta}$.

For each input $s$, every unit vector $u$ in its retained output space has $\|(1+Y)^2u\|\le(1+Y_s+J)^2$. The electric graph-form bound (6), tested against $s$, bounds the compressed column norm by $CV(1+Y_s+J)^2$. The thermal fourth moment satisfies $\sum_s w_s(1+Y_s)^4\le C(1+V)^4$. The electric norm on all retained pairs is therefore at most $CV(1+V+J)^2$. If $|a|<N^{-10}$ and $N$ is large, its contribution is at most $C/N$, while $|b|>1/2$. The triangle inequality on this common set gives the mixed norm at least $c'\sqrt{V/\beta}$. Each retained term in the physical propagated square is multiplied by $(\lambda_r/\lambda_s)^t\ge e^{-tJ}$. Division by $V$ gives $c''e^{-tJ}/\beta$, which implies (1).

## Relative evaluation on the October forest interval

Now restrict to $\max(-1/2592,-3g_N^2/25)\le m\le1/2592$, $g_N^2=4/\beta$. On each adjoint field sum all closed center signatures and keep the field when its posterior probability of periodic flux is at least $1/2$. Use the exact signed normalizer of this restriction. Each entry of $G(t)$ is a linear combination of one-history ordered clover pairs with one complementary Pfaffian. This follows by polarization of their original coherent kernels, retaining the reflected first source and the second source independently. Equivalently one expands each of the electric and magnetic clovers at its two original cuts before the Grassmann integration. A based leaf extends to every closed-signature sector by multiplying its color vector by the assigned face sign. Its norm is bounded in all sectors, and the spatial sums and spin traces cost only powers of $N$. The [center-flux variation estimate](center_flux.md#an-adjoint-only-test-with-the-original-vacuum-normalization) applies entrywise, including the scalar vacuum. Its [forest extension](forest_center_window.md) gives an upper logarithmic rate $-4/K_0$ in units of $N^2\log N$ for the operator norm of the matrix error. Hermitian symmetrization of the resulting estimate preserves this bound.

At $t=N/3$, (1) costs at most $3NJ+20\log N+\log(V\beta^6/c)$ in the negative logarithm. This is negligible on the flux-error scale. Hence the same upper rate $-4/K_0$ holds for the error **relative to the original quadratic form**, uniformly over all nonzero complex source directions and all masses in this interval. The restricted expanded integral is then positive definite. Integrating normalized October gauge transitions with unit outgoing mark preserves these initial integrals. This conclusion uses the complete torus in the flux test. Local free-patch replacement of the full current requires its own rate comparison.

The two-source Gram determinant is positive. The physical tuning determinant $c_1\tau_2-c_2\tau_1$ involves the ordered centered differences and spin readouts. Its sign and the sign of the independent Ward numerator remain open.

## Centered time differences relative to the complete current

There is also a bound in the original time-difference norm. For $0<\epsilon<1/3$ fixed, consider real transfer exponents $\epsilon N\le u\le(1-\epsilon)N$. They extend the positive spectral sum and agree with the physical dictionary at separated integer times. Equation (6) of the complete commutator proof gives
$$
 \|(1+Y)^{-2}Q_\alpha(1+Y)^{-2}\|\le CV
$$
as a bounded bilinear form. Put $p=2N/u$. Since $2p\le4/\epsilon$, the thermal moment of fixed order proved there gives
$$
 \|T^{u/2}(1+Y)^2\|_p
 =Z_N^{1/p}\big(\operatorname{Tr}\rho(1+Y)^{2p}\big)^{1/p}
 \le C_\epsilon Z_N^{1/p}(1+V)^2.
$$
Apply the same inequality with $N-u$ in place of $u$. Their reciprocal Schatten exponents sum to $1/2$. Hölder and the four spin outputs give $c_2(u)\le C_\epsilon V(1+V)^8$ throughout this interval. One may first use finite transfer projections in all three factors. The two external factors converge in their displayed Schatten norms, and on every finite pair the bounded form has exactly the original current matrix element.

For $t=N/3$, the [complete-current floor](reviews/complete_commutator_propagation.md) gives $-\log c_2(t)\le3N\lceil200\log N\rceil+\log(V\beta^6/c)$. Its positive transfer sum gives convexity of $\log c_2(u)$ by scalar Hölder. Interpolating from $t$ to $\epsilon N$ or $(1-\epsilon)N$ bounds the logarithm of either neighboring ratio $c_2(t\pm2)/c_2(t)$ by
$$
 \frac{2}{(1/3-\epsilon)N}
 \left[3N\lceil200\log N\rceil+
 \log\big(C_\epsilon V^2(1+V)^8\beta^6/c\big)\right].
$$
In the [original spectral dictionary, equation (14)](../b08_current_comparison_20261128/temporal/complete_current_absolute_normalization.md), the relative centered-current norm squared is $(c_2(t-2)+c_2(t+2)-2c_2(t))/(4c_2(t))$. It is nonnegative. Taking the cutoff limit first and then $\epsilon\downarrow0$ yields
$$
 \limsup_{N\to\infty}\ \sup_{|m|\le1/2592}
 \frac1{\log N}\log\!\left(1+
 \frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}\right)\le3600 .
$$
This controls the centered difference at the original separated cuts by a power of the cutoff. A uniform constant or decay in physical units would require further estimates.
