# An exact thermal pole at every physical blocking depth

Issue #305, C14. Li Botao (operator), OpenAI Codex (calculation). Consider the vacuum second moment in [the quadratic response](terminal_quadratic_response.md), on the actual $N=32b$ torus with $b=3^j$, $j\ge1$. Its integrand has infinite essential supremum under the original massless gauge probability at **each fixed cutoff and bare coupling**. Here is its exact value on a charged subspace approaching a flat thermal resonance.

Keep all spatial links at identity. Choose a constant diagonal temporal link whose two fundamental eigenvalues are $\exp(\pm i(\pi-\theta)/(2N))$, $0<\theta<\pi$. Every plaquette is identity. In the adjoint representation the two charged phases per step are $\pm(\pi-\theta)/N$ and the neutral phase is zero. With the original antiperiodic spin seam the combined fine temporal momenta are the thermal momenta $(2n+1)\pi/N$ shifted by these phases. The two charged colors admit momenta $q=\pm\theta/N$. A zero of the free overlap on commuting links requires every momentum to vanish modulo $2\pi$: all sines must vanish and the Wilson scalar $-1+\sum_\mu(1-\cos p_\mu)$ must be negative. Thus the full matrix is invertible for $0<\theta<\pi$. At $\theta=0$ it has exactly eight zero modes, the four spin components at each of the two charged zero momenta.

With zero spatial momentum and any combined temporal momentum $q$ other than zero modulo $2\pi$, the Hermitian Wilson kernel square is one. The donor normalization gives
$$
 D(q)=\tfrac12(1-\cos q+i\gamma_4\sin q),\qquad
 D(q)^{-1}-1=-i\gamma_4\cot(q/2).
$$
Here $\gamma_4$ is the original Hermitian temporal spin matrix with $\gamma_4^2=1$. Use the actual tree average $Q_b$. The links commute, so every hierarchical transport to a cell root gives the same phase as the straight path. On a normalized coarse mode with zero spatial momentum only the spatially constant fine mode survives: the uniform length-$b$ cell sum is zero for every nonzero spatial alias. In time the $b$ fine modes $q+2\pi l/b$, $0\le l<b$, map to the same coarse mode with combined temporal momentum $bq$. The squared overlaps with its normalized lift are
$$
 \frac1{b^2}\left|\frac{\sin(bq/2)}{\sin(q/2+\pi l/b)}\right|^2.
$$
Indeed the normalized fine plane wave, summed over a cell with the stated transports, gives $b^{-1}$ times the one-dimensional geometric sum as its coefficient in the normalized coarse plane wave. The three spatial factors are one. Differentiating the logarithmic derivative of the finite sine product for $\sin(bu)$ gives
$$
 \sum_{\substack{0\le l<b\\\mathrm{temporal\ aliases}}}
     \csc^2(u+\pi l/b)=b^2\csc^2(bu).
$$
One more differentiation gives $\sum_l\csc^2(u+\pi l/b)\cot(u+\pi l/b)=b^3\csc^2(bu)\cot(bu)$ with the same temporal aliases. Thus the *entire* physical compression on that charged coarse mode is
$$
 b^{-1}Q_b(D^{-1}-1)Q_b^T\big|_{bq}
       =-i\gamma_4\cot(bq/2).
$$
The two choices $q=\pm\theta/N$ contribute exactly $8\cot^2(\theta/64)$ to the squared Hilbert–Schmidt norm of this matrix. All other coarse modes give nonnegative contributions.

For any finite threshold take $\theta>0$ small enough that this displayed contribution exceeds it. At those links the vacuum Pfaffian and all plaquette factors are strictly positive. The strict inequality and positivity persist on a full open link neighborhood by continuity. Its normalized vacuum probability is positive for every finite $\beta\ge0$, in particular for the coupling selected by the Ward construction at this cutoff. Hence multiplying the quadratic integrand by the physical $b^{-2}$ does not give any finite essential-supremum bound. The probability of the neighborhoods still matters for its second moment.

At $\theta=0$ the eight kernel modes are covariantly constant for the combined adjoint and spin transport, so $Q_b$ is isometric on them. The top-word density is then strictly positive by the [kernel detection criterion](fixed_resolution_saturation.md). The constant and quadratic coefficients of the [positive source polynomial](terminal_quadratic_response.md) are both zero there since $d=8$. Continuity of the polynomial coefficients gives open sets of *invertible* fields on which their sum, even before multiplying its quadratic term by the physical $x^2$, is arbitrarily small relative to the full physical top word. Indeed each open neighborhood of the resonant field contains members of the displayed invertible family. This excludes any finite pointwise domination of the physical top word by those two coefficients at the given cutoff. An integrated bound for the full sum remains possible.
