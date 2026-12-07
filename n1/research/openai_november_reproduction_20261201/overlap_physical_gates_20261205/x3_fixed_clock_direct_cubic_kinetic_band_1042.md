# X3: direct fixed-clock regular cubic truncation from local kinetic density

This bounds the middle part of the **original fixed-displacement**, opposite-chirality crossed cubic on the full native massless AP overlap ensemble at its prescribed coupling $\beta=4\log N$. It does not use a diffuse source, separation averaging, a change of clock, or a comparison with an auxiliary gauge ensemble. A remaining ultrasoft contribution is explicitly excluded on both sides of the comparison.

Let $P_x,P_y$ denote the original opposite-chirality site projections, with $y=x+Re_4$ at the actual clock. Write $B=D^{-1}-I$ on the regular sea, $E_u=1_{[0,u^2]}(D^\dagger D)$, and $r_z(u)=\operatorname{tr} E_u(z,z)$. All regular expectations below use the original massless weight, divided by its full partition function. With
$$
K_N=N^{-6}+\mathbb E_0 W_{\mathrm{loc}}(z)^3,
$$
the [native local kinetic estimate](x3_kinetic_local_density_and_anchored_second_coefficient_0942.md) and original AP translation give $\mathbb E_0r_z(u)^{3/2}\le C(u^6+K_N)$ uniformly in $z$. Since $0\le r_z\le12$, the same right-hand side, with a different constant, bounds $\mathbb E_0r_z(u)^3$.

For a Borel interval $I\subset[u,2u]$ of singular values, let $E_I$ denote its projection. The exact overlap satisfies normality; $B,E_I$ and any bounded scalar spectral weight commute. Thus for any scalar spectral multiplier $F$ with norm at most one the following holds pointwise on every regular field:
$$
\|P_x F B E_I F P_y\| \le C u^{-1}
  \|E_I P_x\|_{\mathrm{HS}}\|E_I P_y\|_{\mathrm{HS}}
\le C u^{-1}\sqrt{r_x(2u)r_y(2u)} .
$$
For the unfiltered covariance simply set $F=1$. This factorization is a singular-value band estimate, not a claim that the filters respect any Ward insertion beyond this crossed covariance. Cauchy–Schwarz at fixed $x,y$, with no site independence, yields
$$
\|P_x F B E_I F P_y\|_{L^3(P_0;\mathrm{op})}
\le C(u^2+K_N^{1/3}u^{-1}).
$$
Dyadic decomposition and the $L^3$ triangle inequality give, for $0<\varepsilon\le\delta\le1/2$,
$$
\|A_{[\varepsilon,\delta)}\|_3\le C(\delta^2+K_N^{1/3}/\varepsilon),\qquad
\|A_{[\delta,1]}\|_3\le C(1+K_N^{1/3}/\delta).
$$
Handle the bounded high end directly or by a final broad band. The identity $A_{[\varepsilon,1]}=A_{[\varepsilon,\delta)}+A_{[\delta,1]}$ holds before taking the cubic.

For the unfiltered original polarization, the GW contact is color-diagonal and removed by the onsite epsilon contractions, as in the [chiral source construction](x3_chiral_cross_spurion_and_exact_neutral_residue_0812.md). In this statement, $A_I$ denotes the corresponding crossed site block restricted to band $I$ with the chosen filter. Its regular reading is therefore the fixed homogeneous cubic in the crossed matrix $A$ with the original Grassmann ordering. Denote that polynomial by $C_{xy}(A)$; finite row dimension gives
$$
 |C_{xy}(A)-C_{xy}(A')|\le C\|A-A'\| (\|A\|^2+\|A'\|^2)
$$
uniformly in the two sites. By Hölder, if $K_N^{1/3}\lesssim\varepsilon$, then
$$
\mathbb E_0\big|C_{xy}(A_{[\varepsilon,1]})
                      -C_{xy}(A_{[\delta,1]})\big|
\le C(\delta^2+K_N^{1/3}/\varepsilon).
$$
This controls also the signed expectation difference. It accounts for every term in the intermediate band, including all mixed orders with the hard band; it does not rely on a positive determinant covariance or on independent signs at the two endpoints.

The [actual hot-face bound](x3_running_hot_face_tail_and_curvature_moments_1012.md) gives $K_N\lesssim N^{-6}+\beta^{-21/20}(1+\log\beta)^2$. Taking $\varepsilon=\beta^{-b}$ and $\delta\to0$ with $\delta\ge\varepsilon$ proves vanishing in absolute expectation at the literal displacement for any $b<7/20$. At $b=7/20$, a multiplicative factor growing faster than $(1+\log\beta)^{2/3}$ in the cutoff also suffices. The constant is independent of separation, but establishing an $o(R^{-9})$ relative error at a growing separation requires correspondingly stronger scale choices. The semi-diffuse $G_2$ estimate is separate and is not claimed to improve.

Neither regular $0<\sigma<\varepsilon$ nor the raw mixed neutral exact-zero stratum is bounded by this argument. In particular no fixed physical sign, proof gate or score is inferred.
