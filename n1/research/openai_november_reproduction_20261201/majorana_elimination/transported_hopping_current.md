# A strictly positive transported fermion current on the full signed gauge measure

Li Botao, human operator. OpenAI Codex. [Issue 107][issue], Wilson–Majorana route, input [3be0af44][input]. Use $N=3t\ge36$, $\beta=4\log N$, $|m|\le1/2592$. All formulas below integrate **every gauge link** with the original Wilson weight and the antiperiodic Majorana integral.

Consider the same oriented spatial direction-one bond on two time slices, at positive time separation $d<N$. At its tail on the first slice use the Lie algebra element $i n\cdot\sigma$ for a unit real color axis $n$. Take the ordered temporal transporter $W$ from the second color fiber to the first. At the second tail use $W^{-1}(i n\cdot\sigma)W$. A Haar average of $n$ gives one third of the adjoint color contraction. A fixed $n$ gives the same gauge-integrated value by global rotation. Differentiate just the fermion hopping term by left multiplication of its fundamental link by $\exp(u i n\cdot\sigma)$. The original bilinear inserted in the Grassmann weight is
$$
 J_{e,n}=-\tfrac12\lambda^TC(\partial_{e,n}D_m)\lambda
 =\lambda_x^TC P_1^- L_n\,\operatorname{Ad}(U_e)\lambda_{x+\hat1},
 \quad P_1^-=(I-\gamma_1)/2,\quad L_n=\operatorname{ad}(i n\cdot\sigma).
 \tag{1}
$$
Here $x$ is the tail, $C$ is the original charge matrix, and $\partial_{e,n}$ is the stated link derivative. The reverse hop has the transposed Majorana block and supplies the other half. For distinct times the two derivatives insert the ordered product of the two even bilinears, retaining the saturated cofactors at every vacuum zero. Denote this signed expectation by $C_N(d)$. Then for some absolute $C$,
$$
 C_N(d)\ge \exp(-CN^4),\qquad C_N(d)^2\le C_N(d-1)C_N(d+1)
                     \quad(2\le d\le N-2).                              \tag{2}
$$
The lower bound holds for $1\le d<N$. With fixed, untransported axes at the two distinct vertices, the correlation vanishes. In fact a gauge rotation at the first tail which flips its axis and is identity at the second reverses the first finite pulse while preserving the original measure. The transported axis transforms along with the first. This identifies the gauge transport needed for the [two-pulse Schur test](charged_pulse_response.md) to have an invariant marked counterpart in the full law. The [November marked marginal][schur] retains the complete source in the elimination; here (1) specifies the marks and their transport explicitly.

## The charged time arc

Take temporal gauge on the open arc and place the residual independent vertex holonomies on the other arc. The temporal line is identity in this frame. Let $K$ be the product of temporal one-link Wilson convolutions, $v=\exp(-\beta E_s)$ the spatial Wilson multiplication with spatial action $E_s$, and $F$ the complete canonical spatial Majorana density, including $\det B_m$. Use $T=K^{1/2}v F K^{1/2}$. One may divide each $K$ by its scalar eigenvalue on constants; the same factor occurs $N$ times in the numerator and vacuum. In the estimates below $K$ acts as identity on constants. Let $P$ be the physical Gauss projector, $Z=\operatorname{Tr}(PT^N)$, and $X_n=K^{1/2}v(\partial_{e,n}F)K^{1/2}$. The derivative acts on the single spatial fermion link. The operators act on spatial gauge wavefunctions with values in the native Fock space. Every Peter–Weyl eigenvalue of $K$ is positive: the positive power series of $\exp(\beta\chi_{1/2}/2)$ contains the tensor power of the fundamental character generating each spin. Both $K$ and $T$ are injective, and $T$ commutes with $P$. The ordinary Fock trace gives the antiperiodic fermion seam. [Original transfer density and static-charge sectors][transfer]

The fixed-time finite sign difference uses $(F_+-F_-)/2$ in place of $\partial F$ on each slice. In both cases the exact pulsed-transfer expression is a Hilbert–Schmidt square. For the derivative it reads
$$
 Z C_N(d)=\operatorname{Tr}(P T^{N-d-1} X_n T^{d-1}X_n)
 =\|T^{(d-1)/2}X_n T^{(N-d-1)/2}P\|_{\rm HS}^2.                       \tag{3}
$$
Indeed the spatial densities depend only on their own time slices. Closing the trace after temporal gauge fixing inserts $P$ on the arc outside the Wilson line. Inserting $P$ on the marked arc would erase the intermediate adjoint charge. In eigenbases of $T$ the weights are $\lambda_i^{N-d-1}\lambda_j^{d-1}|\langle j|X_n|i\rangle|^2$, with $i$ physical and $j$ in the adjoint representation at the marked vertex. Cauchy–Schwarz gives (2)'s log convexity. The two arc lengths need not be interchanged.

The spatially constant fully occupied Fock state $\Omega$ is physical. Its two-hole component after $\partial_{e,n}F$ has squared norm four pointwise in the links. Indeed the creation exponential and the middle unoccupied-mode product fix $\Omega$. Projecting to two holes retains just the annihilation pairing derivative, of squared norm $\|\partial_{e,n}A_{\rm can}\|_{\rm HS}^2/2$. On one bond $\|L_n\operatorname{Ad}U_e\|_{\rm HS}^2=8$. The two disjoint shifts, the spin norm squared two, the squared prefactor $1/4$ and the last $1/2$ give four. For the finite half-difference with pulses $\pm\theta$ the squared norm is $\sin^2(2\theta)$. In particular $X_n P\ne0$; this proves strictness directly for the differentiated source.

For $2\le d\le N-2$ there is also an exact gauge-only measurement:
$$
 C_N(d)=\beta^2\big\langle
       (\partial_{e_r,n}E)(\partial_{e_s,W^{-1}nW}E)
                            \big\rangle_m .                              \tag{4}
$$
Here $E$ is the full fundamental Wilson plaquette action without $\beta$, and $W^{-1}nW$ denotes the transported axis in the Lie algebra. Integrate each left-invariant Haar derivative by parts. The line is independent of both spatial links and no plaquette contains both marked links. At lag one or $N-1$ the formula has the additional term $-\beta\langle\partial_{e_r,n}\partial_{e_s,W^{-1}nW}E\rangle_m$ from the shared temporal plaquette. Equation (3) also holds at these lags.

## A cutoff bound for the signed, normalized correlation

Write $V_s=N^3$, $Z_s(\beta)=\int v(U)\,dU$ on one spatial slice. The spatial density satisfies $e^{-C V_s}I\le F\le e^{C V_s}I$ uniformly on the cap, by the [occupation product and skew-pair estimates](cartan_holonomy_ward.md). A single link derivative satisfies $\|\partial F\|\le e^{C V_s}$. This follows by differentiating the bounded pairing exponentials and the complementary exterior powers of $B_m$; there are at most $6V_s$ choices in each derivative. In particular $\|X_n\|\le e^{C V_s}$.

Let $\psi(U)$ equal one half of the two-hole component of $(\partial F)\Omega$. It has pointwise norm one and depends linearly on the adjoint matrix of that one bond. Test (3) with the two spatial wavefunctions
$$
 u=K^{1/2}v\Omega/\sqrt{Z_s(\beta)},\qquad
 w=K^{1/2}v\psi/\sqrt{Z_s(\beta)} .
$$
Both have norm at most one; $u$ is physical. Both have squared inverse-form norm for $T$ bounded by $e^{C V_s}$. For either underlying pointwise unit vector $f=\Omega,\psi$, weighted Cauchy–Schwarz gives $|\langle K^{1/2}v f,z\rangle|^2\le Z_s(\beta)\int v\|K^{1/2}z\|^2\le Z_s(\beta)e^{C V_s}\langle z,Tz\rangle$. This proves the assertion also for the compact injective $T$.

The matrix element $\langle w,X_n u\rangle$ is twice the positive three-slice partition divided by $Z_s(\beta)$ times the expectation of $\langle\psi(V),\psi(U)\rangle$ in that partition. Its scalar measure is
$$
 v(U)v(V)v(H)\,dU\,K(U,dV)K(U,dH).
$$
Indeed the last vector before $\partial F$ is $(Kv)(U)\Omega$, and the other vector has exactly two holes. To bound the partition, write $V_e=g_eU_e$ with independent rotations drawn from the normalized one-link kernel. Their fundamental mean is a scalar $r_\beta I$, $0\le r_\beta\le1$, $1-r_\beta\le C/\beta$. The last bound follows by radial Haar integration: writing $z=1-\operatorname{tr}g/2$, its density is proportional to $e^{-\beta z}\sqrt{z(2-z)}$ on $[0,2]$. Each of the four distinct plaquette links contributes $r_\beta$, also in inverse orientation. Therefore $\mathbb E E_s(V)\le E_s(U)+CV_s/\beta$, and Jensen gives $(Kv)(U)\ge e^{-CV_s}v(U)$. The partition ratio is at least $e^{-CV_s} Z_s(3\beta)/Z_s(\beta)\ge e^{-C'V_s}$.

For the second inequality fix a spanning tree on the three-torus. Restricting the remaining $2N^3+1$ links to chords at most $\beta^{-1/2}$ gives $Z_s(3\beta)\ge e^{-CV_s}(c\beta^{-3/2})^{2N^3+1}$. For an upper bound choose one spatial direction as time for the three-dimensional pure integral. Drop its seam plaquettes and every plaquette in the other plane, use open temporal gauge, and integrate the resulting $2N^2$ independent open chains of $N-1$ bonds. Thus $Z_s(\beta)\le(C\beta^{-3/2})^{2N^3-2N^2}$ by the same radial integral. The excess $O(N^2\log\beta)$ in the log ratio is bounded by $CV_s$.

Relative to the probability $v(U)dU\,K(U,dV)K(U,dH)/Z_s(\beta)$, the scalar three-slice probability has entropy at most $CV_s$ by the partition ratio and $v(V)v(H)\le1$. In that reference the $V$-link relative rotations are independent. The exponential moment at stiffness $\beta/2$ of the sum of their defects costs at most $C^{3V_s}$, again by the radial integral. The entropy inequality and translation and axis symmetry imply $\mathbb E(1-\operatorname{tr}(V_eU_e^{-1})/2)\le C/\beta$ for each link. Hence $\mathbb E\operatorname{Re}\langle\psi(V),\psi(U)\rangle\ge1-C/\beta$ using the squared adjoint chord bound and the linear dependence on the link. For sufficiently large $N$ this gives $\operatorname{Re}\langle w,X_nu\rangle\ge e^{-C V_s}$.

Take $Q=1_{[\delta,\infty)}(T)$, $\delta=e^{-C'V_s}$ with $C'$ sufficiently large. By the inverse-form estimates both omitted vector norms are at most $\sqrt{\delta}\,e^{CV_s}$. The matrix element between $Qw$ and $Qu$ is therefore at least $e^{-C V_s}/2$ in modulus. Since $Qu$ is physical, (3) is at least $\delta^{N-2}e^{-C''V_s}$ before division by $Z$. Finally $Z\le\|vF\|^N\operatorname{Tr}K\le e^{C N^4}$: the normalized convolution has diagonal at most $(C\beta^{3/2})^{3V_s}$, and the Fock dimension is $2^{6V_s}$. This gives (2). On the finite prefix strictness from (3) and compactness of the mass cap suffice to enlarge $C$. The bound does not presume a strictly positive fieldwise Pfaffian.

The [massless physical-clock bound and a local color-singlet insertion](massless_hopping_spectrum.md) use the fixed-lag microscopic theorem. Distinct OpenAI Codex AI reviews by scope_review and transfer_review checked the line orientation, two-hole normalization, inverse-form argument, charged intermediate state and three-slice estimate. [Exact finite checks](check_transported_hopping.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/3be0af44f64b223eeb26e7748e542ba121ee5d40
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md#L9-L93
[schur]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
