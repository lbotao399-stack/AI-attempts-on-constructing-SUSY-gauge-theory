# The leading signed cutoff displacement of the physical-separation Ward zero

Use the original unsplit condition RC on the cubic thermal tori of the [weak-torus theorem](critical_mass_true_rc_weak_tori.md), at time $N/3$, $3\mid N$. There exist positive thresholds $g_N^*\to0$ such that for every $0<g_N\le g_N^*$ its simple interacting zero $m_{*,N}$ obeys

$$
 \lim_{N\to\infty}N^4 m_{*,N}
 =-\frac{1}{8C_2(1/3,0)}
 \sum_{\substack{k\in\mathbb Z^3\setminus\{0\}\\\mathrm{spatial\ Fourier\ modes}}}
 \left(|2\pi k|^4+\sum_{\substack{i=1,2,3\\\mathrm{spatial\ axes}}}(2\pi k_i)^4\right)C_{2,k}(1/3,0)<0 .                                      \tag{1}
$$

Here $C_2$ is the original reflected mass projection in the continuum weak-torus contraction of that theorem. Its summand $C_{2,k}$ is the contraction of a photon of spatial momentum $2\pi k$ against a gluino of opposite momentum, with the same spin, color and Fourier normalization. The signed numerator on the right is absolutely convergent. The thresholds in (1) may be smaller than the thresholds required for its simple-zero theorem.

**Scalar Wilson residue.** At zero bare mass the centered spatial momentum is $p=2\pi k/N$. In the source notation $w=\sum_{i\;\mathrm{spatial\ axes}}(1-\cos p_i)$, $s^2=\sum_{i\;\mathrm{spatial\ axes}}\sin^2p_i$, $a=1+w$ and $2a\cosh E_F=1+a^2+s^2$. The spin-scalar part of the exact Wilson propagator at temporal momentum $p_0$ is

$$
 \frac{a-\cos p_0}{2a(\cosh E_F-\cos p_0)}
 =\frac1{2a}+
 \frac{w^2+\sum_{i\;\mathrm{spatial\ axes}}(1-\cos p_i)^2}{2a^2}
 \frac1{2(\cosh E_F-\cos p_0)} .                                   \tag{2}
$$

Indeed $2a(a-\cosh E_F)=a^2-1-s^2=w^2+\sum_i(1-\cos p_i)^2$. The first term has only the time contact and vanishes in every separated RC contraction at $N/3$ and its two neighbors. The second term vanishes identically at $k=0$. For fixed $k\ne0$, $N^4$ times its numerator factor, including $1/(2a^2)$, tends to $(|2\pi k|^4+\sum_i(2\pi k_i)^4)/8$. The temporal Fourier coefficient of its last factor divided by $N$ tends to the continuum scalar antiperiodic Green function at momentum $2\pi k$. This is the same scalar Green function as the derivative of the spin-scalar part of the continuum gluino propagator with respect to $\sigma=Nm$ at $\sigma=0$. The spin-vector part of that continuum propagator is even in $\sigma$ and has zero first derivative there.

Write $s_i^0,\tau_i^0,c_i^0$ for the original finite-$N$ weak limits of the two projected Ward columns, divided by $g^2$ as in the linked theorem. Clifford parity leaves only the scalar propagator in $c_1^0,s_2^0,\tau_2^0$. Indeed each source blade and $\gamma_0$ spin projection acquire the signs of their Clifford degree under conjugation by $\gamma_5$, while each temporal current matrix has odd degree. The time difference acts on the whole product. For each fixed $k\ne0$, multiplying those three columns by an extra $N^3$ beyond their respective physical rescalings thus replaces their continuum propagator by its first mass derivative times the quartic factor in (1). This replacement commutes with the spatial sum. In fact $0\le1-\cos p_i\le p_i^2/2$ bounds the numerator factor of (2) uniformly by $C|2\pi k|^4/N^4$. The scalar time coefficient is bounded by $CN e^{-c|k|}/|k|$ at these time separations, and each scaled time difference costs at most a fixed polynomial in $1+|k|$. Multiplying the source's already summable Maxwell image bounds by this additional fixed polynomial preserves absolute convergence. At $k=0$ the contact is the only scalar term even in finite volume.

The separated continuum Ward identity holds for each spatial momentum contribution. Maxwell's divergence and Bianchi equations hold at that momentum away from the temporal contact. The spatial derivative of the product vanishes since its two spatial momenta sum to zero. The massive Dirac equation then gives $S_{2,k}(1/3,\sigma)=-\sigma C_{2,k}(1/3,\sigma)$ in the notation of the linked theorem. Consequently the sum in (1), including its factor $1/8$, is exactly $-\lim N^8s_2^0(0)$. It is strictly positive. For each pair of opposite nonzero momenta the reflected free oscillator sum in $C_2$ has nonnegative squared transition amplitudes, also after selecting that pair: the two source summands are temporal adjoints after interchanging the two momenta. Distinct photon momentum sectors have zero cross contractions except these adjoint partners. The transverse photon at $2\pi e_3$ and its opposing gluino have nonzero amplitude by the explicit Clifford test in the linked determinant proof. Their positive contribution has a strictly positive quartic weight. The zero spatial momentum contributes only to the unweighted denominator.

The same scalar estimate yields $N^7c_1^0(0)=O(1)$ and $N^8\tau_2^0(0)=O(1)$. The ordinary massless Ward limit gives $N^5s_1^0(0)\to0$, $N^4c_2^0(0)\to C_2>0$ and $N^5\tau_1^0(0)\to \partial_\theta C_2/2<0$. In the original RC quotient

$$
 \mathfrak m_N^0(0)=
 \frac{s_2^0\tau_1^0-s_1^0\tau_2^0}{c_1^0\tau_2^0-c_2^0\tau_1^0},
$$

the second numerator product is $o(N^{-13})$. The denominator times $N^9$ tends to $-C_2\partial_\theta C_2/2>0$. Hence $N^4\mathfrak m_N^0(0)$ tends to the positive weighted sum divided by $C_2$. At each fixed $N$ reduce $g_N^*$ until the true signed columns divided by $g^2$ differ from the weak columns by at most $N^{-4}$ **after** the respective $N^4,N^5$ rescalings, uniformly on the bare interval from the linked theorem. Fixed-$N$ convergence permits this choice. It gives the identical limit for $N^4\mathfrak m_N(0)$. On the interval between zero and the simple signed root the true mass derivative tends uniformly to one, so the mean value theorem yields precisely (1). The diagonal coupling choice establishes this cutoff coefficient on sufficiently weak tori. The logarithmic physical coupling requires a separate mass estimate.

**Necessary coupling scale for the weak column.** On the compatible regular mesobox refinements at $m=0$ let $L_N(g)=N^4c_{2,N}(0;g)/g^2$. Its positive continuous value at $g=0$ is the fixed-torus weak limit, tending to $C_2=C_2(1/3,0)>0$. For $g>0$ continuity follows from compact finite-volume integration and the positive thermal partition. For every fixed $K>0$, the [subpole Ward-sheet bound](critical_mass_subpole_ward_sheet.md) gives $N^5c_{2,N}(0;g)\to0$ at $g^2=K/\log N$. Hence $L_N(\sqrt{K/\log N})\to0$. Any thresholds on these periods guaranteeing $L_N(g_N)\to C_2$ for every $0<g_N\le g_N^*$ must obey $(g_N^*)^2\log N\to0$. Indeed, otherwise a fixed positive $K$ fits under the thresholds along an infinite subsequence, contradicting the two displayed limits. Moreover, for every fixed $0<u<C_2$ let $g_N(u)$ be the first positive solution of $L_N(g)=u$. For large $N$ such a solution exists by continuity between zero and $\sqrt{1/\log N}$. The same bracket with each fixed $K>0$ gives $\limsup_N g_N(u)^2\log N\le K$, hence $g_N(u)^2\log N\to0$. This is a crossing of the original signed mass-column amplitude at zero bare mass. The zero of the Ward mass estimator itself is the distinct condition in (1).
