# Independent review of chirality-even propagation near the physical lag

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex, independent calculation. I checked the [slice estimate](positive_mass_even_slice.md), input blob `a6330f18b32a40c4aa1d42ba7b9123d34aba4f42`, and its use with the [actual two-history numerator](chiral_numerator_slice.md), input blob `9104a38f09e4589977861be4707fb38eca3c6b9e`. Take $m=1/2592$, $M=\log(1+m)$, $\beta=4/g^2=4\log N/K$ with fixed $K>0$, and $t=N/3$ on the original compatible tori.

**Parity and the point column.** In the full Wilson operator $D_m=A+Q$, the scalar Wilson part $A$ commutes with $\gamma_5$, and $Q$, containing one gamma matrix in each term, anticommutes. Splitting $S=D_m^{-1}$ into its parts $E,O$ even and odd under conjugation by $\gamma_5$ gives $AO+QE=0$. The magnetic source and sink blades are both even. The second bare spin readout tests their product against $\gamma_0$, so the $E$ contribution vanishes by cyclicity. Summing the two reflected *external* spins gives $c_2^B=G_{+,BB}+G_{-,BB}$ with their original signs. Using one fixed source site $x$ after the spatially translation-invariant gauge expectation gives
$$
 c_2^B(t)\le C N^{3/2}\,\mathbb E_\mu\|1_t O1_x\|_{\rm HS}.
$$
The sink row sums the complete slice, and its Hilbert–Schmidt norm grows at most as $N^{3/2}$. The point source retains all twelve spin-color inputs. The same bounded source and sink estimates apply to the bare clover normalizations used in the two-history numerator. [Original spin convention][spin]

**Exact comparison exponents.** Write $H=1+m+W_s$ for the block-diagonal scalar spatial operator, where $W_s$ is the nonnegative spatial Wilson half-Laplacian. Then $A=H-(T_0+T_0^*)/2$ and $\|H^{-1}\|\le(1+m)^{-1}$. In the Neumann series, bound the norm of each ordered temporal path of length $j$ by $2^{-j}(1+m)^{-j-1}$, taking the original real seam and color transports inside the norm. Summing over paths connecting two slices gives their one-dimensional periodic scalar Green function. For $\alpha=\operatorname{arcosh}(1+m)$ and periodic distance $d$ this yields
$$
 \|1_t A^{-1}1_s\|\le
 \frac{e^{-\alpha d}+e^{-\alpha(N-d)}}{(1-e^{-\alpha N})\sinh\alpha},
 \qquad d=d(t,s).
$$
Indeed the infinite-line inverse is $e^{-\alpha|j|}/\sinh\alpha$ by the nearest-neighbor recurrence and its unit jump at zero. Summing its periodic images gives the formula. It attains the scalar decay exponent even at the endpoint $\alpha$. For $D_m$ itself the time-diagonal block has real part at least $1+m$, and the combined temporal hop $P_-T_0+P_+T_0^*$ is unitary. Its block series starts at length $d(s,0)$ and gives $\|1_s S1_x\|\le e^{-M d(s,0)}/m$. Thus each of $E,O$ obeys the same operator bound and its Hilbert–Schmidt version with the extra factor $\sqrt{12}$. In particular the reviewed choices $M-1/N$ and $(M+\alpha)/2$ give valid weaker estimates. [Original time-hop expansion][hop]

Applying $O=-A^{-1}QE$ and shifting the summation index by at most one for $Q$ costs a factor depending only on $m$. Within the ordinary interval $0\le s\le N/2$, multiplying by $e^{Mt}$ gives a left envelope $C_m e^{-(\alpha-M)(t-s)}$ and a right envelope $C_m e^{-(\alpha+M)(s-t)}$ after inserting the full Wilson bound. Outside this interval $d(t,s)\ge N/6-O(1)$, and the triangle inequality $t-d(s,0)\le d(t,s)$ makes this entire tail at most $C_m e^{-(\alpha-M)N/6}$. Inside a retained window the convolution is bounded by a convergent geometric sum times its largest $e^{Ms}\mathbb E_\mu\|1_sE1_x\|_{\rm HS}$. The optimizing integer is chosen after expectation. The original radius follows, since the lower logarithmic cost of the stated Gram floor is $(t-\ell)\log160/\ell+O(\log N)$, whereas the discarded tail there pays at least $2t\log160/\ell$.

**A smaller window from the dominant magnetic diagonal.** For $H_B(j)=e^{Mj}c_2^B(j)/g^2$, the [physical entropy comparison](positive_mass_curl_entropy_review.md) has absolute error $C_m\beta^{-1/12}\log\beta$ relative to the free massive Maxwell–Wilson value on the time window used below. The latter is $b_m j^{-4}(1+o(1))$ with $b_m>0$: the positive-spin magnetic diagonal supplies this leading term, and the negative-spin diagonal is two inverse powers smaller. [Threshold weights][weights]

Fix $\rho>4$. Choose $a\in(0,1)$ small enough that $-4\log(1-a)/a<\rho$. Set
$$
 L=\left\lfloor c_{m,\rho}
              \left(\frac{\beta^{1/12}}{\log\beta}\right)^{1/4}\right\rfloor,
 \qquad L'=\lfloor(1-a)L\rfloor .
$$
For sufficiently small fixed $c_{m,\rho}>0$ the absolute comparison error at $L,L'$ is at most $\epsilon b_m L^{-4}$ for any prescribed sufficiently small fixed $\epsilon>0$. Thus $H_B(L)\ge b_m L^{-4}/2$ and $\log[H_B(L)/H_B(L')]\ge-\rho(L-L')/L$ eventually. The strict inequality in the choice of $a$ absorbs the endpoint errors and rounding. The positive reflected transfer sum makes $\log H_B$ convex. Its secant through $L',L$ yields
$$
 H_B(t)\ge \tfrac12 b_m L^{-4}e^{-\rho(t-L)/L}.
$$
No estimate of the smaller projected Gram eigenvalue is needed for this scalar magnetic correlation.

Define
$$
 b_N=\rho(t-L)/L+\tfrac32\log N+\log(g^{-2})+4\log L+C_m
$$
with a sufficiently large fixed last constant. The two geometric-tail bounds now give a deterministic $r$ satisfying
$$
 t-\left\lceil\frac{b_N}{\alpha-M}\right\rceil
 \le r\le
 t+\left\lceil\frac{b_N}{\alpha+M}\right\rceil,\qquad
 e^{Mr}\mathbb E_\mu\|1_r E1_x\|_{\rm HS}
     \ge c_m N^{-3/2}g^2L^{-4}e^{-\rho(t-L)/L}.
$$
Thus the width is at most $C_{m,K,\rho}\,N\beta^{-1/48}(\log\beta)^{1/4}$, including a possible unit shift from the centered observable. A direct arithmetic check of the full odd equation on the charged six-slice Wilson block passed for both spin seams, as did exact rational scalar Green-matrix multiplication for every period from three through fourteen.

**Actual sign parts.** Choose $u_N=r-1$ so the selected position is the upper centered neighbor. The Hilbert–Schmidt norm of the full slice-source matrix dominates that of its twelve-column restriction. The verified numerator extraction gives its absolute mass in units of $Z_N^2$ at least $e^{-Mr-o(N)}\mathbb E_\mu\|1_r E1_x\|_{\rm HS}$. Its magnetic denominator has rate $e^{-Mr+o(N)}$ throughout $r/N\to1/3$ by the same scalar bound, while the sheet inverse supplies its upper bound. The resulting absolute mass is at least $e^{-2Mr-o(N)}$. The original point-source center stars retain at least $[2\cosh^2(16\beta)]^{-1}$ of the absolute mass in each sign. Their log cost is $O(\log N)$. The upper absolute two-history estimate is $C_mN^3 e^{-2M(u_N-1)}$ in its two positive vacuum units. Therefore both normalized sign masses have logarithmic rate $-2M/3$ per $N$. [Original sign comparison](physical_determinant_face_margin.md)

The convolution alone does not force $r=t$ or $r=t\pm1$. Even on the scalar infinite line, a forcing sequence supported at displacement $w$ contributes $e^{-\alpha w}/\sinh\alpha$ at the origin and has zero value throughout the intervening sites. An exact-time conclusion requires further structure of the Wilson column or of the actual numerator.

[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
[hop]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_parity.md
[weights]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_threshold_weights.md
