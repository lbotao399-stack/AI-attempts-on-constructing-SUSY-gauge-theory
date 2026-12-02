# Finite variance for the two signed Ward determinants at negative mass

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14, [Issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107), input [1f5ec371](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/1f5ec3714c84b8b4b4f7eb52bc04a9437697d02e). We use the ordered insertions in the November [QCD Schur marginal](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78) and the vacuum normalization of the [chiral marked comparison](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L50-L77). On the original thermal lattice of period $N$, $3\mid N$, $N\ge36$, $\beta=4\log N$, let $p$ be the oriented charge-normalized Pfaffian and $p_R$ an undivided physical source reading. Its original signed expectation is $\int p_R e^{-\beta E}dU/Z_m$, where $E$ is the Wilson plaquette energy, $dU$ product fundamental Haar probability and $Z_m=\int p e^{-\beta E}dU>0$. The physical absolute law has density $|p|e^{-\beta E}/Z_{\rm abs}$.

At the three full Ward clocks $t,t\pm1$, $t=N/3$, the vacuum-divided determinant estimator has [two divergent one-sided second moments](physical_clock_center_low_pairs.md). The following change of estimator preserves the integral of each ordered column. Take a deterministic bound $|p_R|\le M H_a$, with $H_a$ the product of $\max(a,\sigma_j)$ over physical singular pairs. For two complete clover rows the [separated-source estimate (2)](physical_clipped_source_locality.md), including all centered differences and origin averages, allows
$$
 M=C a^{-1}\exp[-\theta\log(1+a/128)(t-1)],\qquad
 \theta=\log(5/4)/\log(5/2).
$$
The bounds below also apply to other bounded source families with their own $M$. Every proposed field uses its own clovers and signed cofactor.

## Independent one-link Wilson conditional laws

Use the rectangles, exact mark event $\mathcal E_S$ for a subset $S$, and smaller boxes of [the sparse Neumann repair](angular_physical_inverse_moments.md). Write $v$ for the sum of the volumes of rectangles in $S$. In each smaller box use the two squares based at the root $x$ in planes $(+1,+2)$ and $(-1,+3)$. Vary only the positive direction-2 edge based at $x+e_1$ and the positive direction-3 edge based at $x-e_1$, where $e_i$ is a spatial lattice step. With the other sides fixed, each holonomy is a fixed left and right translate of its selected link. Thus the two original orthogonal half-turns can be imposed for every exterior. The loop telescope and the scalar Neumann estimate give the same gap as in the cited repair. For large $N$ the small-box side lengths diverge. Choose roots at distance at least three from each face. Edges from different boxes then cannot belong to one plaquette. Within a box the selected edges have different first coordinates and different directions, so no plaquette contains both. The $r\le C v/\beta$ selected fundamental links therefore have a product pure-Wilson conditional probability, denoted by $Q$. Each marginal is Haar tilted by the exponential of the six incident plaquette half-traces. This holds with arbitrary fundamental lifts and with the original spin seam.

For a separate repair valid at the fixed endpoint $m=-1/2592$, tile the full torus by disjoint $3^4$ cells. Use the same pair of edges at every center, $r=2N^4/81$. Distinct parallel selected edges have starts differing by multiples of three. The two perpendicular families have different first coordinates modulo three, including across the periodic seam. The heat baths still factor. If $E_{\rm cell}(\psi)$ is half the sum of the squared internal covariant differences, the two orthogonal holonomies have summed squared discrepancy at least $4|\psi(x)|^2$ at their common root. The loops have disjoint edges and each telescope costs at most eight times its edge energy. Hence $|\psi(x)|\le\sqrt{2E_{\rm cell}(\psi)}$. All sites lie at distance at most four from the center, so each transported norm is at most $3\sqrt{2E_{\rm cell}(\psi)}$. Summing the 81 squared norms gives the global covariant Neumann half-Laplacian floor $1/1458$. The real part of the repaired Wilson operator has floor
$$
 1/1458-1/2592=7/23328>0 .
$$
Positive orientation follows by continuing the mass upwards on this same field. Take $0<a\le7/23328$ for this repair. It also covers the entire bare cap with the same floor.

## Symmetrizing a physical draw with pure heat baths

On the angular strip $-b/\beta\le m\le1/2592$ inside the bare cap, $0<b<77/100$, take $a=\max(c_b/\beta,m)$ from [the angular normalization](all_period_clipped_normalization.md). Draw an original absolute-law field. First fix $S$. If another rectangle is marked, the term is zero for every selection of the $r$ internal links. Otherwise let $p_{\rm ref}>0$ be the Pfaffian after their two-holonomy repair. The [rank and angular inverse estimates](angular_physical_inverse_moments.md) give, on every such exterior and for fixed $0<z<1/4$,
$$
 H_a\le (9/a)^{12r}p_{\rm ref},\qquad
 \mathbb E_Q (p_{\rm ref}/|p|)^z\le (C_z(2+\beta))^{C_zr},\qquad
 \mathbb E_Q|p|\ge p_{\rm ref}(C_z(2+\beta))^{-C_zr}.
$$
The last bound is Jensen's inequality for the negative power. The first uses a rank change of at most 24 per link and paired singular multiplicity. The middle estimate uses normalized Wilson density relative to Haar, followed by the one-link degree-two angular estimate at the exterior-dependent reference. The same statements hold on the entire fixed-endpoint tiling, without any angular mark condition.

Keep the original physical list of links. Draw $K-1$ independent lists from $Q$ conditional on that exterior, and randomly permute the $K$ lists. Denote the resulting full fields by $U_i$. Relative to $Q^K$, their joint density is
$$
 \frac{K^{-1}\sum_{i\;\mathrm{candidates}} |p(U_i)|}{\mathbb E_Q |p|}.
$$
Indeed the physical list has density $|p|/\mathbb E_Q|p|$, and its new position is uniform. Use the observable
$$
 Y_S=
 \frac{\sum_{i\;\mathrm{candidates}}p_R(U_i)\mathbf1_{\mathcal E_S}(U_i)}
      {\sum_{i\;\mathrm{candidates}}|p(U_i)|}.
 \tag{1}
$$
Its denominator is positive almost surely. Integration cancels it against the joint density exactly. After restoring the exterior law, the mean is $Z_{\rm abs}^{-1}\int p_R\mathbf1_{\mathcal E_S}e^{-\beta E}dU$. For $S=\varnothing$ use $p_R\mathbf1_{\mathcal E_\varnothing}/|p|$ on the original draw. Its magnitude is at most $M$ because $|p|=H_a$ on that event.

For $q>1$ with $(q-1)/K<1/4$, integrating the $q$th power of (1) leaves the negative power $1-q$ of the arithmetic mean of the $K$ absolute Pfaffians. The geometric mean bound and independence under $Q^K$ give
$$
 \mathbb E(|Y_S|^q\mid\mathrm{exterior})
 \le \frac{[M(9/a)^{12r}p_{\rm ref}]^q}{\mathbb E_Q |p|}
       \left(\mathbb E_Q |p|^{-(q-1)/K}\right)^K
 \le M^q\exp[C_qr\log(2+\beta)] .
 \tag{2}
$$
Here $K$ is fixed and $C_q$ may also depend on $K,b$ or the fixed positive clip. The joint-density cancellation with an absolute value gives
$$
 \mathbb E|Y_S|\le M\,(Z_{\rm clip}/Z_{\rm abs})\,
                \nu_{\rm clip}(\mathcal E_S)\le C_b M e^{-c_bv}
$$
on the angular strip for nonempty $S$, by the [exact-set estimate](angular_physical_inverse_moments.md). Already $K=5$ permits $q=21/10$ since $(q-1)/5=11/50$. Interpolating the first and $q$th moments with weights $1/11$ and $10/11$ gives $\mathbb E|Y_S|^2\le C M^2e^{-c v}$ at all sufficiently large admitted periods. For $K=9$ one can take $q=3$, since $2/9<1/4$.

Choose the rectangles independently with inclusion probability $e^{-\eta|B|}/(1+e^{-\eta|B|})$, for $0<\eta<c$. This gives $\pi(S)=e^{-\eta v}/\prod_B(1+e^{-\eta|B|})$. Return $Y_S/\pi(S)$ with this choice independent of the initial field. Summing its mean gives the full original source in $Z_{\rm abs}$ units. Its second moment is bounded by
$$
 \frac{M^2}{\pi(\varnothing)}
   +\sum_{S\ne\varnothing\;\mathrm{rectangle\ sets}}
                  \frac{C M^2 e^{-c v}}{\pi(S)}
 \le M^2(1+C e^{-c'\beta^2}).
 \tag{3}
$$
Each product correction is bounded using $|B|\ge c_b\beta^2$ and at most $N^4=e^\beta$ rectangles. The expected number of extra one-link heat-bath draws is at most $(K-1)\sum_{B\;\mathrm{rectangles}} C |B|e^{-\eta|B|}/\beta\le C e^{-c'\beta^2}$. This counts local refreshes. Drawing the initial independent absolute field, finding marks and computing Pfaffians have separate costs. At the fixed endpoint instead use (1) on the whole $3^4$ tiling with indicator identically one. Equation (2) gives finite second moments bounded by $M^2\exp[C N^4\log(2+\beta)]$ on each admitted cutoff.

For two independent histories multiply their corresponding row estimators and take the original determinant difference. Its expectation is precisely $P/Z_{\rm abs}^2$ or $\widehat\delta/Z_{\rm abs}^2$ in the [original column order](regular_reference_ward_moments.md). By independence and the triangle inequality in $L^2$, (3) bounds either determinant's second moment by $C_b a^{-4}\exp[-4\theta\log(1+a/128)(t-1)]$. Replica symmetrization also obeys this bound. The calculation applies to the oriented low-pair part upon adding $C\Lambda^{-1}e^{-2J\Lambda/9}$ to the row envelope, from the [discarded physical high row](physical_clock_signed_low_overlap.md). The sharp spectral projection itself requires no spatial locality hypothesis here.

[Exact finite replay](check_physical_ward_sampling.py). The [signed normalization](physical_ward_stopping.md) gives a separate estimator in $Z_m$ units. The sign of the unrestricted mean $P$ at $m=-1/2592$ remains open. Distinct OpenAI Codex AI reviewer `transfer_review` independently checked the sparse conditional reference, rarity interpolation and fixed-endpoint cell floor.
