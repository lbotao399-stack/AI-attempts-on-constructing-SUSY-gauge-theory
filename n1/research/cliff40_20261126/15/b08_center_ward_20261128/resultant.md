# Mass degree at fixed order of the original gauge action

Human operator Li Botao. Calculation by OpenAI Codex, scope_review, for Issue 149 on November 28, 2026, Los Angeles. The source [Ward insertions and Wilson matrix](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6e6b8a885167a7d4005d531344b4b8f713c34380/n1/research/cliff40_20261126/15/b08_actual_signal_20261128/source_norm/sources/current_and_ward.md) and [highest-degree calibration](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/6e6b8a885167a7d4005d531344b4b8f713c34380/n1/research/cliff40_20261126/15/b08_numerator_conditioning/mass/full_ward_numerator_calibration.md) are fixed at the scientific input.

Fix any term of a direct raw readout with fermion insertions at times $0,u$, where $u=t,t-1,t+1$ and $t=N/3$, $3\mid N$, $N\ge36$. Two variables come from the sources, so Grassmann saturation requires $6N^4-1$ bilinears. After selecting the bare power $m^d$, at most $6N^4-1-d$ bilinears can be hops. Spatial hops and diagonal terms $4$ also consume bilinear slots.

On each temporal cut, count all fermion hops in either orientation with multiplicity. The two adjacent counts at each slice have equal parity except at the two source slices. Indeed its total $12N^3$ site-spin-color variables are even in number, each spatial hop or on-site term contributes two, and each insertion contributes one. One of the two temporal arcs therefore has odd hopping count on every cut. Both arc lengths are at least $u$.

In the quadratic coefficient of the action with its known scalar removed, the only non-hopping factors involving temporal links are the two individually dressed clover leaves. Each temporal cut meets at most one. If an odd cut had a single hop, in the absence of a temporal leaf the Haar integral on the hopping link would contain just one adjoint entry and vanish. If there is such a leaf, its two temporal links are distinct. Select one different from the hopping link. All other factors are fixed when integrating this link. The plaquette holonomy is Haar under left and right multiplication and inversion, and its integrand is proportional to its trace times its skew part. Its integral vanishes by inversion invariance. Thus each odd cut has at least three hops, giving

$$
 \deg_m [\beta^2]\widehat\Phi_u\le 6N^4-1-3u.
$$

The quadratic coefficient is the same before and after removing the scalar since the constant and linear coefficients of the readout vanish.

At action order $k$ there is also a degree constraint on every unmarked cut. Suppose the cut has precisely one hop. Fix all spatial links. The temporal variables on this cut are independent Haar matrices indexed by spatial sites. A spatial edge joins the two temporal matrices occurring in its temporal plaquette. The action factors on this edge are powers of the same normalized scalar trace. If the graph of distinct such edges is a forest, integrate leaves successively, keeping the hopping site as root of its component. For each leaf not at the root, the one edge factor's integral is a Haar trace moment, independent of its parent matrix. This leaves a single adjoint entry at the root, with zero integral. A surviving unmarked singleton-hop cut therefore uses a cycle. The spatial graph has girth four, so this takes at least four distinct action faces on that cut. Each temporal action face belongs to just one cut.

The original generic mass degrees are $12N^4-2t$ for $P$ and $12N^4-2t-1$ for $\widehat\delta$. At $j$ powers below the respective highest degree, consider a monomial on the two independent histories. Their combined hopping counts are at most $2t-2+j$ and $2t-1+j$, respectively. Their combined odd arcs contain at least $2t-2$ and $2t-1$ cuts. Hence at most $\lfloor j/2\rfloor$ odd cuts carry three or more hops. Discarding all four possible marked cuts, at least $2t-6-\lfloor j/2\rfloor$ unmarked cuts carry one hop each. This proves early coefficient vanishing whenever $k<4(2t-6-\lfloor j/2\rfloor)$.

At fixed $N$, form the two analytic mass polynomials obtained after removing $\beta^4e^{-12N^4\beta}$ from $P$ and $\widehat\delta$ by analytic continuation. At generic-degree offset $j$, both coefficients are divisible by

$$
 \beta^{\max(0,8t-28-4\lfloor j/2\rfloor)}.
$$

Form the Sylvester matrix at the given generic degrees, with rows ordered by descending mass power. Its row of index $j$ starts at index 0 for the highest power and uses only coefficient offsets at most $j$. Every entry in that row is divisible by the same displayed power. Factoring all these row powers shows divisibility of the generic-degree resultant by

$$
 \beta^{4(2t-7)(2t-6)}.
$$

Indeed the indices $j=2r,2r+1$ contribute twice $4(2t-7-r)$ for $0\le r<2t-7$. At $N=36$ the exponent is $1224$. This includes the possibility that the resultant vanishes identically. The result constrains the zero-action expansion for the actual complete polynomials. Exclusion of common real roots on the prescribed mass cap remains open.
