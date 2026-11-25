# A nonzero Wilson valence crossing at each prescribed strict-subpole sea mass

For Li Botao, OpenAI Codex. Fix $0<\delta\le1$, $0<r<\pi/2$ with $84\sin r<\delta$, and $0<K<1-\cos r$. On the [compatible cubic refinements](critical_mass_subpole_signed_chessboard.md) use $V=N^4$ and $\beta=4\log N/K$. Fix independently $0<b_{\rm sea},b_{\rm val}<b_{\rm pole}$. For all large $N$ there is one gauge event $\mathcal G_N$, independent of the real sea mass $-b_{\rm sea}/\beta\le m\le0$ and its sixteen real seams, with the following two properties.

1. On every field in $\mathcal G_N$ there is a real $w_*(U)\in(-\delta,-b_{\rm val}/\beta)$ and a unitary spin twist $z_*(U)\in U(1)^4$ such that $D_{w_*,z_*}$ has an exact zero. At this same $w_*$, $s_{\min}(D_{w_*,z})\le4\pi/N$ simultaneously for **every** unitary twist $z$. Here $D_{w,z}$ is the original Wilson operator with scalar valence mass $w$ and spin twist $z$.
2. Write $F_k(m,s;U)$ for the undivided $2k$-row comass of the original sea at seam $s$, and $Z_{m,s}>0$ for its oriented vacuum. There are constants $c,c',C>0$ uniform in $m,s,N$ such that
$$
 \frac{1}{Z_{m,s}}
 \int_{\mathcal G_N^c}e^{-\beta E}
          \max_{0\le k\le6V}(c/\beta)^k F_k(m,s;U)\,dU
 \le C\left[V\beta^{3/2} e^{-(\beta-1)(1-\cos r)}
                                +e^{-c'\beta^2}\right].                 \tag{1}
$$
Here $E$ is the sum of all fundamental plaquette defects. The right side tends to zero. Restricting the original signed hierarchy to $\mathcal G_N$ and dividing it by its own restricted vacuum changes the integrated maximum of the weighted error comasses by at most a fixed multiple of (1).

**Plaquette and energy bounds.** For all-antiperiodic fermions let the real oriented gauge measure have its own signed normalization. Every axis may be rotated to time with the same four real seam signs. Spatial Wilson shifts in the resulting transfer still have norm one and the real complementary occupation block remains positive at the prescribed masses. Thus the [temporal-plaquette estimate (3)–(4)](temporal_plaquette_transfer.md) gives at every face $P$, for $q_P=\operatorname{tr}_{\mathbf2}U_P/2$ and $0\le u<\beta$,
$$
 \left|\left\langle e^{u(1-q_P)}\right\rangle_{m,{\rm A}}\right|
                       \le [\beta/(\beta-u)]^{3/2}.
$$
Indeed its modified electric convolution is independent of the other three seam signs. On the common unmarked set of [the signed half-plane bound](critical_mass_signed_half_plane.md), the original Pfaffian $P_{m,s}$ equals the positive lifted density $L_s$ at its corresponding seam and $(c/\beta)^kF_k\le P_{m,s}$ at every degree, reducing $c$ if needed. The full exceptional integral of both the positive lift and the weighted original maximum is at most $Ce^{-c'\beta^2}Z_{m,s}$ at each real seam by the same marked-box proof. On every field the positive lifts at two seams have ratio $1+O(N^3\beta e^{-cN/\beta})$ by [the gapped comparison](critical_mass_gapped_comparison_seams.md), also with the enlarged half-plane mark, which includes the original zero-shift mark. After division by their respective partitions, each of the positive lifted probabilities is consequently within $Ce^{-c'\beta^2}$ in total variation of the all-antiperiodic oriented measure.

The positive lifted exponential moment at $u=\beta-1$ is therefore bounded by $\beta^{3/2}+Ce^{2\beta-c'\beta^2}$. Markov's inequality and the union over $6V$ faces give an upper bound $CV\beta^{3/2}e^{-(\beta-1)(1-\cos r)}+Ce^{-c''\beta^2}$ for failure of the hard fundamental condition $q_P>\cos r$ everywhere. Since the weighted maximum is the vacuum on unmarked fields, and its exceptional contribution was just bounded, this is also the upper bound under the unnormalized weighted maximum divided by $Z_{m,s}$.

To retain the same error for small mean energy, the [pure half-stiffness estimate](arbitrary_sea_rough_low_modes.md) gives $\mathbb P_{\rm g}(E/V>\beta^{-1/2})\le \exp[-V\sqrt\beta/2+O(V)]$. The original Wilson norm is at most nine at the indicated masses for large $N$. Hence the weighted maximum is at most $9^{6V}$ pointwise. The [signed extensive pressure](critical_mass_disseminated_lift_cost.md) bounds $Z_{\rm g}/Z_{m,{\rm A}}$ by $e^{CV}$ uniformly since every allowed mass sequence tends to zero, and the other real seams have the same bound by the positive lifted comparison above. Thus the full weighted cost of $E/V>\beta^{-1/2}$ relative to any $Z_{m,s}$ is at most $e^{-V\sqrt\beta/2+O(V)}$.

Intersect the unmarked set, the hard condition, and $E/V\le\beta^{-1/2}$ to form $\mathcal G_N$. These three gauge conditions are independent of $m,s$; their union estimates prove (1). At degree zero (1) controls the relative error between the two oriented partitions and implies positivity of the restricted one. The integrated maximum over the full field space is at most $(1+Ce^{-c'\beta^2})Z_{m,s}$. Subtracting the two normalized hierarchies proves the restriction assertion.

**Valence crossing on the same fields.** The [spin-twist Chern calculation](critical_mass_twist_chern_crossing.md) applies deterministically on the last two gauge conditions. Uniformly for large $N$, the negative spectral projector of $\gamma_5D_{-\delta,z}$ has integrated second Chern character of absolute value three on the twist torus; the corresponding character vanishes at a fixed positive mass. Since $D_{-\delta,z}$ is gapped, some intermediate $w_*$ has a zero for some twist. The unmarked half-plane bound prohibits it at every twist when $w_*\ge-b_{\rm val}/\beta$. This proves the stated open interval, including the strict exclusion of zero. Distributing the four twist differences equally over their respective circles changes the Wilson operator by at most $4\pi/N$, giving its simultaneous singular-value bound.

**A deterministic valence choice.** For each prescribed real sea mass sequence in the stated band there is a deterministic $w_N\in[-\delta,-b_{\rm val}/\beta]$, common to all sixteen real sea seams, such that in each original signed normalized gauge measure the event
$$
 \sup_{z\in U(1)^4}s_{\min}(D_{w_N,z})\le(4\pi+1)/N
$$
has oriented weight at least $(1-o(1))/(2+\delta N)$. Indeed use the positive all-antiperiodic lift and an endpoint-inclusive mesh of that interval of spacing at most $1/N$, of size at most $2+\delta N$. On $\mathcal G_N$ some mesh point meets the displayed bound by the unit Lipschitz constant in the bare scalar mass. Singular values are continuous in mass and twist, so all mesh events are measurable. The lift has probability $1-o(1)$ there. One mesh event has lifted probability at least $(1-o(1))/(2+\delta N)$. Its oriented probability at the same sea mass at each seam differs by at most $Ce^{-c'\beta^2}=o(1/N)$, by the common positive comparison above. The choice of $w_N$ may depend on the sea sequence. Its mass interval and singular-value scale do not give a matched Ward mass or a lower physical source residue.
