# Canonical radius two on the strict pole interval at each prescribed terminal field

Use the [canonical pole-edge estimate](critical_mass_canonical_pole_edge.md) at $0<b<b_{\rm pole}$ and sufficiently small $K>0$, $-\!b/\beta\le m\le0$. On its regular even mesobox tilings take side-three refinements to a fixed even terminal side $M$, with all outgoing terminal gauge links prescribed. For the integrated terminal gluino and for the physical zero pin $p=2/(3^j-1)$, the original normalized functional has canonical radius-two norm bounded by $\exp(C_b M^4)$ for all sufficiently large $N=M3^j$. The bound is uniform in the terminal field and all fine and history-dependent coefficients. Additional original rows of Hilbert norm $\|u\|$ cost at most $C_b\sqrt{\beta}\|u\|$ per row in the same bound. The positive source-normalization constant is the actual signed vacuum at the specified field and pin. The fine result's near-unit bound continues to hold before prescribing the terminal data.

**A rough-face exponential moment on the stiffness scale.** In the notation of the pole-edge proof let $d>0$ be its fixed rough-face threshold. For one tiling write $L_i$ for its positive lifted vacuum, $n_i$ for the number of internal rough faces on that tiling, $V=N^4$ and $J=V/L_0^4$ for the number of mesoboxes. There are $\alpha,c_b>0$ independent of $N$ such that

$$
 \int L_i e^{\alpha\beta n_i}\,d\mu /Z_{m,s}
       \le 1+C_b e^{-c_b\beta}
$$

for the unconditioned Wilson gauge integral $d\mu$ and each seam $s$. Indeed use $D=\alpha\beta$ in the five-type chessboard expansion. For the pure rough type full dissemination requires at least $J$ rough faces. Let $n$ count all the rough faces. In some choice of time axis at least $n/2$ rough faces are temporal, since each face belongs to two of the four choices. The positive spatial lift in that axis has cost $\exp(C_bV/\beta^{5/2})$. In its law the joint indicators for $q$ distinct temporal faces have expectation bounded by $[2^{3/2}e^{-d\beta/2}]^q$ as in the linked proof. This uses the true positive scalar-stiffness multiplier on every kinetic bond and trace Hölder across the marked kinetic cuts. Therefore for $n_\mu$ rough temporal faces and every fixed $0<v<d/2$,

$$
 \mathbb E_{\rm sp}\exp(v\beta n_\mu)
 \le \exp[C V e^{-(d/2-v)\beta}].
$$

Take $v=d/4$ and $0<2\alpha<v/2$. On $n_\mu\ge J/2$ the extra factor $\exp[-(v-2\alpha)\beta J/2]$ bounds the expectation of $e^{2\alpha\beta n_\mu}$ relative to the displayed moment. This dominates the spatial-lift cost because $J\ge V/(16\beta^2)$. The fully disseminated pure rough type thus costs $e^{-c_b\beta J}$.

For a combined spectral and rough type choose the split at $n=V/\beta$. On the part $n\le V/\beta$ the rough tilt costs at most $e^{\alpha V}$. The fully disseminated unweighted spectral mark has absolute cost $e^{-c_s V}$ against the all-antiperiodic vacuum, with the prescribed uniform site shift $O(1/\beta)$ and its scalar factor when present. Choose $\alpha<c_s/2$. On $n>V/\beta$ discard the spectral mark and use the same time-axis argument, now with $n_\mu>V/(2\beta)$. The exponential Markov gain is at least $\exp[-(v-2\alpha)V/2]$. The uniform shifted mass has magnitude $O_b(1/\beta)$, so the applicable positive spatial lift costs $\exp(C_b V/\beta^{5/2})$ relative to its own thermal partition. Comparing that partition to the original all-antiperiodic one costs $\exp(O_b(V/\beta))$ by conjugation of the positive finite-interval occupation blocks on each slice (or $\exp(o(V))$ by their common massless pressure). The scalar determinant factor is also $\exp(O_b(V/\beta))$. Thus the combined mark still costs $e^{-c_b' V}$ on full dissemination. Taking the chessboard roots now gives the displayed exponential moment after summing all five types. The common lifted seam comparison is fieldwise and permits this positive rough tilt. The smallness bound on $K$ can be reduced to pay $J\le e^{K\beta}$, with fixed constants throughout.

**Conditioning and interpolation.** For the moment fix $p=0$. Let $d\mu_T$ contain the original fine gauge weight and all blocking transitions with the terminal field held at $T$. For each tiling put $Z_i(T)=\int L_i\,d\mu_T$. Its positive probability has

$$
 \frac{\int L_i e^{\alpha\beta n_i}\,d\mu_T}{Z_i(T)}
 \le e^{8\beta M^4}\big(1+O(e^{-c_b\beta})\big).
$$

This is the [last-kernel oscillation](physical_terminal_window.md) applied once, after normalizing by the tiling's own unconditioned lifted partition, which is at least $Z_{m,s}$. Denote by $B$ the fixed constant in the pole-edge pointwise bound $\max_I 2^{-|I|}|P_{m,I}|\le L_i e^{Bn}$. Here $I$ labels the canonical coordinates omitted in the undivided Pfaffian minor. Jensen's inequality for the concave power $16B/(\alpha\beta)<1$ gives

$$
 \frac{\int L_i e^{16B n_i}\,d\mu_T}{Z_i(T)}
 \le \exp[(128B/\alpha)M^4+o(1)] .
$$

The sixteen translated tilings cover every face by their interiors. As in the fine proof, the pointwise source maximum is bounded by the geometric mean of $L_i e^{16B n_i}$. Under each unconditioned $L_i$, the spectrally marked union alone has relative weight $O(e^{-c_b\beta^2})$ by the [strict-pole comparison](critical_mass_subpole_signed_chessboard.md). Multiplication by the last-kernel ratio at fixed $M$ leaves this fraction $o(1)$ also under the normalized prescribed $L_i$. On the unmarked event $L_i=P_{m,s}>0$, while $|P_{m,s}|\le L_i$ everywhere. Thus $Z_i(T)/Z_{m,s}(T)=1+o(1)$ uniformly. Hölder under the common $d\mu_T$ proves the bound for the actual signed denominator.

For the pin expand its $6M^4$ disjoint unit skew pairs with coefficients $p$. Its pulled-back rows have norm one on every history, by the blocking coisometry. The residual-row estimate of the fine proof costs $C_b\sqrt{\beta}$ per arbitrary additional row since $Q\ge\beta^{-1}I$. To combine it with the prepared canonical columns, keep these extra rows unprepared in the Wick identity: paired prepared/extra contractions contain $v_i^T u$, where $v_i$ is a prepared column. Equivalently use the general identity with $v=0,r=u$ on each extra row; the prepared Gram pairs then also cost a constant times $\|u\|$ per extra row by bilinear homogeneity. The resulting relative cost for the full pin expansion is at most $(1+C_b\beta p)^{6M^4}=1+o(1)$. Further arbitrary additional rows retain their claimed factors. For the denominator, on each tiling's unmarked histories the least unpinned singular amplitude is at least $c_b/\beta$. The finite-rank determinant lemma and continuity of orientation therefore give pinned-to-unpinned vacuum ratio between $(1-C_b\beta p)^{6M^4}$ and $(1+C_b\beta p)^{6M^4}$. On the complementary histories use the pin expansion with *only* the extra rows, bounded on every field by $(1+C_b\beta p)^{6M^4}L_i$. Their conditional fraction tends to zero as above. Hence the positive pinned partition divided by $Z_i(T)$ tends to one uniformly. The pin's common scalar contact cancels, proving the assertion.
