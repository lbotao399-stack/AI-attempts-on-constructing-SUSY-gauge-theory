# Physical odd-source propagation requires the full one-loop negative Wilson displacement

For Li Botao, OpenAI Codex. Take the original thermal Wilson theory, $\beta=4\log N/K$, $K>0$, on the cofinal cubic periods admitting the regular even mesobox tiling of [the signed chessboard estimate](critical_mass_subpole_signed_chessboard.md). Let $b_{\rm pole}=-\beta m_{\rm pole}^{(1)}$ be the [one-loop coefficient](../mass_root/taniguchi_mass.md). Fix $0<b<b_{\rm pole}$ and $-b/\beta\le m\le0$. Consider two clusters containing odd numbers of original gluino rows, $2k$ rows in total with $k$ fixed. Suppose their supports have periodic lattice graph distance at least $d$. Multiply the joint insertion by any bounded measurable gauge spectator and retain the original ordering and all intra-cluster contacts. For rows with norms at most one and spectator of modulus at most one, the normalized true signed magnitude is at most

$$
 C_k\beta^k\big[e^{-c_b d/\beta}+e^{-c_{b,K}\beta^2}\big].
 \tag{1}
$$

The constants are independent of the row locations, lengths of the cluster supports and the spectator. The rows may be gauge dependent, with the same support and uniform norm bounds on each history. A sum of terms costs its sum of absolute coefficient bounds times their row norms. In particular for clusters at a fixed positive physical separation, every such correlation with polynomially growing total normalization tends to zero faster than every inverse power of $N$.

**Covariance on the unmarked configurations.** Let $G$ denote the event that every mesobox is good, in the original thermal spin structure. Summing the disjoint internal form inequalities gives $W+\lambda D_0^*D_0\ge b_1 I/\beta$ on $G$, with $b_1>b$ and the fixed $\lambda$ of the signed estimate. For $R=I+\lambda D_m$ the unlifted contact identity gives

$$
 R^*\operatorname{Re}(D_mR^{-1})R
    =(1+2\lambda m)W+\lambda D_0^*D_0+mI+\lambda m^2I
    \ge(c_b/\beta) I .
$$

Thus $\|D_m^{-1}\|\le C_b\beta$, by boundedness of $R$ and $R^{-1}$. Increasing $m$ to positive mass with the good set fixed preserves invertibility. Its Pfaffian on $G$ has positive orientation. The signed normalization and the exceptional part of each undivided source comass obey

$$
 \frac{\int_G e^{-\beta E}P_m\,dU}{Z_m}\le C,qquad
 \frac{\int_{G^c} e^{-\beta E}F_k(m)\,dU}{Z_m}
              \le (C_b\beta)^k e^{-c_{b,K}\beta^2}
$$

by the linked chessboard bound. Here $P_m$ is the original Pfaffian, $F_k$ is the undivided complementary tensor comass and $Z_m$ is the actual original signed partition.

For any site function $f$ with discrete Lipschitz constant one, conjugating the original nearest-neighbor Wilson matrix by $e^{s f}$ changes its norm by at most $8(e^s-1)$, since each of the eight hops is a contraction. Choose $s=\log(1+(16 C_b\beta)^{-1})$. The inverse perturbation series gives $\|e^{s f}D_m^{-1}e^{-s f}\|\le2 C_b\beta$ on $G$. Taking $f$ to be periodic distance to the second support, truncated at $d$, shows that the original cross-cluster covariance has norm at most $2C_b\beta e^{-sd}$. The charge matrix in the Grassmann covariance is local and unitary. In every Wick matching of the two odd clusters at least one pair crosses between them. All other covariance entries are bounded by $C_b\beta$. The number of matchings is $(2k-1)!!$, so integration over $G$ gives the first term of (1). Integrate the original undivided comass over $G^c$ to get the second term even on exact-zero configurations. The gauge spectator is bounded before either integration. For $d\ge\tau N$ with fixed $\tau>0$, $\beta=4\log N/K$ gives the asserted decay after any fixed polynomial normalization.

**Consequence for a Ward mass with propagating physical sources.** Apply (1) to the original zero-spatial-momentum mass spinor, the two full point-split current divergences, or their physical finite differences, with their separated odd spectators. The clover matrices are compact-link polynomials, the original $g^{-1}$ factors grow as powers of $\log N$, and site sums and fixed engineering rescalings cost powers of $N$. Fixed time offsets at each insertion leave a separation of order $N$. In particular both spin projections of the mass column and their sum at a fixed interior time fraction satisfy (1) with such polynomial factors. For nonnegative $m_N\to0$ the [earlier signed-window bound](critical_mass_signed_window_zero_momentum.md) gives the same exclusion for that mass column.

Suppose on these refinements a real Ward tuning $m_N\to0$ admits an inverse-power lower bound on that original physically separated mass column, or on one of its positive projections: for some fixed $c>0$, $p<\infty$ the magnitude is at least $cN^{-p}$ for all sufficiently large admissible $N$. Then

$$
 \liminf_{N\to\infty\;\mathrm{admissible\ refinements}}
                         (-\beta m_N)\ge b_{\rm pole}.
 \tag{2}
$$

Indeed a subsequence with $-\beta m_N\le b<b_{\rm pole}$ has either a nonnegative-mass subsequence or a subsequence in the negative interval of (1). Each contradicts the lower bound. In particular, if such a tuning has an expansion $m_N=-c g_N^2+o(g_N^2)$ then $4c\ge b_{\rm pole}$. This is a necessary condition for the specified physical propagation. A zero of a signed mass ratio whose numerator and denominator both vanish superpolynomially need not satisfy the propagation hypothesis. The argument places no upper bound on the tuning coefficient.
