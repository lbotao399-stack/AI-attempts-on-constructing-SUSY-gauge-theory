# Signed exclusion of the first Wilson singular pair on a complex half-plane

For Li Botao, OpenAI Codex. Use a cofinal cubic refinement with the regular even mesobox tiling of [the signed chessboard bound](critical_mass_subpole_signed_chessboard.md), $V=N^4$ and $\beta=4\log N/K$, $K>0$. Fix independently $0<b_{\rm sea},b_{\rm val}<b_{\rm pole}$, where $b_{\rm pole}$ is [the one-loop coefficient](critical_mass_dirac_maxwell_edge.md). Uniformly in each original real thermal sea mass $-b_{\rm sea}/\beta\le m\le0$ there is one gauge event $G$, independent of the valence mass and all spin twists, with

$$
 \frac{1}{Z_m}\int_{G^c}e^{-\beta E(U)}
          \max_{0\le k\le6V}(c/\beta)^k F_k(m;U)\,dU
                   \le e^{-c'\beta^2}.
 \tag{1}
$$

Here $F_k$ is the complete undivided degree-$2k$ comass including its values at exact zeros, and $Z_m$ is the true signed partition. On $G$, for *every* unitary scalar valence seam $z\in U(1)^4$ and *every* complex scalar valence mass $w$ with $\operatorname{Re}w\ge-b_{\rm val}/\beta$,

$$
  s_{\min}(D_{0,z}+w)\ge c''/\beta .
 \tag{2}
$$

In particular (1) controls the unnormalized original signed-total-variation cost of even one failing singular pair anywhere in the entire half-plane at any of the sixteen real spin structures. For fixed $k$, the bad probability in the normalized $F_k$ law also tends to zero faster than every inverse power of $N$. Indeed $Z_{F_k}\ge 9^{-k} Z_m$ by the uniform operator-norm bound, and (1) costs only a further $(C\beta)^k$ to remove the weight. Equation (1), including the maximum, is the statement uniform through the saturation degree.

**One marked-box rule for all valence probes.** In [the quenched resolvent argument](critical_mass_quenched_resolvent.md) choose $b$ strictly between $\max(b_{\rm sea},b_{\rm val})$ and $b_{\rm pole}$. Choose the finite penalty $\lambda$ and fixed thresholds $b<b_1<b_2$ strictly below its Maxwell coefficient. Choose the finite mesh of real $\alpha$ there symmetric under sign, including zero. Mark a mesobox when at least one shifted internal form

$$
          W+\lambda(D_0-i\alpha/\sqrt\beta)^*
                              (D_0-i\alpha/\sqrt\beta)
$$

has internal ground energy at most $b_1/\beta$. Uniform flat seam phases are site gauges on each open box. Reflection of its link geometry with the unitary spin change preserves the spectrum at each shift; allowing complex conjugation also just permutes the two mesh labels $\pm\alpha$. Thus the union is an even, real, gauge-only box mark admissible in [the all-antiperiodic reflection inequality](critical_mass_all_ap_reflection.md). When all torus cells carry this mark, at least a fixed positive fraction carry one common shift, because the mesh size is fixed. The same holds with the fraction scaled down when only a fixed fraction of the volume is marked. The shifted fixed-box pressure bound in [the mass-root calculation](wilson_mass_polynomial_pole_edge.md), combined with the local Neumann heat and packing argument for the [quenched box](critical_mass_quenched_chessboard_review.md), costs $e^{-c V}$ for each such extensive event. The finite union changes no strict volume rate. By [the mass-expansion estimate](critical_mass_disseminated_lift_cost.md) the same full-dissemination bound holds for the shifted and unshifted scalar-bonus patterns divided by the all-antiperiodic signed vacuum.

Apply the signed chessboard proof with this mark in place of its single mark. Every unmarked cube still satisfies the original $\alpha=0$ lower form. On a marked cube the same positive scalar lift is used, irrespective of which mesh labels triggered the mark. Hence its contact contraction, positive lifted Pfaffian, [spin-seam comparison](critical_mass_gapped_comparison_seams.md), and box-local source expansion hold with the same fixed mass margin. Its mixed-pattern estimate uses only the just established full-dissemination bound for each nonempty type. This proves (1) with $G$ the event that the regular tiling has no marks.

On $G$, summing its disjoint box lower forms gives a global $b_1/\beta$ lower for **each** mesh point with any $z$. For a unit vector with $\|(D_{0,z}+w)u\|\le\eta/\beta$, accretivity forces $\langle u,Wu\rangle\le(b_{\rm val}+\eta)/\beta$ and $\operatorname{Re}w\le\eta/\beta$. The four unitary spin-projected shifts give $\|D_{0,z}u\|^2\le 8\langle u,Wu\rangle$. Covering the resulting bound on $\sqrt\beta\,|\operatorname{Im}w|$ by the finite mesh of spacing at most $2\varepsilon$ yields a shifted residual at most $\varepsilon/\sqrt\beta+(\eta+\max(b_{\rm val},\eta))/\beta$. Choosing $b_{\rm val}+\eta+\lambda\varepsilon^2<b_1$ contradicts the corresponding lower form. This proves (2) for every complex number in the stated half-plane without a union bound over masses.

At fixed real sea mass, one may integrate the valence inverse over $G$ with its positive physical Pfaffian weight. Its matrix elements are holomorphic in the open half-plane, with normalized norm bounded by $C\beta$ times the two source norms, by (2) and $Z_m^{-1}\int_G e^{-\beta E}P_m\,dU\le C$. This remains true against a bounded gauge spectator independent of $w$. At a matching real mass the true thermal undivided two-row insertion differs from this restricted answer by at most $C\beta e^{-c'\beta^2}$ for unit rows and unit spectator. For other valence masses an unrestricted inverse can develop poles on $G^c$. Its integral is a separate question.

**The complex mass of the integrated sea.** A distinct finite-volume argument applies to the full signed partition. For the original thermal time seam, arbitrary real spatial spin seams and every real $m>-1$,

$$
 \left|\frac{Z_{m+\zeta}}{Z_m}-1\right|
 \le \left(1+\frac{|\zeta|}{1+m}\right)^{6V}-1 .
 \tag{3}
$$

Thus $|\zeta|<(1+m)(2^{1/(6V)}-1)$ is a zero-free disk for the full integrated partition and every normalized finite undivided source polynomial is holomorphic there. This disk takes account of possible cancellations among complex field weights.

At each time slice let $M=6N^3$ be the number of canonical modes. In [the original coherent transfer](../../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md) the two outer pair factors are independent of $m$. In a basis diagonalizing the positive occupation block $B_m$ each eigenvalue of the middle operator is the product of the $B_m$ eigenvalues on the unoccupied modes. Every one-particle eigenvalue is at least $1+m$. The relative change for the complex mass shift $\zeta$ on a complementary occupation set $S$ is therefore $\prod_{h\in S}(1+\zeta/b_h)-1$, of modulus at most $(1+|\zeta|/(1+m))^M-1$. Denote this upper by $d$. The same coherent formula holds at complex $\zeta$ by polynomial continuation in the scalar mass. The perturbation may be placed between two square roots of the unperturbed positive middle factor with operator norm at most $d$.

Congruence by the fixed pair factors, gauge multiplier, electric square root and neutral projection writes the physical transfer as $T_m=Y^*Y$ and the difference as $T_{m+\zeta}-T_m=Y^* L Y$ with $\|L\|\le d$. The polar isometry of $Y$ gives $Y^*LY=T_m^{1/2}J T_m^{1/2}$ with $\|J\|\le d$. The canonical trace identity at complex mass follows equivalently by polynomial continuation from real $m$. Expand the cyclic trace of its $N$th power, preserving the factor order on the physical Hilbert space. Any term with $j$ marked differences is bounded by $d^j\operatorname{Tr}T_m^N$: cyclically combine adjacent $T_m^{1/2}$ and apply Schatten Hölder with exponent $N$ on each full $T_m$ and operator norm on each $J$. Summing over the nonempty subsets of the $N$ slices gives $(1+d)^N-1$, exactly (3). This integrated disk does not identify the nonperturbative Ward zero or extend (2) to the full averaged partition.
