# Physical inverse moments of the exact all-axis Wilson gauge lift

Use the [all-axis crossing derivative](critical_mass_physical_eom_all_axes.md), $\sigma=s_{\min}(L)$, at any step of a compatible history with terminal side at least two. Let $t$ be one plus the maximum of the original fine Wilson stiffness and the genuine gauge-kernel stiffnesses along the history. On the microscopic gauge fields use the fieldwise maximum $H_h$ of the absolute original coordinate cofactors divided by $h^{\mathrm{degree}}$ for fixed $h>0$. Multiply $H_h$ by the Wilson gauge density and all normalized gauge kernels, and normalize this positive measure to probability. For every $0<s<78$,
$$
         \mathbb E[\sigma^{-s}\mid\text{all other levels}]
                       \le C_s t^{2s}.
 \tag{1}
$$
The estimate is uniform in the cutoff, depth, exterior fields and original mass whenever the conditional measure has positive mass. It bounds both individual force terms in the exact all-depth gauge equation.

**One-link conditional bound.** With the other links fixed, all incident Wilson and normalized gauge-kernel factors together have logarithmic Lipschitz constant at most $Ct$. For a density of a normalized kernel the log derivative of its denominator is a conditional average of the differentiated exponent. Each link belongs to only a fixed number of paths and kernels on its own two neighboring levels. The fine Majorana factor is a maximum of moduli of a finite family of polynomials in the four real coordinates of the selected link, each of bounded degree independent of the lattice and source degree. Indeed a link enters $CD_m$ only in the two endpoint blocks, with adjoint matrix entries quadratic in its quaternion. In each Pfaffian monomial at most 24 factors meet any of the 24 endpoint coordinates. Taking a minor or multiplying by its constant source-radius weight preserves this degree bound. Away from the fine level this factor is independent of the selected link.

For a selected quaternion $g$ center the Cayley chart at $g$, writing nearby links as $g(1+v)(1-v)^{-1}$ for imaginary quaternions $v$. On $|v|\le r=1/(10t)$ its Haar Jacobian is bounded above and below by fixed positive constants; each entry is a polynomial of degree at most two divided by $1+|v|^2$. Choose a cofactor attaining the pointwise maximum at $g$. Its expression in this chart is a polynomial of uniformly bounded degree over $(1+|v|^2)^d$ with bounded $d$. On the rescaled unit ball the $L^1$ norm of that numerator controls its value at zero by norm equivalence on this fixed polynomial space. Thus the integral of its modulus on the chart is at least $c r^3H_h(g)$ with an absolute degree-dependent constant. The remaining positive density varies by at most a fixed ratio there. Hence the conditional density of the selected link is bounded above by $Ct^3$ times normalized Haar. This applies also after fixing the two local tree frames in the rank proof: conditional on their raw forest variables the nonforest quaternion coordinates change by fixed left and right translations.

For a conditional law bounded by $Ct^3$ times Haar, any cap or intersection of a Euclidean ball of radius $v$ with the sphere has probability at most $C\min(1,t^3v^3)$, including a union of two such caps with adjusted constant. The resulting negative $q$th moment of distance from a point or from the line through a fixed unit quaternion is at most $C_q t^q$ for $0<q<3$.

**Conditional crossing rank.** Keep the crossing $B_0$ of the zero transverse offset fixed in the two-cell forest gauge. Its map is the identity. If $\sigma\le v$, a minimizing unit $y$ in the crossing formula has $|\operatorname{proj}_{B_0^\perp}y|\le27v$. Therefore for sufficiently small $v$ it is within $Cv$ of $B_0$ or $-B_0$, and for all 26 remaining offsets
$$
        |\operatorname{proj}_{B_r^\perp} A_r^* B_0|\le C v.
 \tag{2}
$$
For a generic offset retain all other variables except its private $B_r$ and its interior $u_0$ from the five-link formula. Conditional on $u_0$, integrating $B_r$ gives inverse $q$th moment at most $C_q t^q |A_r^* B_0|^{-q}$ for the left side of (2). The marginal law of $u_0$, with $B_r$ integrated, still obeys the same one-link upper density by conditioning on $B_r$ and then mixing. In $3A_r^* B_0$ only its first term depends on $u_0$, by a Haar-isometric translation and inversion of this link. The ball estimate bounds the remaining inverse moment by $C_qt^q$. For a tree offset $|A_r^* B_0|=1$. Thus conditional on *all* other offsets the probability of (2) at any one of them is at most $C_q(t^2v)^q$. Iterating across the disjoint sets of selected links yields
$$
             \Pr(\sigma\le v\mid\text{all other levels})
                    \le \min\{1,[C_q(t^2v)^q]^{26}\}.
$$
Choosing $s/26<q<3$ and integrating the tail proves (1). This proof does not require independence under the interacting canonical majorant.

**Separated force estimates.** For the regularized lift write $P_\tau=L^*(LL^*+\tau I)^{-1}$. On full-rank fields $\|P_\tau\|\le\sigma^{-1}$. In fixed orthonormal left frames the differential is
$$
 dP_\tau=(I-P_\tau L)(dL)^*(LL^*+\tau I)^{-1}
                - P_\tau(dL)P_\tau ,
$$
so $\|dP_\tau\|\le 2\sigma^{-2}\|dL\|$. The fixed stencil bounds $dL$ and $dM$. On any branch of $j$ crossings its lifted fine generator thus costs at most one factor $C\sigma^{-1}$ per ancestor and the local Haar divergence costs $C(1+\sigma^{-2})$ at its differentiated level. Each such factor depends only on its own layer. Iterating (1) and summing the $27^j$ branches gives a bound $(C t^2)^j$ for the sum of absolute fine-generator sizes, and $C t^2(C t^2)^j$ for the sum of absolute divergences across the layers, in the positive majorant.

Write $R_h=Z^{-1}\int H_h e^{-S_W}\,dU$ where $e^{-S_W}$ is the complete microscopic gauge weight at the selected stiffness and $Z$ is the corresponding signed thermal normalization in the original cofactor convention. For a joint source of canonical coefficient norm at most one, a differentiated fine gauge term costs at most $Ct$ per generator and its original two-gluino hopping insertion costs $C h^2$ per generator by multiplication in the canonical coefficient sum. Thus the two separate terms on the left of [the exact gauge equation](critical_mass_physical_eom_all_axes.md) are bounded absolutely by $C(t+h^2)(Ct^2)^jR_h$ and $C t^2(Ct^2)^jR_h$ respectively, for the unconditioned signed source. On [strict-pole compatible refinements](critical_mass_canonical_pinned_radius.md) $R_h=1+O_s(N^{-s})$ for each fixed $s>0$ and $h>\sqrt{2G_4(0)}$. At comparable logarithmic stiffness and fixed physical terminal side their logarithmic costs are therefore $O(\log N\log\log N)$. The exact cancellation on differentiated terminal tests has the stronger canonical bound independent of $j$.
