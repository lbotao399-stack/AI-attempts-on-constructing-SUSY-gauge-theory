# Propagation of the physical mass projections at almost every specified terminal gauge field

Use the compatible even strict-subpole sequence $N=M3^j$, fixed even terminal side $M$, $\beta=4\log N/K$, and any deterministic $-b/\beta\le m_N\le0$ with fixed $b<b_{\rm pole}$. Integrate the terminal gluino and prescribe **every** terminal gauge link to $V$. Use the original signed full mass-spinor probe and its two spin projections at fine time $t$, with the original spatial sum, divided by the actual prescribed-field vacuum. Denote the resulting linear combinations $(c_2\pm c_1)/2$ by $P_\pm(t;V)$. For product-Haar almost every fixed $V$, on every compact subinterval $I\subset(0,1)$,

$$
 \sup_{t/N\in I}\frac{|\log|P_\pm(t;V)||}{N}\longrightarrow0,
 \qquad
 \sup_{t/N\in I}N^p |P_\pm(t;V)|\longrightarrow0\quad(p>0),            \tag{1}
$$

where $t$ is an integer. These estimates hold simultaneously at all the indicated times, including $t=N/3$. They also hold for $\partial^c c_2(t;V)$ on compact intervals strictly to either side of $1/2$, where $\partial^c$ is the fine central difference. The signs of the conditioned projections can depend on $V$.

**Normalized terminal mixtures.** Before dividing by the prescribed-field vacuum let $F_{N,t}(V)$ denote one of the two original projected numerators divided by the unconditioned signed vacuum $Z_m$. Its Haar integral is the corresponding unconditioned positive projection $P_\pm(t)$. Uniformly for $t/N\in I$ it obeys

$$
                 \sup_{t/N\in I}|\log P_\pm(t)|=o(N).                \tag{2}
$$

Indeed the fixed short-gap spectral lower and log-convex secant proof of the [full subpole Ward-sheet estimate](critical_mass_subpole_ward_sheet.md) yields its bound $c_\epsilon e^{-\epsilon t}$ across the whole indicated interval; the upper is uniform by the full thermal profile estimate. The original bare scale $g^2$ has logarithm $o(N)$.

Before inserting the last gauge exponential the total variation of this source history divided by $Z_m$ is at most a fixed polynomial in $N$. For detail, expand each clover–gluino in its fixed six planes, four leaves, and spin-color coordinates. Compact link entries are bounded on each history, and the full zero-spatial-momentum double sum has at most a polynomial number of terms including the profile factors. Every term then has the common two-coordinate cofactor envelope of the [strict-pole canonical estimate](critical_mass_canonical_all_running.md), bounded after gauge integration relative to $Z_m$. All intermediate gauge kernels are normalized and positive; integrating the terminal gluino retains the original fine insertions. The true final-link kernel divides each exponential by a Haar normalizer at least one.

For each $t$ apply the [terminal reciprocal-moment proof](critical_mass_terminal_reciprocal_moments.md) to $F_{N,t}/P_\pm(t)$, whose mean is exactly one. Use in place of its growth parameter

$$
 A'_N=\max\!\left\{N^{1/2},\ C\log N+
                   \sup_{t/N\in I}|\log P_\pm(t)|\right\}=o(N).
$$

The variation before the final exponent is at most $e^{A'_N}$, uniformly in $t$. The strip width $\tfrac14\log(A'_N/\beta)$ is at least $c\log N$. Therefore for any fixed $\epsilon>0$, eventually at each time,

$$
 \Pr_{\rm Haar}\{|F_{N,t}(V)|\le e^{-\epsilon N}\}
      \le C_M\exp[-c_{M,\epsilon} N\log N/A'_N] .                    \tag{3}
$$

Equation (2) absorbs the normalization by $P_\pm(t)$ into half of the prescribed threshold. The right side decays faster than every inverse power of $N$. The union over the at most $N$ integer times is summable on the chosen sequence. Borel–Cantelli, then countably many $\epsilon$ and compact intervals exhausting $(0,1)$, give the lower-log conclusion for these undivided numerators.

For the uniform upper, the [absolute separated odd cofactor bound](critical_mass_subpole_separated_sources.md) applies to these fine rows for each fixed compact interval. Prescribing all last links costs at most $e^{C_M\beta}$ in the positive integral, hence only a fixed power of $N$. The polynomial number of coordinate pairs and the bare clovers preserve the bound by every inverse power. The conditional scalar $f_N(V)=Z_m(V)/Z_m$ itself lies between $e^{-C_M\beta}$ and $e^{C_M\beta}$ uniformly for every $V$ in this band. Indeed all pointwise normalized final-link kernels are between the corresponding two endpoints, while the negative part of the unconditioned oriented vacuum has relative mass $O(e^{-c_b\beta^2})$ by [the signed strict-pole comparison](critical_mass_subpole_signed_chessboard.md). The positive contribution therefore dominates uniformly after the finite number of last kernels. These bounds allow division by the actual positive $f_N(V)$ in (1).

**Central temporal derivative.** For the unspecialized signed transfer let $v=|E|$ denote an absolute transition frequency, let $W\ge0$ be the spin-summed midpoint weight, and put $a=N/2-t$. The [projected thermal formula](critical_mass_projected_ward_slope_window.md) gives for $a\ge1$

$$
 -\partial^c c_2(t)=\sum_{\mathrm{transitions}} W\sinh(av)\sinh v
           \ge\sum_{\mathrm{transitions}}W\cosh((a-1)v)\sinh^2 v .   \tag{4}
$$

The right side is the positive reflected norm at center separation $t+1$ of the centrally differentiated mass-spinor row, summed over the two temporal projections. This follows directly by the factors $\sinh^2E$ or the identity with the three ordinary norms at gaps $t-1,t+1,t+3$. At each short disjoint gap these unconditioned norms divided by $g^2$ converge to the full free norms by the [unfiltered fixed-gap theorem](critical_mass_true_unfiltered_ward_time.md). In the free differentiated norm every small nonzero opposite-momentum photon–gluino patch of the full probe remains nonzero, since its finite positive energy multiplies the squared overlap by $\sinh^2 E>0$. Thus for each $\epsilon>0$ its free norm has a lower $c_\epsilon e^{-\epsilon l}$ at each fixed disjoint gap $l$. The uniform short-gap upper follows from the same three displaced mass norms. Log convexity of this positive differentiated norm and the two-fixed-gap secant argument give its $e^{-o(N)}$ lower uniformly on interior gap intervals. This proves (2) for the absolute derivative on the indicated side; ordinary time reflection treats the other side. Its fine source is a finite sum of the same separated clover–gluino terms, so the identical terminal argument proves both assertions also for this derivative of the full conditioned mass column.
