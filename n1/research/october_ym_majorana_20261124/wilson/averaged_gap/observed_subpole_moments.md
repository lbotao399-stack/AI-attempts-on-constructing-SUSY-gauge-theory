# Wilson mass displacement after prescribing October gauge links

Issue 149, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex, calculation. Use the even mesobox refinements, all fine links integrated, the physical spin seams and the one-loop Wilson coefficient $b_{\rm pole}$ of the [separated-cofactor theorem][subpole]. At $t=N/3$ let $R(V)$ be the conditional integral of the absolute undivided coefficient of any of the six original physical Ward rows, divided by the signed vacuum at the prescribed output $V$. Take $\beta=4\log N/K$ for fixed $K>0$ and $-b/\beta\le m\le0$ with fixed $b<77/100$, $b\ge0$. The cumulative October ratio $L$ obeys $L/\beta^{1/4}\to\infty$. The marked output may consist of any chosen terminal bonds. Let $r$ be the number of these bonds outside a spanning forest of their graph. For the effective last noise stiffness $z=O(\beta)$,
$$
  zr=o(N)\quad\Longrightarrow\quad
  \limsup_{N\to\infty}\frac{\beta}{N}\log R(V)
     \le-\frac{b_{\rm pole}-b}{3}.
  \tag{1}
$$
The bound is uniform in the prescribed values. It holds in particular for **all** bonds of the full outgoing field when $L/(N^{3/4}\beta^{1/4})\to\infty$. The [previous direct likelihood estimate](observed_terminal_forest_review.md) required $L/(N^{3/4}\sqrt\beta)\to\infty$ there. Both independently integrated histories can be prescribed, with twice the rate for either fitted product. At $b=12/25$ the respective upper bounds are strictly below $-7085704/10^7$ and $-14171408/10^7$.

**Comparing the positive lifts.** Write $v_1$ for the number of marked sites of the [angular forest](observed_terminal_forest_review.md) with addition $dP_1$, $d=(77/100)/\beta$, and $v_2$ for the corresponding volume of the [one-loop mesobox lift][chess] with addition $hP_2$, $h=(c_1/\beta)/(1+\lambda c_1/\beta)$. The boxes of the two tests may differ. On the same fine field their positive weights are
$$
 \phi_1=\operatorname{Pf}(C(D_m+dP_1)),\qquad
 \phi_2=(1+\lambda c_1/\beta)^{6v_2}
               \operatorname{Pf}(C(D_m+hP_2)).
$$
Use the respective probabilities $\nu_1,\nu_2$ obtained by multiplying the original Wilson gauge law by these weights and dividing by their partitions. Both partitions divided by the same unrestricted physical signed partition tend to one. The normalized October history may be appended to either probability. At zero temporal tilt each inverse between the two square roots of its own positive form $Q$ is bounded in norm, and every site-coordinate diagonal of $Q^{-1}$ is bounded. These are the real forms in [the angular source proof][angular] and [(3) of the mesobox proof][subpole]. The determinant of any principal minor of either inverse with $j$ coordinate rows is at most $C^j$ in modulus by Gram's inequality. Expand the determinant ratio at either lift in the diagonal change $hP_2-dP_1$ or its negative. At most twelve spin-color coordinates occur per site. Taking the positive square root and including the scalar in $\phi_2$ gives
$$
 \max(\phi_2/\phi_1,\phi_1/\phi_2)
       \le \exp[C(v_1+v_2)/\beta].
 \tag{2}
$$
All constants may depend on the strict margins and $K$.

There is a constant $\gamma>0$ such that $\mathbb E_{\nu_j}e^{\gamma v_j}\le2$ for $j=1,2$ at all sufficiently large $N$. Indeed the joint probability of specified angular flags costs $\exp(-c\sum_B|B|)$. The joint probability of specified mesobox marks has the same bound times a bounded constant, by the expansion of (4) in [the original chessboard proof][chess], followed by its uniform seam comparison. Both minimal box volumes exceed a fixed positive constant times $\beta^2$. Expand $e^{\gamma v_j}$ in products of indicators with nonnegative coefficients; the nonempty terms sum to at most a constant times $\exp[N^4 e^{-c'\beta^2}]-1$ for sufficiently small $\gamma$. For the *crossed* volumes split at $v_1=v_2$. On $v_2\le v_1$ bound $v_1+v_2$ by $2v_1$. On $v_1<v_2$ change from $\nu_1$ to $\nu_2$ by (2), costing at most a bounded constant times $\exp(2Cv_2/\beta)$. Hence
$$
 \mathbb E_{\nu_1}\exp[(\gamma/4)(v_1+v_2)]\le C .
 \tag{3}
$$

Fix $0<c<b_{\rm pole}-b$. The pointwise removal of the lift in the [separated-cofactor proof][subpole] bounds each original absolute row divided by $\phi_2$ by $C_c N^k e^{-c(t-1)/\beta}\exp(C_c v_2/\beta)$ for a fixed $k$. The finite site sums cover both clover planes, all original spin rows and the two translated sheets. This is the undivided bound through singular original fields. By (2), the same row divided by $\phi_1$ is at most $C_c N^k e^{-c(t-1)/\beta}\exp[C'_c(v_1+v_2)/\beta]$. Choose an integer $p=\lfloor\gamma\beta/(4C'_c)\rfloor$. Equation (3) bounds the $p$th moment of this last exponential by $C$. The growth of $p$ with stiffness is the gain in (1).

**Prescription of the links.** The angular comparison gives a ratio of observed angular to observed physical signed vacuum at most two uniformly for the depths considered. In these angular units it suffices to average the last exponential conditional on the prescribed output. Both volumes, and hence its $p$th power, are gauge invariant on the fine field. By the [October forest and chord calculation](conditional_terminal_cycle_review.md), the conditional mean under $\nu_1$ of its $p$th power is at most $e^{2zr}$ times the unconditioned mean. In detail every forest prescription has Haar density one for either normalized invariant incoming law, and the $r$ other noise factors lie between a common minimum and maximum of ratio $e^{2z}$ after all genuine shared tag choices. This argument applies at each output value. Conditional Jensen and (3) therefore give
$$
 R(V)\le 2C_c N^k e^{-c(t-1)/\beta}
               \big(Ce^{2zr}\big)^{1/p}.
 \tag{4}
$$
Now $p/\beta$ tends to a fixed positive constant at this strict margin, and $\beta\log N/N\to0$. Take the cutoff limit before $c\uparrow b_{\rm pole}-b$. This proves (1); for a complete connected four-dimensional positive-bond torus $r=3(N/L)^4+1$, including loops at side one.

There is also a statement with no restriction on $r$. Under the output marginal of $\nu_1$, conditional Jensen and (3) bound the unconditional $p$th moment of the conditional exponential by $C$. Thus for fixed $c$ and $\epsilon>0$ the outputs at which $R(V)>2 C_c N^k\exp[-c(t-1)/\beta+\epsilon N/\beta]$ have angular probability at most $C\exp[-p\epsilon N/\beta]$. The observed physical vacuum density divided by the observed angular vacuum density is $1+O(e^{-c'\beta^2})$ uniformly, as is the ratio of their total partitions. The same exponential probability bound, up to a bounded factor, holds under the **physical** output marginal. For either signed two-history product use the two single-history bounds and the union bound for the exceptional output pairs. These estimates preserve the original mass, gauge integral and sources. They give upper bounds for the absolute terms of the Ward comparison; their relative sign at the physical cut remains open.

[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md
[chess]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
