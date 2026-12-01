# Inhomogeneous Wilson stiffnesses and the negative-mass October frame tail

Issue 149, Wilson–Majorana B08, and issue 85, October gauge step. Li Botao and OpenAI Codex. At the negative running endpoint $m=-12/(25\beta)$, $\beta=4\log N/K_0$, $K_0>0$ fixed, take admissible $3\mid N$. The [posterior frame estimate (6)](posterior_frame_locality.md) holds with $D_0+1$ in its exponent at this endpoint as well. The expected number of calls to the original local weights to evaluate the full outgoing density is linear in the number of last coarse sites. Both results allow any last stiffness $z\ge0$ and any fixed number of preceding physical blocks at $z_i\ge b\beta$, $b>0$ fixed.

**Uniform comparison before the face moment.** Write $Y_P=1-\operatorname{tr}_{\mathbf 2}U_P/2$ for the original dimensionless fundamental plaquette price. Give each plaquette an arbitrary deterministic coefficient $b_P$ with $\gamma\beta\le b_P\le\beta$, where $0<\gamma\le1$ is fixed. For a real spin seam $s$ write $Z_s(b)$ and $Z_s^{\rm abs}(b)$ for the signed and absolute bare Pfaffian integrals against $e^{-\sum_P b_PY_P}$ and the original Haar measure. The common determinant-independent Wilson constants are fixed by this expression. With $\mathrm A$ the all-antiperiodic spin seam, uniformly over the array $b=(b_P)$ and the real seams,
$$
 Z_s(b)>0,\qquad
 \frac{Z_s^{\rm abs}(b)}{Z_s(b)}=1+O(e^{-c_\gamma\beta^2}),\qquad
 \frac{Z_s^{\rm abs}(b)}{Z_{\mathrm A}(b)}=1+O(e^{-c_\gamma\beta^2}).   \tag{1}
$$

Use $u=4803/10000>12/25$ and the original [conditional angular forest][forest]. Its boxes have four sides between $L$ and $2L$ with $L$ a fixed small multiple of $\sqrt\beta$, rounded as in the source. Set $d=u/\beta$ and call a box defective when the minimum of its Neumann Wilson half-Laplacian is at most $d$. The adaptive auxiliary matrix adds $d$ to the mass on the sites of every defective box. In testing one box force its bonus throughout its whole link fiber. The other flags are exterior measurable. The forced matrix is uniformly accretive at this mass. The two-site heat bound in the [original one-link estimate (8)][staple] bounds the logarithmic derivative of its positive normalized Pfaffian by a constant along each internal link rotation. The matrix and this derivative depend only on the links, masses and flags. They are identical for all $b$.

There are two uses of the gauge weight in the forced-box proof.

1. Conditional on all links except an internal link, the Wilson factor is an exponential of a real linear function of that unit quaternion. Its coefficient is the weighted sum of at most six unit staples and hence has length $T\le6\beta$. Equation (8) is uniform on the whole interval $0\le T\le6\beta$, and in the center of the staple and the positive log-Lipschitz Pfaffian factor. For a fixed angular tilt $\lambda>0$, a mutable nonforest edge therefore costs at most $3/(3+4\lambda)+o(1)$ in the normalized conditional expectation. The others' angular factors depend only on their own links at fixed sphere directions; removing one nonforest edge gives exactly the source iteration on the same law. The remaining forest Haar factors arise by integrating the independent sphere directions from its leaves at arbitrary fixed transports. They use no Wilson invariance.
2. If the sum of the **unweighted** internal prices in a box of volume $v$ exceeds $\eta v$, the varying Wilson numerator costs at most $e^{-\gamma\beta\eta v}$ after canceling completely exterior plaquettes. In the denominator put each internal link in an identity Haar cap small enough to make the unweighted internal sum at most $\gamma\eta v/4$. Each cap has fixed positive mass. The varying boundary plaquettes contribute at most $C\beta v/L$. The bounded logarithmic derivative of the fermion factor costs at most $e^{Cv}$ across all mutable links. Thus the forced probability of the expensive box is at most
$$
 \exp[-\gamma\beta\eta v+(\gamma\eta/4+C/L)\beta v+C_{\gamma,\eta}v]
 \le e^{-\gamma\beta\eta v/2}
$$
eventually. This is the [flat-price exclusion][price] with the same unweighted low-price event.

On the remaining event the tangent closed-walk estimate is deterministic in that field. The mode profile, entropy of the high-site set, its squared angular energy, the flat return coefficients and the cost of the forest consequently give the original exponent $2\lambda u+c_{\rm flat}-3\log(1+4\lambda/3)$ per site, with the same arbitrarily small losses as in the homogeneous proof. Here $c_{\rm flat}$ is the flat adjacency entropy in the source's two transverse coordinates. The [rational four-axis witness][check] is strict already at $u=480301/1000000$. Fix the tolerances inside its strict margin. Returning the forced target to its adaptive bonus costs at most $e^{C d v}$, since changing the mass on a good target costs at most $(1+Cd)^{6v}$ in the positive auxiliary Pfaffian. This proves a conditional defect bound $e^{-c_\gamma v}$ uniform in exterior links and in $b$. Conditional multiplication for specified boxes and the [undivided determinant bound][border] give, with $v_{\rm bad}$ the total marked volume,
$$
 \mathbb E_{\rm aux,b}\,[\mathbf1_{v_{\rm bad}>0}e^{C d v_{\rm bad}}]
 \le C e^{-c'_\gamma\beta^2}.
$$
Indeed each box has volume at least $c_1\beta^2$ and the number of boxes is at most $N^4=e^{K_0\beta}$. The bare and auxiliary weights coincide on the clean event; the absolute bare body divided by the auxiliary body is at most $e^{Cd v_{\rm bad}}$ elsewhere. This proves the first two assertions of (1) for each seam.

The clean event is the same for all real seams, since the unitary twist is removable within each open Neumann rectangle. On it the Hermitian part of $D_m$ is bounded below by $(u-12/25)I/\beta$ for any unitary twist. The [one-axis winding argument][winding] compares the positive clean Pfaffians at opposite real closures: distributing the logarithmic twist over the fine axis retains a tilted inverse bound $C\beta$ on an annulus of log width $cN/\beta$; the nonconstant Laurent coefficients of the logarithmic determinant derivative give a log ratio at most $C N^3\beta e^{-cN/\beta}$. All weights $e^{-\sum b_P Y_P}$ cancel in the pointwise comparison. The clean integral accounts for a fraction $1+O(e^{-c_\gamma\beta^2})$ of each signed and absolute partition. Changing the finitely many real closures yields the last assertion of (1), because $N^3\beta e^{-cN/\beta}=O(e^{-c'\beta^2})$. This uses neither translations of $b$ nor transfer positivity of a time-dependent tilted law.

**All cardinalities and all orientations.** Write $\mathbb E_{\rm abs}$ for the unmodified thermal absolute fine probability. If a family $S$ of distinct plaquettes shares one incident axis, that axis defines the time of the *homogeneous* all-antiperiodic transfer. For prescribed $0\le s_P\le(1-\gamma)\beta$ set $b_P=\beta-s_P$ on $S$ and $b_P=\beta$ elsewhere. In the [original multiple-plaquette insertion (3)–(4)][insert] the positive one-link convolution at stiffness $\beta-s_P$ divided by the homogeneous one has norm bounded by
$$
 c_\beta(s_P)= e^{s_P}
 \frac{I_1(\beta-s_P)/(\beta-s_P)}{I_1(\beta)/\beta}
 \le\left(\frac{\beta}{\beta-s_P}\right)^{3/2}.
$$
The different slab multipliers are contractions after this division. Schatten Hölder uses the homogeneous transfer as reference and bounds the absolute ratio $|Z_{\rm A}(b)/Z_{\rm A}(\beta)|$ by the product of $c_\beta(s_P)$. All spatial positions, temporal origins and other face directions incident to this chosen axis are allowed simultaneously. By (1) the positive absolute thermal moment therefore satisfies
$$
 \mathbb E_{\rm abs}\exp\Big[\sum_{P\in S\;\mathrm{faces}}s_PY_P\Big]
  =\frac{Z_{\rm th}^{\rm abs}(b)}{Z_{\rm th}^{\rm abs}(\beta)}
 \le (1+Ce^{-c_\gamma\beta^2})
       \prod_{P\in S\;\mathrm{faces}} c_\beta(s_P).                         \tag{2}
$$
The relative prefactor is independent of the cardinality and positions. For arbitrary orientations, apply ordinary Hölder with exponent four in the positive absolute measure to the four sets of faces incident to the respective axes. Each face occurs exactly twice. At half the maximum allowed coefficient this gives, in particular,
$$
 \mathbb E_{\rm abs}\exp\Big[\tfrac\beta4\sum_{P\in S\;\mathrm{faces}} Y_P\Big]
 \le (1+Ce^{-c\beta^2})\,2^{3|S|/4}.                                     \tag{3}
$$

**Separated original Ward coefficients.** For unit fine site-spin-color source and sink vectors on sheets at periodic temporal distance $t'$, let $F(U)$ be the absolute undivided two-row coefficient, including at physical zeros, in oriented charge units. The [bordered determinant (4)][border] is fieldwise in the auxiliary matrix and untouched by $b$. With fixed $\theta,\eta>0$ satisfying $(1-\theta)u-\eta>12/25$, it gives the integrated bound
$$
 \frac{\int F(U)e^{-\sum_P b_PY_P}\,dU}{Z_{\rm th}(b)}
 \le C_{\theta,\eta}\beta e^{-\alpha t'},\qquad
 e^\alpha=1+m+[(1-\theta)u-\eta]/\beta .
$$
The proof multiplies the same auxiliary determinant by $\exp[Cd v_{\rm bad}]$ and integrates the marked-volume bound above. Combining this bound with (1) and the homogeneous transfer insertion gives the same-incident-axis product of $c_\beta(s_P)$, now with prefactor $C\beta e^{-\alpha t'}$ in the unmodified signed-vacuum units. Applying Hölder to the positive, unnormalized $F(U)e^{-\beta\sum_PY_P}dU/Z_{\rm th}(\beta)$ gives (3) for this measure with prefactor $C\beta e^{-\alpha t'}$ in place of $1+Ce^{-c\beta^2}$. The fixed spatial point, summed sink, finite spin traces, bounded source leaves and the original centered shifts cost at most a polynomial in $N,\beta$.

**October components and the two independent histories.** Put $s=\beta/2$ in (2) or use (3). A given set of $k$ witnesses of price at least $\delta>0$ now costs at most $Ce^{-c_\delta\beta k}$ at every $k$. The same cost multiplies $C\beta e^{-\alpha t'}$ under the undivided source measure. The [witness, bounded-overlap and connected-set counts](posterior_frame_locality.md) thus hold without truncation in $k$, for any fixed number of actual preceding ratio-three blocks with earlier $z_i\ge b\beta$. In the coarse-density mixed derivative the negative endpoint in (6) consequently has upper bound $Cz^2e^{-c\beta(D_0+1)}$, where $D_0$ is the ordinary coarse distance between the endpoint sets of the differentiated bonds. Summing the connected-set tail against the fixed number of local frame tags per site proves expected $O(v)$ calls to original local functions on the negative-mass physical input, with $v$ last coarse sites. These two bounds apply under the unrestricted absolute fine law and the sampled preceding transitions.

There is also an error bound for the original signed numerator $P$ and determinant $\widehat\delta$ at $t=N/3$. In each of their independent histories discard the event that some component of active final-frame sites has at least $k$ vertices. Let $P_{<k},\widehat\delta_{<k}$ use the resulting undivided coefficients and the same original signed vacuum $Z_m$. At a prescribed root there are at most $8^{2(k-1)}$ connected sets of $k$ vertices, since a depth-first traversal of $2(k-1)$ steps specifies the set. There are at most $N^4$ roots. Witness counting with the absolute two-row bound, followed by telescoping the two products, gives
$$
 \frac{|P-P_{<k}|+|\widehat\delta-\widehat\delta_{<k}|}{Z_m^2}
 \le \operatorname{poly}(N,\beta)e^{-2\alpha t-c\beta k}.                  \tag{4}
$$
Here $c>0$ can be decreased to absorb the fixed path and witness counts for sufficiently large $\beta$. The outgoing last field is integrated and the two histories keep their distinct mass-dependent source rows. Let $b_N$ be the [short-gap lower bound](../wilson/averaged_gap/ward_wronskian_short_gaps.md) for $\lambda_{\min}\mathcal W(t)$, the least physical Wronskian eigenvalue. At this running endpoint $\log b_N=o(N)$. Taking
$$
 k_N=\left\lceil\frac{(\log N)^2+\max(0,-\log b_N-2\alpha t)}
                           {c\beta}\right\rceil=o(N/\beta)
$$
makes the error in (4), divided by $\lambda_{\min}\mathcal W(t)$, at most a polynomial times $e^{-(\log N)^2}$. This restriction retains the full fine fermion and all original gauge integrations inside the remaining event. The signed electric and magnetic comparison within that event is still required.

[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/conditional_angular_forest.md
[check]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/check_conditional_angular_forest.py
[staple]: ../wilson/signed_window/spacetime_forest_orientation_gap.md
[price]: ../wilson/averaged_gap/flat_plaquette_forest_mass.md
[border]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_temporal_decay.md
[winding]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/signed_winding.md
[insert]: ../wilson/signed_window/temporal_plaquette_transfer.md
