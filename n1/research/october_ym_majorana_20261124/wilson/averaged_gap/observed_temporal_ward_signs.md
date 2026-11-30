# Both original Ward signs after observing every outgoing temporal link

Issue 149, Wilson–Majorana B08. Keep the complete original fitting numerator $P(u)$ and determinant $\widehat\delta(u)$ on two independent physical histories at fine separation $u$, including the centered shifts $u\pm1$. The fine fields are integrated. In each history prescribe all temporal links of the last October gauge field at arbitrary values, with all spatial output links and terminal fermions integrated. Write $n=N/L$ for the output side, $z\le C\beta$ for its noise stiffness, $g^2=4/\beta=K/\log N$ for fixed $K>0$, and assume $n\ge\beta^2$. The following sign statements concern shorter separations than the test at $N/3$.

**Absolute comparator for a spatial point source.** Write $f_x$ for a full original undivided projected row from a prescribed fine spatial point $x$ on the source sheet to the full spatial sink sum. Let $F_1$ be the comass of the original two-gluino cofactor. At each field the source block at $x$ has squared Hilbert–Schmidt norm at most $96$ and takes values in the spin-color slots of that site. The sink block has norm at most $\sqrt{96}N^{3/2}$. Spin readout is unitary. Choose one scalar phase per point such that multiplication by it turns $f_x$ into $|f_x|$, with phase one at a zero. Summing these phased source blocks with coefficient $N^{-3}$ gives Hilbert–Schmidt norm at most $\sqrt{96}N^{-3/2}$, since their site supports are disjoint. All terms use the same undivided cofactor and summed sink. Hilbert–Schmidt Cauchy–Schwarz therefore gives, on each field,
$$
 N^{-3}\sum_{x\ {\rm source\ sheet}} |f_x|\le96F_1 .                 \tag{1}
$$
The centered rows obey the same bound by their two absolute half weights. The original unrestricted Wilson integral is spatially translation invariant. It follows that $\int |f_0|/Z\le96\int F_1/Z$, where $Z$ is the unrestricted signed vacuum and integrals use the original positive gauge weight. This estimate is valid at a prescribed point and at singular fermion matrices. The spatially averaged experiment satisfies it as well. Translation invariance has only been used in the unrestricted absolute comparator. [Original spin norms and centered rows][spin]

On each strict negative subpole strip the [signed comass bound][chess] gives $\int F_1/Z\le C_b\beta$ on its even mesobox refinements. On the strict all-period angular strip the [angular source bound][allperiod] gives the same result. At fixed positive mass $m$ the positive Pfaffian and $\|D_W(m)^{-1}\|\le1/m$ give $\int F_1/Z\le1/m$. If $B$ denotes either unrestricted two-history raw fitting polynomial, its absolute comparator $M_B$ is the integral of the absolute undivided difference of the two ordered terms. By (1) and independence, $M_B/Z^2\le2(96C_b\beta)^2$ on the running strips and $M_B/Z^2\le2(96/m)^2$ at fixed positive $m$.

**Uniform error in the observed readouts.** For the two temporal prescriptions $T_1,T_2$ let $B(T_1,T_2)$ be exactly the same undivided polynomial evaluated in the prescribed gauge density, with physical signed vacua $Z(T_1),Z(T_2)$. The [temporal holonomy calculation](observed_temporal_holonomies.md) reduces the observation to $n^3$ disjoint cycles per history. The two-history likelihood differs from one by at most $C n^3e^{-c n/\beta}\le C'e^{-c'\beta}$ uniformly for $n\ge\beta^2$. Hence
$$
 |B(T_1,T_2)-B|\le C'e^{-c'\beta} M_B,
 \qquad Z(T_1)Z(T_2)/Z^2=1+O(e^{-c'\beta}).                        \tag{2}
$$
For the vacuum comparison one uses $\int|\operatorname{Pf}|/Z\le 1+Ce^{-c\beta^2}$ on the signed strips and equality at positive mass. Neither (1) nor (2) replaces the observed point source by an average in the prescribed field.

**Fixed positive bare endpoint.** Take $m=1/2592$ and $M=\log(1+m)$. At any diverging integer $u\le\beta^p$, $0<p<1/48$, the [positive-mass curl estimate](positive_mass_curl_entropy.md) and the [original positive-endpoint comparison][positive] gives, in units of $2 Z^2 p_+(u)p_-(u)$, limits $\sinh^2M$ for $P$ and $\sinh M$ for $\widehat\delta$. Here $p_+,p_-$ are the unrestricted complete temporal-spin norms. The same source gives $p_\pm(u)\ge c_m g^2 u^{-4}e^{-Mu}$ eventually. Thus for both polynomials
$$
 B/Z^2\ge c_m g^4u^{-8}e^{-2Mu},\qquad
 \frac{|B(T_1,T_2)-B|}{B}
 \le C_m\beta^2u^8e^{2Mu-c'\beta}\longrightarrow0.
$$
Both actual observed products are strictly positive and $P(T_1,T_2;u)/\widehat\delta(T_1,T_2;u)\to\sinh(\log(2593/2592))$ uniformly in the two prescribed temporal fields. This uses the original fine-cutoff hypotheses of the massive comparison, and also holds at each fixed separation with $u-1,u,u+1$ disjoint from contact by its fixed-gap limit.

**Running masses.** On the even mesobox refinements take any fixed $0<b<b_{\rm pole}$ and $-b/\beta\le m\le0$. Alternatively, on all compatible cubic periods $3\mid N$ take $0<b<77/100$ and $-b/\beta\le m\le\rho_N$ with $\rho_N\ge0$ tending to zero. This second range includes both $m=\pm12/(25\beta)$. At each fixed integer $u$ with $u-1,u,u+1$ disjoint from contact, the [unrestricted subpole comparison][residue] and the [all-period extension][stars] give a strictly positive massless Wilson–Maxwell limit of $B/(Z^2g^4)$ for each polynomial, uniformly on its respective mass interval. Therefore $B/Z^2\ge c_u g^4$ eventually with $c_u>0$. Equations (1)–(2) show that the relative error on that fixed triple is bounded by $C_u\beta^4e^{-c'\beta}$ for either polynomial, uniformly in the temporal assignments. Both physical observed signs are positive there.

There is also a common integer window $s_N\to\infty$, $s_N\le\sqrt N$, in which every diverging separation $u\le s_N$ satisfies
$$
 u^4\frac{P(T_1,T_2;u)}{\widehat\delta(T_1,T_2;u)}\longrightarrow\frac{21}2,
 \qquad P(T_1,T_2;u)>0,\qquad\widehat\delta(T_1,T_2;u)>0
$$
eventually, uniformly over each stated mass strip and both temporal assignments. To see this, for each integer $l$ choose a cutoff beyond which both relative errors in (2) are at most $1/l$ simultaneously at all disjoint triples up to $l$. They form a finite set. Increase these cutoffs to at least $l^2$, and intersect their diagonal window with the original growing window in [the subpole residue theorem][residue] or [the all-period theorem][allperiod]. In that unrestricted window $u^4P/\widehat\delta\to21/2$. The two relative errors vanish in the smaller window, proving the observed limit with each original signed normalization. The sign at the prescribed physical separation $N/3$ still requires its own relative electric–magnetic margin.

[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/open_temporal_slab.md
[chess]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_subpole_signed_chessboard.md
[allperiod]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md
[positive]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_window_scope.md
[residue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
[stars]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
