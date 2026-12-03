# Action range contributing to the unrestricted signed Ward trajectory

Wilson–Majorana B08, [Issue 107][issue], input [6d9bb473][input]. The November [QCD calibration][qcd] and [SU(5) marked normalization][su5] need the marks and vacuum on the same physical measure. A bounded-action representative can give a [tuned Ward root on an open adjoint event][root]. Here the contribution of **all** such adjoint fields to the *unrestricted* integral can be bounded even after including every fundamental lift, with all original signed cofactor contractions.

Let $V=N^4$, $\beta=4\log N$, $3\mid N$, and $|m|\le1/2592$. Use the translation-averaged exchange-symmetrized two-history kernel $F=uP+v\widehat\delta$, $u^2+v^2=1$, in undivided units. Let $E(U)$ be the original Wilson plaquette action without stiffness. Its minimum $E_{\min}(U)=\min_z E(zU)$ over choices of one fundamental center sign per link depends only on the adjoint field. On the two independent histories give product Haar density proportional to $|F|e^{-\beta(E_1+E_2)}$, denoting the probability by $\Pr_{|F|}$. For $j=1$ or $2$ prescribed histories and any fixed $K_0>0$,
$$
 \log \Pr_{|F|}(E_{\min}(U_i)\le K\ \text{for all prescribed }i)
 =-\frac{9j}{2}V\log\!\frac{V}{\beta K}+O_{K_0}(V),
 \qquad K_0\le K\le V/\beta .                                             \tag{1}
$$
The remainder is uniform over the cap, the unit circle, and this action interval. For the event that either history qualifies, use $j=1$. In particular, when $K$ is fixed the log probability divided by $N^4\log N$ tends to $-18$ for one history and $-36$ for both.

**Upper bound.** A union over center assignments costs at most $2^{4V}$ per constrained history. Its Haar probability is at most $2^{4V}e^V Z_{\rm g}(V/K)$, where $Z_{\rm g}(s)$ is the pure one-history Wilson partition at stiffness $s$. Indeed $1_{E\le K}\le e^{V-(V/K)E}$. The [independent-face and tree estimates (3)][pure] use $3V-3$ independent Haar faces for the upper bound and $3V+1$ free links for the lower. The one-link Haar integral at $s\ge1$ is bounded above and below by constants times $s^{-3/2}$, so
$$
 \log Z_{\rm g}(s)=-\tfrac92 V\log s + O(V+\log s).
$$
Apply this at $s=V/K\le V/K_0$ and at $\beta$. Drop the constrained histories' Wilson factors in the upper bound. The undivided cofactor gives $|F|\le e^{CV}$ on all links, including singular fields. The unconstrained histories supply their ordinary $Z_{\rm g}(\beta)$. Dividing by the [cap-uniform absolute pressure][pressure], whose logarithm is $-9V\log\beta+O(V)$, gives the upper side of (1).

**Lower bound.** Use the two evaluation pairs in the [cap pressure proof][pressure]. In the pure-electric anchor reduce the two opposite pulse angles by a fixed positive factor if necessary. In the momentum-$2\pi/3$ anchor take its sine amplitude to be $c(K_0)N^{-2}$ in its original inverse-sine construction. Their Wilson actions are then at most $K_0/8$. These changes multiply the original determinant directions by positive factors: the pure-electric numerator vanishes; the spatial-wave ratio stays between $d/2$ and $y^2/(2d)$ in the [thermal pole notation][pole], with $d$ bounded below on the cap. At least one evaluation therefore has $|F|\ge e^{-C_{K_0}V}$ on two identical histories, uniformly in the contrast. The proof uses the thermal free Pfaffian lower bound and a link perturbation of order $N^{-2}$, both preserved by the reduced amplitudes.

Pass each history to tree gauge and center the $3V+1$ independent link charts at these fields. The [one-link polynomial inequality (3)][chart] lower bounds the integral of $|F|$ in the product of charts by its evaluation times $(c r^3)^{3V+1}$ per history of radius $r$. Its per-link degree is at most five. On the chart the action is at most $2E_{\rm anchor}+1152 V r^2$. Choose $r=c\sqrt{K/V}$ on each constrained history and $r=c/\sqrt\beta$ on the others with a sufficiently small fixed $c$. The former charts have actual $E\le K$, and the Wilson weight on their product with the unconstrained charts is at least $e^{-CV}$. The lower bound after division by the full absolute pressure has the exponent in (1). The surplus three powers of $r$ per history cost $O_{K_0}(\log V)$.

The same two-sided exponent holds for a larger low-curvature event. Write $Q(U)=\sum_{p\;\mathrm{plaquettes}}(1-|q_p|)$ for the sum of the distances of the half-traces from the nearest center endpoint. It permits a different choice of sign at every face, so $Q\le E_{\min}$. For the upper bound on $Q\le K$, keep only the $3V-3$ independent Haar face readings in $e^{-(V/K)Q}$. Each independent integral is at most $2z(V/K)$ by Haar symmetry, where $z$ is the single-link Wilson integral. The previous lower-bound charts are still in the event. Since $1-\operatorname{tr}_{\rm adj}U_p/3=(4/3)(1-q_p^2)$ lies between $4(1-|q_p|)/3$ and $8(1-|q_p|)/3$, (1) also gives the stated exponent for the usual total adjoint plaquette action up to the $O_{K_0}(V)$ remainder.

**The signed mass derivatives on the retained action range.** Fix a derivative order $J$ and a rate $D>0$. There exist $c_D>0$ and $A_D<\infty$, also depending on $J$, such that one may keep only adjoint fields in
$$
 c_D V/\beta \le E_{\min}(U)\le A_D V/\beta                               \tag{2}
$$
in each history. At all sufficiently large periods the retained signed vacuum is positive. With its own vacuum normalization, its physical Ward numerator and denominator and all their derivatives through order $J$ differ from their unrestricted counterparts by at most $e^{-DV}$ throughout the bare mass cap.

One may strengthen its lower cut to $Q(U)\ge c_D V/\beta$, or impose both $Q(U)\ge c_D V/\beta$ and the upper cut on the actual fundamental action $E(U)\le A_D V/\beta$. The first choice keeps entire center fibers.

For the lower action tail, the one-history upper estimate above, applied to the absolute vacuum as well as each marked polynomial, gives the cost $\exp[-(9/2)V\log(V/(\beta K))+C_J V]$ for deleting one of either pair of histories in original vacuum units. The cost denominator uses the [signed partition floor][pressure] $Z_m\ge(1+m)^{6V}Z_{\rm g}(\beta)$. Each order-$j$ differentiated polynomial costs at most $j!e^{CV}$ by Cauchy's formula on $|z-m|=1$: the complex-mass Wilson stencil has norm at most ten there, and each complementary minor has bounded exterior norm to a power proportional to $V$. For the upper tail in (2), $E_{\min}>A_D V/\beta$ implies $E>A_D V/\beta$. Extract $e^{-A_D V/2}$ from the Wilson density and integrate the remaining half-stiffness partition. The same bounds give $e^{-A_D V/2+C_JV}$ in vacuum units. These cuts are independent of $m$. Choosing $c_D$ small and $A_D$ large makes both losses arbitrarily small on the exponential-in-$V$ scale. This also bounds the deleted vacuum and its derivatives relative to $Z_m$. In differentiating the normalized readings, each unrestricted $Z_m^{(j)}/Z_m$ costs at most $e^{C_JV}$. The reciprocal and product rules have finitely many terms; choosing the preceding margin to pay these costs proves the stated bound through $J$ with the actual retained normalization. If required, the same estimate permits the additional cut $E(U)\le A_D V/\beta$ before center averaging.

On the [proved Wronskian strip][wronskian], the inverse current Wronskian has logarithm $o(V)$, so the errors in the two readings in its units are still at most $e^{-DV}$ after increasing the initial margin. The lower-endpoint numerator sign and the lower bound on the signed Ward determinant within the retained range (2) are open. An error for a Ward quotient would also require its denominator margin.

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer scope_review checked the independent-face count, the scaled anchors, and the proof with the differentiated and renormalized vacuum. The [original absolute-pressure replay][replay] checks the polynomial chart and the two thermal anchor calculations used here.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/6d9bb473f38abea8a52daf875dac8a0fdef14f31
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L158-L171
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[root]: ward_center_mass_cost.md
[pure]: single_history_ward_moments.md#bounds-for-the-full-pure-gauge-sum
[pressure]: absolute_ward_contrast_pressure.md#the-full-bare-mass-cap
[chart]: absolute_ward_contrast_pressure.md#unrestricted-haar-integral
[pole]: ward_gauge_poles.md
[wronskian]: physical_clock_signed_low_overlap.md
[replay]: check_absolute_ward_contrast_pressure.py
