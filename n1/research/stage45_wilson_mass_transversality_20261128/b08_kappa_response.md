# The unconditioned projected mass has a nonzero gauge-kernel-parameter response

Use the actual thermal Wilson–Majorana first block in the notation of [the compact scalar root][root] and [the projection calibration][noise]. All \(U\) and \(B\) links are integrated. The positive fine marginal
\[
 d\mu_{m,g}(U)\ \propto\ P_m(U)e^{-4S(U)/g^2}dU
\]
is exactly independent of \(\kappa\), the parameter of the normalized 81-path kernel for \(B\) at fixed \(U\). This holds before any limit or weak-field comparison. The normalized projected scalar after that kernel is \(F_\kappa(m)\), with the same complete transported retained quadratic and original thermal seam. Fix any compact interval of \(\kappa\)'s strictly inside \((0,\infty)\), \(|m|\le1/5184\), and a fine torus \(N^4\) with \(3\mid N,\ N\ge6\). Put \(V=N^4\), \(\eta=g^2(1+|\log g|/V)\).

There is a gauge-invariant scalar \(F_{\rm polar}(m)\), independent of \(\kappa\), such that, uniformly at small positive \(g\),
\[
\begin{split}
 F_\kappa(m)&=F_{\rm polar}(m)+\frac{4g^2}{3\kappa}+O(\mathcal E),\\
 \partial_\kappa F_\kappa(m)&=-\frac{4g^2}{3\kappa^2}+O(\mathcal E),\\
 \mathcal E&=g^2(|m|+\eta+e^{-cN})+g\,\eta^{2/3}.
\end{split}\tag{1}
\]
The derivative is with respect to the normalized coarse gauge kernel at the same physical fine coupling and mass. The laws in (1) retain all compact original and retained fields, including canceled quaternionic path averages. Along \(g^2=K/\log N\), \(|m|=O(g^2)\), the error is \(o(g^2)\). Consequently two distinct normalized kernel parameters give scalars differing by \(\frac43(\kappa_1^{-1}-\kappa_2^{-1})g^2+o(g^2)\) at the same candidate bare mass. The original thermal Ward mass observable has no \(\kappa\) parameter. Hence an uncorrected leading-order matching of these scalar probes to it cannot hold for both parameters. This does not identify either specific scalar probe with the physical Ward condition.

## 1. Small norms of the actual 81-path average

For a positive retained link \(E=(X,\mu)\), let \(M_E\) be its quaternionic mean of the 81 path matrices and \(s_E=\|M_E\|\). The exact path definition is the increasing-coordinate tree from the root to the chosen offset, then three steps along \(\mu\), then the reverse tree at the target. [Original gauge paths][kernel]

For each \(E\), some fine **nonforest** link \(e\) enters \(M_E\) as
\[
                  M_E=A_E+c_EU_e^{\rm left}U_eU_e^{\rm right},
 \qquad c_E\in\{1/81,1/27\},                                \tag{2}
\]
with the three other factors fixed by the exterior of \(e\), and \(U_e^{\rm left},U_e^{\rm right}\) unit quaternions. To see this, use axes \(0,1,2,3\). For \(\mu<3\) choose a fixed transverse offset with coordinate 1 in a later direction and zero in the other transverse directions. Choose the link in direction \(\mu\) at longitudinal offset zero in the source cell on that line. It never belongs to either forest because a forest segment in direction \(\mu\) has later offsets zero. It is visited by exactly one of the 81 straight segments, the one starting at longitudinal offset zero on that transverse line. The other two segments on the same line start strictly later and cannot return to zero modulo \(N\ge6\). For \(\mu=3\), fix a transverse offset and use its boundary edge in direction 3. The longitudinal portion of the source tree, the straight segment and the reverse longitudinal portion of the target tree combine into the same ordered word from longitudinal offset zero to three for all three initial longitudinal offsets. Thus this boundary link enters in three identical paths and occurs in no other path. These statements are word identities and need no commutation.

Condition on every fine link other than this \(e\). As \(e\) is nonforest, \(Q_3\) is independent of it. Only the two endpoint Wilson hopping blocks vary in the lifted Majorana matrix. The oriented fine Pfaffian factor is therefore a real quaternion polynomial of degree at most 24 in \(U_e\): each Pfaffian term uses at most 12 entries of the 24 endpoint rows, each adjoint entry having degree two. The factor is strictly positive on this mass interval. The pure Wilson link factor is a spherical tilt proportional to \(e^{t q\cdot q_0}\) on \(S^3\), with \(q=U_e\) and \(0\le t\le24/g^2\). The degree-24 polynomial multiplier allows a conditional Haar density bound \(C g^{-3}\), uniformly in every exterior.

Here is a short proof of the density estimate. Rotate \(q_0\) to the pole, and put \(r=(1+t)^{-1/2}\). In its stereographic chart the multiplier polynomial of degree \(d\) is \(R(x)/(1+|x|^2)^d\) with \(\deg R\le2d\) and Haar density \(C(1+|x|^2)^{-3}\). Restrict the denominator, after factoring out \(e^t\), to a cube of radius proportional to \(r\). There the Gaussian tilt and the denominators are bounded below. Finite-dimensional norm equivalence between the coefficient sum and the \(L^1\) norm on the unit cube bounds
\[
 |R(x)|\le C_d r^{-3}(1+|x|/r)^{2d}\int_{[-r/\sqrt3,r/\sqrt3]^3}|R(z)|\,dz .
\]
After dividing by \((1+|x|^2)^d\), the polynomial factor in this inequality is at most \((1+\|q-q_0\|/(2r))^{2d}\). The tilt is \(e^{-(r^{-2}-1)\|q-q_0\|^2/2}\), which absorbs it with a fixed constant. The bound extends to the chart antipode by continuity. Finally \(r\ge g/5\) for \(g\le1\). This argument has no dependence on the coefficients or the size of the external field.

Given (2), the event \(s_E\le u\) restricts \(q\) to a Euclidean ball of radius at most \(81u\) in \(\mathbb R^4\). Its intersection with the unit sphere has Haar volume at most \(C u^3\), also if the center is off the sphere. Averaging the conditional estimate proves
\[
             \mu_{m,g}(s_E\le u)\le \min\{1,C(u/g)^3\}.       \tag{3}
\]
In particular no choice of a polar direction at zero is needed in any integral.

For the other estimate, let \(P_0\) be the straight root path. The quaternion unit-sphere identity gives
\[
 1-s_E\le 1-\langle M_E,P_0\rangle
          =\frac1{2\cdot81}\sum_r\|P_r-P_0\|^2 .
\]
Each difference is a loop of fixed size, filled by elementary faces with the usual ordered transports. Telescope the products and square to bound the last sum by a fixed multiple of the plaquette action in a fixed neighborhood of \(E\). The [unconditioned lifted mean plaquette estimate][root] therefore gives \(\mathbb E(1-s_E)\le C\eta\). In particular for \(u\le1/2\), \(\mu(s_E\le u)\le C\min\{\eta,(u/g)^3\}\). Integrate \(u^{-2}\mu(s_E\le u)\) up to \(1/2\), splitting at \(g\eta^{1/3}\). On \(s_E\ge1/2\) use \((1-s_E)/s_E\le2(1-s_E)\). This gives the uniform estimate
\[
             \mathbb E\frac{1-s_E}{s_E}
                  \le C(\eta+\eta^{2/3}/g).                 \tag{4}
\]
The two inputs (3) and the mean plaquette bound are both used here. In particular no uniform exponential tail for large plaquettes has been assumed.

## 2. Independent polar transport and differentiated attenuation

Write \(T=4\kappa/g^2\), \(a(t)=I_3(t)/I_1(t)\) with \(a(0)=0\), and \(b_\kappa(s)=a(Ts)/a(T)\). The [single-link identity][noise] gives \(a(Ts_E)\operatorname{Ad}(M_E/s_E)\) for the expected retained link. Since \(a(t)\) is the ratio of two power series in \(t^2/4\) with numerator-to-denominator coefficient ratios \(j/(j+2)\), \(a\) is nondecreasing on \([0,\infty)\). Indeed its derivative with respect to \(t^2/4\) has the sign of the covariance of \(j\) with \(j/(j+2)\) under the positive coefficient weights. Consequently \(0\le b_\kappa(s)\le1\).

For clarity the estimates used for the derivative are
\[
 |a'(t)|\le C(1+t)^{-2},\qquad |a''(t)|\le C(1+t)^{-3}.
\]
For \(t\le1\) use the analytic power series. For \(t\ge1\), the normalized tilt integral gives \(\mathbb E(1-v)^j\le C_j t^{-j}\) for \(j=1,2,3\) by the same Gamma-integral bound as for the first moment. Write \(a(t)=1-4r(t)/t\), \(r(t)=\mathbb E v\). Then \(r'= \operatorname{Var}(v)\) and \(r''=\mathbb E[(v-\mathbb E v)^3]\) cost \(O(t^{-2})\) and \(O(t^{-3})\). These identities prove the bounds and give
\[
 a(T)=1-g^2/\kappa+O(g^4),\qquad
 \partial_\kappa a(T)=g^2/\kappa^2+O(g^4).
\]
Integrating \(a'\) from \(Ts\) to \(T\) proves
\(|1-b_\kappa(s)|\le Cg^2(1-s)/s\) for \(s>0\). To differentiate the ratio note
\[
 \left|\frac{d}{ds}[s a'(Ts)]\right|
       \le C(1+Ts)^{-2}.
\]
This gives the same bound for \(|\partial_\kappa b_\kappa(s)|\) after integrating in \(s\), multiplying \(dT/d\kappa=4/g^2\), and including the derivative of \(a(T)^{-1}\). Thus (4) yields
\[
     \mathbb E\big[|1-b_\kappa(s_E)|+|\partial_\kappa b_\kappa(s_E)|\big]
                     \le C(g^2\eta+g\eta^{2/3}).              \tag{5}
\]

Define \(F_{\rm polar}(m)\) using the \(U\)-marginal and replacing every \(B\) transport in the original scalar by the unitary adjoint of \(M_E/s_E\), or its transpose for the reverse direction, with the original spin sign. A zero matrix is used at a canceled mean, a null event by (3). This is gauge invariant and has no \(\kappa\). The original conditional scalar instead has path factor \(a(T)^{\ell}\prod_{E\ \mathrm{in\,path}}b_\kappa(s_E)\) multiplying that polar transport for its path of length \(\ell\). Each factor is local and exact since the conditional retained links are independent and the shortest paths do not repeat links. Telescoping the products, (5), and pointwise exponential decay of the retained \(S_m\) row bound the difference from keeping \(a(T)^\ell\) alone, also after one \(\kappa\) derivative, by \(C(g^2\eta+g\eta^{2/3})\). Factors \(\ell\) or \(\ell^2\) are paid by geometric decay. The differentiated remainder includes \(O(g^2\ell)\) from \(\partial_\kappa a(T)^\ell\). All differentiations at \(g>0\) also follow directly by bounded differentiation of the normalized finite Haar integrals.

It remains to identify the coefficient of \(1-a(T)\). The length-weighted row in the original conditional probe is \(-4/3+O(|m|+\eta+e^{-cN})\) by [the free axis comparison in the calibration proof][noise]. In this estimate the polar row can replace the original one at cost \(O(g^2+g^2\eta+g\eta^{2/3})=O(\eta)\), by telescoping as above and the uniform pointwise bound on \(|1-a(T)^\ell|\). Taylor expanding \(a(T)^\ell\) in this length-weighted row gives the first equation (1). Applying \(\partial_\kappa a(T)^\ell=\ell a(T)^{\ell-1}\partial_\kappa a(T)\) and the same row bound gives the second equation (1). The \(O(g^4)\) Taylor errors are covered by \(g^2\eta\).

This response is an estimate in the original unconditioned positive first-block gauge law. It isolates a nonzero normalization-dependent probe effect holding before the fine mass is tuned. It does not control the mass derivative of \(F_{\rm polar}\) after changing the fine sea mass, or identify a scalar root with the prescribed thermal Ward root.

## 3. Generic simple roots of the actual same-sea scalar

There is a consequence for the true unrestricted scalar mass derivative that does not assume a separate connected covariance estimate. Take one fixed kernel interval \([\kappa_-,\kappa_+]\subset(0,\infty)\), \(g_N^2=K/\log N\) with \(K>0\), and sufficiently large compatible \(N\). The [unconditioned scalar root bracket][root] holds uniformly for this compact kernel interval: its single-link coarse moment uses only the lower positive bound on \(\kappa\), and the fine energy bound is \(\kappa\)-independent. Thus the scalar has opposite strict signs at the two fixed endpoints of a common mass interval \(I_N=[-A g_N^2,A g_N^2]\), with no zero lost at either endpoint. By (1),
\[
                 -C g_N^2\le\partial_\kappa F_\kappa(m)
                                 \le -c g_N^2<0
          \quad (m\in I_N,\ \kappa_-\le\kappa\le\kappa_+).   \tag{6}
\]
Here the **full** normalized scalar is used, with the fine lifted sea mass equal to \(m\). Smoothness in both variables follows by differentiating the original finite compact integral and its strictly positive denominators.

On the open set of \(m\)'s for which the two \(\kappa\)-endpoint values have opposite signs, the entire interior zero set is the graph of a single \(C^1\) function \(\kappa=k_N(m)\), one branch on each open component. Strict monotonicity in \(\kappa\) and the implicit function theorem give
\[
                   |k_N'(m)|=\frac{|\partial_m F_{k_N(m)}(m)|}
                                     {|\partial_\kappa F_{k_N(m)}(m)|}.
\]
Apply the one-dimensional area formula, first on compact subintervals of each component and then by exhaustion. For any \(\varepsilon>0\) the measure of kernel parameters having **any** zero of slope at most \(\varepsilon\) in magnitude is bounded by
\[
 \left|\{\kappa:\ \exists m\in I_N,\ F_\kappa(m)=0,\ 
                          |\partial_m F_\kappa(m)|\le\varepsilon\}\right|
 \le \frac{\varepsilon}{c g_N^2}|I_N|
 \le C'\varepsilon.                                         \tag{7}
\]
The critical-value set is null by letting \(\varepsilon\) decrease to zero. The same area formula gives the stronger integrated bound
\[
 \int_{\kappa_-}^{\kappa_+}
       \sum_{\substack{m\in I_N:F_\kappa(m)=0\\\partial_m F_\kappa(m)\ne0}}
        \frac{d\kappa}{|\partial_m F_\kappa(m)|}
      \le \int_{I_N}\frac{dm}{c g_N^2}
      \le C'.                                               \tag{8}
\]
In (8), for \(m\) outside the zero graph's domain the integrand on the intermediate graph calculation is simply zero.

For almost every *fixed* \(\kappa\) all roots in the bracket are simple simultaneously on any fixed countable logarithmic sequence with \(N\) sufficiently large. There is at least one upward crossing by the strict endpoint signs. For \(N=3^n\), take \(\varepsilon_n=n^{-1-\xi}\) with any fixed \(\xi>0\). Summation of (7) and Borel–Cantelli show that for almost every fixed \(\kappa\), eventually every root in the bracket has slope magnitude greater than \(\varepsilon_n\). In addition, almost every \(\kappa\) has a positive constant slope threshold attained along infinitely many scales. In fact the set on which all sufficiently large scales are bad at threshold \(1/j\) has measure at most \(C'/j\), by the liminf form of Fatou's lemma, and intersecting over \(j\) gives a null set. These statements concern the original unconditioned *scalar* proxy after choosing one fixed kernel parameter. They neither single out the prescribed value \(\kappa=1\) nor bound the slopes of the original thermal Ward determinant.

## Coordination and scope

Wilson–Majorana B08 under [Stage 45][stage], main 1393f147044ca7e3357b55e805cbdd4beca172c6 with the first-block scope from PRs 183 and 190. Human operator liukn-thp. An OpenAI Codex research agent derived and checked the exact linked small-ball estimate and differentiated normalization. A separate OpenAI Codex agent reviewed the actual measure, coefficient and area estimate. The original thermal Ward root and a common signed physical source domain remain open. The canonical score is 40/100.

## Finite replay

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -I -B verify_b08_kappa_response.py
~~~

The replay checks the selected link occurrence in 192 wrap and interior path families, and checks exact affine changes for four noncommuting integer-quaternion means. It also checks the derivative of the actual spherical character expectation against normalized quadrature. For example at \(g=0.005\), \(\partial_\kappa a(T)/g^2\) is \(1.56246338\) at \(\kappa=0.8\) and \(0.591707442\) at \(\kappa=1.3\), approaching \(1/\kappa^2\) as calculated. The small-ball probability, area estimate and generic root statement follow from the analytic proof rather than sampling.

[root]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b74549346ffb0ab49cb829d180e1a5911ed7796f/n1/research/stage45_20261128/b08_compact_mass_root.md
[noise]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a82c3da2e009a7ca08ea9bdd6f9e449d103fd56d/n1/research/stage45_wilson_probe_noise_20261128/b08_projection_noise.md
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage35_followup_20261124/gauge/averaged_compact_block.md

[stage]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72
