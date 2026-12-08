# Native RG control: collar-gated proposals and a multiscale clock budget

This is a construction of admissible proposals, and a constraint on what can be certified from their individual clock Dirichlet energies. It does not establish clock transport in the massless protected ensemble.

## An exactly Haar-preserving gate

Condition on all links except a chosen subset of links of one lattice direction. The proposal axes are smooth in the active link variables and, for this construction, fixed conditional on the transverse links. On each active \(SU(2)\) factor let \(L_e\) be the left-translation generator and \(\Omega_e\) its Haar volume form. There is a smooth one-form \(A_e\) with \(d_e A_e=\iota_{L_e}\Omega_e\): this two-form is closed because \(L_e\) preserves Haar, and \(H^2(S^3)=0\). A bounded smooth choice linear in the axis can be made once for a Lie-algebra basis.

Choose a smooth cutoff \(\eta_e\) of the incident plaquettes, equal to one throughout a strict inner cap and identically zero whenever any incident plaquette exceeds a larger threshold strictly below the literal support edge. Define
\[
 \iota_{X_e}\Omega_e=d_e(\eta_e A_e),
 \qquad X=\sum_{e\ {\rm active}} a_e X_e .
\]
Each derivative is in that link alone. Product Haar divergence of \(X\) is zero term by term since \(d_e^2=0\), even though the coefficients of \(X_e\) vary with neighboring active links. In a neighborhood on which \(\eta_e=1\), \(X_e=L_e\). If a plaquette is in the dormant region, every active link incident to it has zero velocity, and clear separation of the dormant threshold from the support edge prevents crossing the original collar. More precisely, every inadmissible side of a collar boundary is invariant under the smooth invertible flow, since on an open strip around that boundary the plaquette is constant along the flow. Frozen links need not meet a stronger global cap. Thus no event discarding a batch when any one touched plaquette is near the collar is required.

For the actual positive-mass measure at fixed \(m=c/N\), build a joint proposal by picking either time \(\theta\) or time \(-\theta\) of this same flow with probability \(1/2\). Product Haar preservation makes this proposal symmetric relative to the same underlying Haar (condition on unchanged links). Accept using the ratio of the full original positive density, including the actual collar, Wilson term and adjoint-overlap Pfaffian; define the kernel on the support of that density. Detailed balance is exact. Mixing the resulting transition with identity at probability \(1/2\) makes it lazy. This paragraph claims no uniform lower acceptance or protected-source lower bound.

## Noncommuting schedules do not require a quadratic transportation cost

Let \(P_1,\ldots,P_L\) be a deterministic schedule of reversible Markov kernels on one stationary law \(\pi\). They may have different scales, geometries and proposal axes. On \(L^2(\pi)\), suppose each \(P_i\) has spectrum in \([-1+\delta,1]\), \(0<\delta\le1\); in particular one can take \(\delta=1\) after lazification. For real \(f\in L^2(\pi)\), put \(x_0=f\), \(x_i=P_i x_{i-1}\), \(E_i(f)=\langle f,(I-P_i)f\rangle_\pi\), and \(D=\|f\|_2^2-\langle f,x_L\rangle_\pi\). Spectral calculus and telescoping give
\[
 \delta \sum_i \|(I-P_i)^{1/2}x_{i-1}\|_2^2
 \le \|f\|_2^2-\|x_L\|_2^2\le 2D.
\]
The second inequality is \(\|f-x_L\|_2^2\ge0\). Expand \(D=\sum_i\langle f,(I-P_i)x_{i-1}\rangle_\pi\) and apply Cauchy–Schwarz to obtain \(D^2\le (2D/\delta)\sum_i E_i(f)\). Therefore,
\[
 \mathbb E_\pi |f(U_L)-f(U_0)|^2
 \le \frac{2}{\delta}\sum_{i=1}^L
              \mathbb E_\pi |f(U_i)-f(U_{i-1})|^2 .
\]
For the scalar correlation, the product order in the proof can be reversed because the kernels are selfadjoint. No products of transition operators were commuted. The statement also applies after an outer average over random schedules independent of the current histories. State-dependent scheduling would require a new stationarity and spectral argument.

In particular the observable \(f\) can be the **original** bounded regulated two-clock contrast at fixed physical \(m\), with the original AP sources. If a proposed scale has a verified stationary step bound \(C\theta_i^2 K_i/V\) for the corresponding normalized contrast, the combined lazy schedule costs only \(C\sum_i \theta_i^2 K_i/V\); rescheduling leaves this total certificate unchanged. For any initial event \(F\) of positive original mass, the probability of an order-\(b\) change conditional on \(F\) is at most the unconditional stationary bound divided by \(b^2\pi(F)\). This is a material restriction for rare protected seeds. Neither accepting all individual proposals nor transporting an atypical seed follows from stationary average acceptance. A physical improvement would need a higher per-budget clock response, an ambient seed, or direct control under the exact protected clock tilt.

## Rejection-free exact orbit heat bath

One can also move on the same gated flow without a reject state. Draw \(U\sim\pi\) with Haar density \(\rho\), and an independent \(S\) uniformly on \([-h,h]\). Store the base \(W=T_{-S}U\), where \(T_s\) is the Haar-preserving flow. Conditional on \(W\), the exact density of \(S\) is proportional to \(\rho(T_sW)\) on the same interval, by the Jacobian-one change of variables. Resample \(S'\) independently from that conditional, output \(U'=T_{S'}W\). This is an exactly reversible two-step Gibbs kernel on the original history law, with stationary conditional variance identity
\[
 \mathbb E |f(U')-f(U)|^2
 =2\mathbb E\,\operatorname{Var}(f(T_S W)\mid W).
\]
It is a theoretical transition defined by actual one-dimensional conditional integration; implementability and cost were not measured.

Let \(I_X=\mathbb E_\pi |X\log\rho|^2\), assuming the derivative exists in the required integrable sense (otherwise omit the bound). For the uniform interval Stein function \(\tau(s)=(h^2-s^2)/2\), integration by parts at fixed \(W\) gives \(\mathbb E(S\mid W)=\mathbb E[\tau(S)X\log\rho(U)\mid W]\). The boundary terms vanish because \(\tau(\pm h)=0\). Jensen and the original independence of \(S,U\) imply \(\mathbb E|\mathbb E(S\mid W)|^2\le (2h^4/15)I_X\). Thus
\[
 \mathbb E(S'-S)^2
 \ge 2h^2/3-(4h^4/15)I_X .
\]
Rejection-free phase movement is therefore quantified at the original measure. It need not produce movement of the target observable without a genuine conditional variance lower estimate for the literal clock.
