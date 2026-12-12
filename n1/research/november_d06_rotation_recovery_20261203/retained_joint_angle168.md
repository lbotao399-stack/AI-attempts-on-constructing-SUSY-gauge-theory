# R168: good retained block updates lift to the original Wilson energy

D06 Issue #300 / PR #303, Renko6626, native Dot held_path168. Original Wilson–Majorana, positive smooth \(\mu_*\) only. Input b18b48ca714ddd9d532e386022dbe32c006bfd05 and frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Use R154 mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c, R165 retained_fermion_hessian165.md 8cee5ac717ed2d3facd0214323414b976f412643, R167 coherent_retained_singleton167.md d381822f38841d79237cf58e599a194c8a1a8dd0. No signed conditioning or transfer of marked derivatives.

## 1. A true two-block comparison without small mixed Hessian

Take disjoint editable sets \(S,B\) with \(S\) a first no-shared-plaquette mask. Fix \(Y=U_{(S\cup B)^c}\). All conditional measures below are the actual normalized conditionals or marginals of \(\mu_*\) at \(Y\). Suppose that (i) every \(U_B\) in the full product has a strong first-mask exterior, so \(\operatorname{gap}(\mu_{S\mid B,Y})\ge c_1\beta\); (ii) the actual \(B\)-marginal after integrating \(S\) has diffusion gap at least \(c_2\beta\). For \(B=\{e\}\), both hypotheses hold on the exact R167 held cone (with the separately required strong unaffected first stars). This application is proved, not conditional on a conjectural retained multi-link gap. The general result also supports block \(B\) whenever an independent genuine gap supplier verifies (ii).

Write the original joint density relative to product Haar as \(e^{-V}\) up to normalization. The mixed \(S,B\) covariant Hessian has operator norm at most \(C_m\beta\), uniformly in the volume: the pure Wilson action has fixed-size plaquette Hessians, each link participating in only six plaquettes, and the true fermion Hessian is \(O((1+\log\beta)^2)\) in the original positive representative. Restriction to disjoint coordinate spaces preserves the bound. No relative smallness of \(C_m\beta\) is needed.

For a real smooth centered \(f=f(U_S)\), let \(f_B(b)=\mathbb E[f\mid b,Y]\), and differentiate in a fixed tangent direction \(h\) at \(b\):
\[
 h\cdot\nabla_B f_B=-\operatorname{Cov}_{S\mid b,Y}(f,h\cdot\nabla_BV).
\]
There is no derivative of \(f\) here. With \(s\) varying at fixed \(b\), the gradient of the scalar score has norm at most \(C_m\beta\,|h|\); (i) bounds its conditional variance by \((C_m^2/c_1)\beta |h|^2\). The covariance inequality and supremum over unit \(h\) give the dimension-free pointwise gradient bound
\[
 |\nabla_B f_B|^2\le (C_m^2/c_1)\beta\,\operatorname{Var}(f\mid b,Y).
\]
By (ii),
\[
 \operatorname{Var}_B f_B\le\kappa\,\mathbb E_B \operatorname{Var}(f\mid b,Y),
 \qquad\kappa=C_m^2/(c_1c_2).
\]
In particular the law of total variance gives the strict maximal correlation
\(\|f_B\|_2\le\rho\|f\|_2\) for centered \(f\), with
\(\rho=\sqrt{\kappa/(1+\kappa)}<1\); merely using
\(\operatorname{Var}f_B\le\kappa\operatorname{Var}f\) would lose strictness if \(\kappa\ge1\).
Smooth approximation in the true marginal and contraction extend this to \(L^2\); the complex version follows by separating real and imaginary parts. The angle constant is independent of the sizes of \(S,B\).

Let \(P_S,P_B\) denote refreshing precisely those blocks with the other block fixed; on this \(Y\) fiber they are the two conditional expectation projections, and \(P_{S\cup B}\) is projection to constants. On centered functions the sum of the two projections is bounded by \((1+\rho)I\), by the preceding angle and the two-subspace sum map. Thus
\[
 \operatorname{Var}(u\mid Y)\le\frac{1}{1-\rho}
 \mathbb E\big[\operatorname{Var}(u\mid U_B,Y)+
                         \operatorname{Var}(u\mid U_S,Y)\mid Y\big]. \tag{1}
\]
This is an actual two-block heat-bath comparison, not a diffusion comparison of entire masks. In particular the retained \(B\)-update energy applied to \(P_Su\) is no more than the left side, by total variance and actual conditional averaging.

## 2. A genuine lifted retained macro transition

For fixed \(S,B\) choose the good branch by a gate \(G(Y)\) readable without any \(S\cup B\) coordinate. On \(G\), refresh \((S,B)\) from its exact joint conditional (equivalently, first refresh \(B\) using the exact first-integrated retained conditional, then refill \(S\) at the new \(B,Y\)). On the complement refresh only \(S\). The kernel is
\[
 K=P_S-\mathbf1_G(P_S-P_{S\cup B}).
\]
It is a genuine conditional-expectation projection, not merely an approximate update: on \(G\) keep \(Y\), otherwise keep \((Y,U_B)\). The gate is held in both branches. In particular \(K\) is stationary, reversible, and positive. Since \(P_{S\cup B}\preceq P_S\), and applying (1) inside the good fibers, its loss is bounded in quadratic forms by
\[
 I-P_S\ \preceq\ I-K\ \preceq\ (1-\rho)^{-1}\big[(I-P_S)+(I-P_B)\big].
\]
When \(B\subset S_2\) for another genuine original mask, \(I-P_B\preceq I-P_{S_2}\) by tower. Random choices can be made independently and averaged with their actual original mask-form cost; for one fixed ordered pair in the uniform finite first dense schedule this gives domination by a fixed multiple of the original dense form. The same applies within exact trimmed shared charts when the first/second pair is averaged with its original masks. There is no volume multiplicity for a normalized mixture. One may instead use the lifted retained step to bound the form on \(P_S u\).

If \(B\) is selected deterministically from a candidate mask using labels measurable **outside the whole candidate**, that selection also survives either update. Keep all discarded candidate coordinates among held labels; read the good/fallback gate there. Conditional on these held labels all arguments above are literal. No claim for adaptive choices that read a coordinate and subsequently edit it without retaining the selection event.

Consequently a certified good retained update can be used as the exact Wilson marginal of a prospective R165 co-adapted endpoint pairing, charging its movement to the original true slow-test energy. It is not permissible to replace the original R157 heat by iteration of \(K\) simply by form domination. Nor is there yet a Gaussian pairing of the true held predictor, an estimate of a full retained second-color gap, or the terminal source residual \(o(a^{1/5})\). In particular (1) is not an argument to discard rare source contributions along the physical path.
