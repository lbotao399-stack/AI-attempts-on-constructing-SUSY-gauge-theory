# Native equal-time variance of the coherent odd mark

At the original Wilson–Majorana \(\beta=4\log N\), \(m\ge -.48/\beta\), \(|m|\lesssim 1/\beta\), with the same physical spin seams, the path-averaged plaquette odd mark of [coherent path-averaged mark](ODD_NATIVE_COHERENT_PLAQUETTE_SMEAR.md) satisfies
\[
 C(0)=Z^{-1}\operatorname{Tr}(T^N O^2)=\mathbb E_{\rm phys}|B_L|^2\ge c\,\beta^{-1}L^{-4}
\]
for \(1\ll L\lesssim\beta^{1/5}\). Choose the original smooth probability bump \(w_L(y)\) supported strictly inside a fixed rescaled positive octant and away from the axes. This is an equal-time bound in the actual AP law, with neither a free comparison nor an assumed angular-gap persistence in the marked variables.

## Divergence-free score direction on the same original spacetime field

Write \(X=(t,y)\) with the mark at time zero. On direction-1 edges \(e=(X,X+\hat1)\) set \(a_e=h(t/L)\,[w_L(y)-w_L(y-\hat2)]\), with smooth compact time profile \(h(0)=1\) and both weights zero-padded. Choose the sign of the difference by the actual signed incidence of the two adjacent oriented 12 plaquettes. Take deterministic coordinate-order paths \(P_e\) from the root to the tail of \(e\), time coordinate first and direction 1 last; within the support all active direction-1 edges are positive. A unit color Lie generator \(u\) in \(i\sigma\) units gives \(x_e=\operatorname{Ad}(P_e^{-1})u\). Put \(V=\sum_e a_e X_{x_e}^{(e)}\) using left link perturbations \(U_e\mapsto e^{s x_e}U_e\). No reference path contains its own edge; hence product-Haar divergence is zero. If an active edge \(f\) lies on \(P_e\), its root prefix equals \(P_f\), so its derivative multiplies \(P_e\) on the left by \(u\); therefore \(V x_e=0\) exactly. Thus the integral curve on all active links is \(U_e(s)=e^{s a_e x_e}U_e\), with the coefficients evaluated at the original field; no coefficient-derivative terms in \(V^2\). A negative time coordinate of \(P_e\) does not matter because time links are not varied. Pad the nonwrapping box so this path system and every neighboring face comparison remain inside the box.

Here \(\sum_{\mathrm{time}\,0}a_e^2\asymp L^{-5}\) (the rescaled nontrivial \(\partial_2 w\) square), \(\sum_e a_e^2=O(L^{-4})\), \(\sum_e |a_e|=O(1)\), \(\sup |a_e|\le C L^{-4}\). Summing squared differences across all neighboring active or padded direction-1 edges in transverse directions gives \(O(L^{-6})\); all three transverse derivatives, including time, cost one more \(L^{-1}\).

## Safe smooth comparison in the original normalization

Use the all-period clipping result (1) and proof in [all-period clipping bound](../majorana_elimination/all_period_clipped_normalization.md). There is \(a=c_b/\beta\) such that \(H_a=\prod_j\max(a,\sigma_j)\), \(p=H_a>0\) on the good event with strict spectral floor above \(a\), and \(\int_{\rm bad}e^{-\beta E}H_a\le Ce^{-c\beta^2}Z\); \(|p|\le H_a\) everywhere. Reduce \(c_b\) if needed to keep the floor strict (the smaller max product decreases). The hypotheses cover the stated masses; when positive mass \(m\ge a\), clipping at this smaller threshold is identically trivial.

Take smooth \(\ell_a(x)=\log x\) for \(x\ge a^2\), constant for \(x\le a^2/2\), with \(\ell_a(x)\le\log\max(a^2,x)\) and \(\|\ell'_a\|_\infty\lesssim a^{-2}\), \(\|\ell''_a\|_\infty\lesssim a^{-4}\). For example use \(\log(a^2[(1-\chi(x/a^2))/2+\chi(x/a^2)x/a^2])\) with a smooth cutoff \(\chi\) increasing from 0 to 1 between \(1/2\) and 1. Define \(H_*= \exp[\tfrac14\operatorname{Tr}\ell_a(D_m^\dagger D_m)]\); paired singular values give factor \(1/4\). It is smooth positive, equals \(p\) with image derivatives in a neighborhood of good configurations, and is bounded above by \(H_a\). For the temporary probability \(\mu\) with density \(Z_*^{-1}e^{-\beta E}H_*\), the signed physical expectation of every bounded \(F\) differs by \(O(e^{-c\beta^2})\|F\|_\infty\): split on good, bound the bad difference by \(2H_a\), and note \(Z_*/Z=1+O(e^{-c\beta^2})\). Thus no positive global Pfaffian or physical Gaussian replacement is assumed. Apply this transfer especially to \(|B_L|^2\) and to face chord moments.

All face orientations on this physical ensemble have \(O(\beta^{-1})\) squared chord under \(\mu\). Specifically, the section “complete fine law on the angular good event” of [all-period physical and all-AP angular law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/all_period_angular_ward.md#the-complete-fine-law-on-the-angular-good-event) compares the normalized good physical and all-AP seam densities uniformly by \(1+o(1)\) and controls the two exceptions in absolute vacuum units. The all-AP original one-face exponential insertion there bounds \(\mathbb E e^{\beta(1-\operatorname{ReTr}(U_p)/2)/2}\) uniformly, at every elementary face. On the good event this gives moments (signed exceptional part even of the exponential costs \(e^{\beta-c\beta^2}\)); on the bad event the \(\mu\) chord, a bounded function, costs \(e^{-c\beta^2}\). The face moment theorem uses \(u=.4803\) and permits \(b=.48<u\), so the full desired near-pole band is covered.

## Mark derivative

Let \(f=u\cdot B_L\) in quaternion coordinates. Only the time-zero active edges differentiate the mark. For a fixed edge \(e\), the direct term after accounting for opposite incidence is \(a_e(w_+F_+-w_-F_-)\), where \(F_\pm\) are the projected expected path-transported unit generators with the own-face derivative error. That error is \(O(\|1-U_{p_\pm}\|)\). Compare a random monotone bridge to the lexicographic reference via at most \(CL^2\) adjacent transpositions, each a conjugated elementary face. Thus \(\mathbb E_\mu|F_+-1|\le CL^2/\sqrt\beta\). Couple the two neighboring random bridges by common continuous keys plus one extra step; only that extra step needs moving to the end, hence \(CL\) face swaps, including the fixed face-prefix comparison. Thus \(\mathbb E_\mu|F_+-F_-|\le CL/\sqrt\beta\). Decompose into \((w_+-w_-)F_++w_-(F_+-F_-)\) before summing. Since \(\sum |a_e|(w_++w_-)=O(L^{-4})\), both direct errors are \(O(L^{-3}/\sqrt\beta)\). The remaining path-rotation derivative has expected absolute value bounded edgewise by \(C|a_e|m_e/\sqrt\beta\), with \(m_e=O(L^{-2})\) for these edges at depth \(\asymp L\), by the Pólya bridge load from the earlier angular proof. Since the time-zero \(\sum|a_e|=O(L^{-1})\), this gives the same \(O(L^{-3}/\sqrt\beta)\). With our chosen sign \(a_e=w_+-w_-\) on the slice,
\[
 \mathbb E_\mu V f=\sum_{\mathrm{time}\,0}a_e^2+O(L^{-3}/\sqrt\beta)\ge c L^{-5}.
\]

## Wilson and complete Majorana Hessians

Only plaquettes containing direction 1 change. With canonical orientation, the double perturbation of a face is \(U_p(s)=e^{s a_e x_e} U_p e^{-s a_f y_f}\), where \(y_f\) is the other axis moved by the fixed transverse edge into the first base. The two neighboring lexicographic reference paths differ by moving one transverse step past at most \(CL\) other steps, so \(\mathbb E_\mu\|x_e-y_f\|^2\le CL^2/\beta\). This also holds when one coefficient is zero, by defining the auxiliary axis there via the same lexicographic rules. For \(U_p=(p_0,\mathbf p)\), expand its scalar second derivative to get \(-p_0(a_e-a_f)^2-2a_ea_f[p_0(1-x_e\cdot y_f)+(x_e\times y_f)\cdot\mathbf p]\) up to the orientation sign of the last term. Consequently its magnitude is bounded by \(C[(a_e-a_f)^2+|a_ea_f|(\|x_e-y_f\|^2+\|\mathbf p\|^2)]\) by Cauchy. Summing over faces and multiplying by \(\beta\) gives
\[
 \beta\mathbb E_\mu |V^2 E|\le C(\beta L^{-6}+L^{-2}).
\]
This captures the smooth time-direction Fisher test, not an equal-time independent-link change.

On good fields \(G=D_m^{-1}=B^{-1/2}C_0 B^{-1/2}\) with \(\|C_0\|\le1\) and \(B=\theta W+c/\beta\) from the native positive accretive form. Each site Green matrix element of \(G\) is \(O(1)\) by heat domination and the bounded diagonal of \(B^{-1}\). The derivative \(D''\) consists of bounded finite rank hoppings with coefficients \(O(a_e^2)\); thus \(|\operatorname{Tr}(G D'')|\lesssim L^{-4}\). For \(D'\), use \(M\) diagonal with the maximum incident \(|a_e|\) at each site, including site multiplicity. Then \(D'=M^{1/2}C_1 M^{1/2}\) with bounded sparse \(C_1\) (zero rows at \(M=0\)). By Schatten Hölder,
\[
 |\operatorname{Tr}(G D'G D')|\le C\|M^{1/2}G M^{1/2}\|_{\rm HS}^2
 \le C\|M^{1/2}B^{-1}M^{1/2}\|_{\rm HS}^2.
\]
Indeed write \(S=B^{-1/2}M^{1/2}\) and bound \(\|S^\dagger C_0 S\|_{\rm HS}\le\|S\|_4^2=\|S^\dagger S\|_{\rm HS}\). The positive last matrix has trace \(O(\sum_e |a_e|)=O(1)\). Its operator norm is \(O(L^{-2})\): the restriction of the \(B^{-1}\) kernel to \(O(L^4)\) sites has operator norm \(O(L^2)\), by integrating the mass-damped restriction of covariant heat with bound \(\min(1,C L^4[(1+t)^{-2}+N^{-4}])\) (scalar heat entry domination, Schur test), then using \(M=O(L^{-4})\). The torus constant term integrates to \(O(\beta L^4/N^4)\). Thus the full log-Pf Hessian is \(O(L^{-2})\) on good configurations, with no artificial decoupling of time or sites.

On bad configurations the smooth definition gives a uniform bound \(C N^4(1+\beta^4)\) for \(|V^2\log H_*|\): take \(A=D_m^\dagger D_m\), use the trace derivative formula \(\operatorname{Tr}\ell_a'(A)A''+\sum_{ij}(\ell_a')^{[1]}(\lambda_i,\lambda_j)|A'_{ij}|^2\) in an eigenbasis, and the operator bounds on \(A',A''\) from nearest-neighbor degree and bounded \(a_e\) (the generator axes are invariant along this flow). The derivative quotient of \(\ell_a'\) is bounded by \(\|\ell_a''\|_\infty\), including repeated eigenvalues. The \(N^4=e^\beta\) factor is absorbed by the bad-event \(e^{-c\beta^2}\) in \(\mu\). This gives a Fisher bound with the full native fermion determinant on good histories and uniformly negligible exceptional weight.

## Fisher lower bound and scope

Set \(\rho=d\mu/dU\). Haar divergence zero gives exactly \(\mathbb E_\mu(V\log\rho)^2=-\mathbb E_\mu V^2\log\rho\) and \(\mathbb E_\mu V f=-\mathbb E_\mu[f\,V\log\rho]\). Cauchy–Schwarz on this temporary positive law yields
\[
 \mathbb E_\mu |B_L|^2\ge \mathbb E_\mu f^2
 \ge \frac{(\mathbb E_\mu V f)^2}{\mathbb E_\mu(V\log\rho)^2}
 \ge c(\beta L^4)^{-1},
\]
using \(\beta L^{-6}+L^{-2}\lesssim\beta L^{-6}\) and \(L^2/\sqrt\beta=o(1)\); both hold at \(L=\lfloor\beta^{1/5}\rfloor\). Transfer \(|B_L|^2\) back by the bounded observable comparison, with error exponentially below the stated polynomial signal. The original normalized angular quotient with the existing numerator is therefore \(O(L^{-1}+L^4/\beta)=O(\beta^{-1/5})\) at this choice of \(L\). This closes the previous native spin-packet *equal-time* variance supplier at the physical seams. It is not a kinetic half-density commutator estimate or a separated \(N/3\) inference. At the unsmeared fermion endpoint one cannot infer a small relative fermionic conjugation from this angular quotient. The tuned history and X3 stay open.

The reference-axis invariance was independently exercised in 1,152 exact quaternion derivative checks. The variance bound is analytic and uses the original normalization above.
