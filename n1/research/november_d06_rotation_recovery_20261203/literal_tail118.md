# R118: compatible source projection and literal residual hard budget for adaptive two-cut truncations

Issue #300 / PR #303, D06 original Wilson–Majorana only, human Renko6626, native Dot root, input c5a0efe50f2e144f13e988c85ecbed6ff0004178, frozen acceptance 496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex. Same strict inner negative subpole, even all-AP \(K_{\rm cal}=1,\beta=4\log N\), \(r=2\kappa\) compact near 1/4. This supplies the literal residual of an adaptive two-cut source **conditional on the finite-approximant hard theorem and a verified weighted raw tail**. It does not assume a bounded exact inverse-electric conjugate or high-gap undressed source.

## 1. Actual coherent polynomial realization and compatibility

Pins: all_slab_majorana_transfer.md e43f6139774cd87ca54f764fa8f9705667c8726c (2)–(9); source_transfer_theorem.md 75324f1cb1179284b54652d2eb2dc8f16e2087a5 (8),(18)–(24); E14 covariant_translation_stress_dec09.md c0622959cf28b586e86b71bf18abdea4ca146998 (29)–(31); reverse117.md a48f29d6d76e4d931a4ffdf4d8e7053cc01b362a; flip117.md 2f262908c32852321d5754cd941755124641bc73; compatible_mixed117.md 9aff0a1897561658168b71f0e4b404e18952a2f1. The literal reverse H† outer is compatible. Write \(C=vF_\kappa\) for the **site density**, distinct from charge matrix \(C_{ch}\). Retain original partition, AP seam, physical projector and actual chronological order.

An odd linear coherent mark \(A=u\cdot\psi+v\cdot\bar\psi\) (absorb \(r^{-1/2}\) in the coefficient rows) has exact map
\[
 C[A]=c_u C+C c_v^\dagger,\quad
 a_A=C^{-1}C[A]=C^{-1}c_u C+c_v^\dagger,\quad
 b_A=C[A]C^{-1}=c_u+C c_v^\dagger C^{-1}.
\]
Here \(c_u=u c,\ c_v^\dagger=v c^\dagger\), using generator columns. The actual native identities \(BcC=rCc-CA_{pair}^\dagger c^\dagger\), \(CBc^\dagger=rc^\dagger C+A_{pair}cC\) (R116 Eq.(8), flip117 Eq.(11)) imply that any linear polynomial raw \(a=\alpha c+\delta c^\dagger,\ b=\alpha'c+\delta'c^\dagger\) is realized by actual coherent marks:
\[
 (u,v)=(\alpha B/r,\delta+\alpha A_{pair}^\dagger/r),\qquad
 (u',v')=(\alpha'-\delta' A_{pair}/r,\delta' B/r).
\]
These are finite-range coefficient operations with one-hop enlargement and fixed extra degree. The two-site kernel \(C_t a(U_t)K b(U_{t+1})C_{t+1}\) is thus a genuine ordered odd coherent pair, including the correct original chronological sign and gauge coefficients on their own clock. Each path has only a fixed number of contracted endpoint spin/color fields even if its support extends a distance \(\ell+O(1)\). Restore the temporal parallel transports and complete color contraction to make each source invariant; no projector between charged odd factors.

For any quadratic Grassmann form \(Q(J)=\lambda^T C_{ch}J\lambda/2\), take the charge-selfadjoint representative \(J^\sharp=J\), \(J^\sharp=C_{ch}^{-1}J^T C_{ch}\). Put
\[
             J^\natural=\gamma_5 J^\dagger\gamma_5.
\]
The actual real unitary skew \(C_{ch}\) has \(C_{ch}^2=-I\), \(\gamma_5^\sharp=\gamma_5\). Taking the adjoint of \(J^T C_{ch}=C_{ch} J\) and multiplying by \(C_{ch}\) gives \(\bar J C_{ch}=C_{ch}J^\dagger\); hence the adjoint preserves charge selfadjointness. Natural is a conjugate-linear involution on this class, whose fixed points are precisely the R78 compatible real affine directions. On the Grassmann polynomial, natural is coefficient conjugation followed by \(\lambda\mapsto L\lambda\), \(L=C_{ch}^{-1}\gamma_5\), since \(L^T C_{ch}=C_{ch}\gamma_5 C_{ch}\).

In the pinned spin basis \(\gamma_\tau=\operatorname{diag}(I,-I)\), \(\gamma_s=\left[\begin{smallmatrix}0&i\sigma_s\\-i\sigma_s&0\end{smallmatrix}\right]\), \(C_{ch}=\left[\begin{smallmatrix}0&\epsilon\\\epsilon&0\end{smallmatrix}\right]\), \(\epsilon^2=-I\), \(\gamma_5=\left[\begin{smallmatrix}0&I\\I&0\end{smallmatrix}\right]\) (overall sign immaterial). Therefore \(L=\operatorname{diag}(-\epsilon,-\epsilon)\) and in \(\lambda=(\epsilon\bar\psi^T,\psi)\) both coherent columns transform by \(E=-\epsilon\), preserving their types and chronological order. On occupation-basis CAR this is antiunitary coefficient conjugation followed by a real exterior-power spin rotation (transpose to match generator convention), sending both \(c,c^\dagger\) columns to \(Ec,Ec^\dagger\). The actual B is real spin-scalar, and all three actual \(A_{pair}\) spin blocks obey \(E^T\overline{(i\epsilon\sigma_s)}E=i\epsilon\sigma_s\). Thus the actual positive Gaussian C (pure-annihilation exponential, exterior power and adjoint) and real gauge-only K are invariant. The genuine left/right source map intertwines natural with this antiunitary. Raw polynomial bandwidth, support, norm and coefficient weights are preserved. This is not OS reflection and does not assert a sign for the original signed Fourier covariance.

Apply \((J+J^\natural)/2\) only to the complete chronological color-contracted quadratic term. This is **one compatible real direction** of rank at most twice the original fixed rank, realized by up to two raw kernels whose members need not individually be compatible. When approximating an original compatible source, symmetrize both retained and discarded parts to retain the exact full source. For isolated subcomponents first take their compatible projection, then add projections for the full compatible source. A finite-approximation hard theorem bounding real/imaginary ordinary cut forms and their literal contacts extends to this projection by finite linear combination.

## 2. Literal residual in the original hard time Fourier series

Let a real compatible \(O_x=P_x+R_x\) be written as a retained finite path polynomial P and discarded raw anchored path sum R. Require for each needed fixed m
\[
 \sum_{\alpha\ {\rm discarded}}w_\alpha(1+\ell_\alpha)^m
 \le C_m\operatorname{poly}(\beta)\delta_\beta,\qquad
 \sum_{\alpha\ {\rm all}}w_\alpha(1+\ell_\alpha)^m
 \le C_m\operatorname{poly}(\beta).                              \tag{1}
\]
Here \(w_\alpha\) includes scalar NB and bounded local endpoint factors. It suffices \(\delta_\beta^2=O(N^{-3-\eta})\), fixed \(\eta>0\). The independent adaptive two-cut theorem candidate supplies \(e^{-.60\beta}\), subject to review; the following hard-time argument also works for \(e^{-.39\beta}\).

Uniform original pointwise 1/2-mark moments for each fixed-rank endpoint source use actual PR53 f2f17d338387bba7ef075c905fcffe116fae9151 (1)–(5), tag_free_log_gibbs.md 5d2fb1f339f1f0f5cae7913395114915e1812569 (10)–(15), R78 69cec95f49d52927e6a12e564e7cd27e2de68d43 and R111 9860c490d9bef8ee1f227e0c0df65e2b463c5a9b: on good fields use actual inverse norm \(C\beta\) and fixed-rank minors; bad fields use undivided fixed-order comass. Constants depend on the fixed rank and sup coefficient, not the positions of the endpoint fields. Center R by its own original mean. By (1), the true residual pair moments (including all reflected and overlap partners) cost polyβ \(\delta_\beta^2\) pointwise.

R reads a fixed number of clock slices even as spatial diameter grows. Let \(Q_L[R^\circ]\) be its genuine fixed-width padded native kernel, with actual reflected adjoint \(Q_L[R^\circ]^*\). Absolute path convergence defines the actual literal insertion at finite volume; no compressed transfer or extra color projector. In the original injective physical transfer X write \(\lambda_i>0,\ p_i=\lambda_i^N/Z\) and intrinsic **entries** \(a_{ij}=(\lambda_i\lambda_j)^{-L/2}Q_L[R^\circ]_{ij}\). Choose fixed \(t_0>L+1\) with both arcs separated. The two actual positive reflected squares imply
\[
 \sum_{\lambda_i\ge\lambda_j}p_i q^{t_0}|a_{ij}|^2,\quad
 \sum_{\lambda_i\ge\lambda_j}p_i q^{t_0}|a_{ji}|^2
 \le\operatorname{poly}(\beta)\delta_\beta^2,\qquad
 q=\lambda_j/\lambda_i.
\]
Resolve ties by a fixed ordering; both orientations are needed. No global norm of the intrinsic matrix is inferred. For hard \(u=2\pi k/N,\ z=2-2\cos u\ge c_*>0\),
\[
 \left|\sum_{t=t_0}^{N-t_0}e^{-iut}q^t\right|
 \le 2q^{t_0}/|1-q e^{-iu}|
 \le C_{c_*}q^{t_0}
\]
since \(|1-q e^{-iu}|^2=(1-q)^2+qz\ge\min(1/4,c_*/2)\); holds also q=1. The actual separated same-source trace arcs pair \(p_i q^t a_{ij}a_{ji}\) and the corresponding return at \(N-t\). Weighted Cauchy–Schwarz in the two true reflected norms pays the finite Fourier sum over separated clocks by polyβ \(\delta_\beta^2\). The finite number of close-clock values use true literal overlap moments, not separately dressed powers. Consequently the **local in space original hard Fourier series**
\[
 \left|\sum_{t=0}^{N-1}e^{-iut}\langle R^\circ(t,0)R^\circ(0,0)\rangle_{orig}\right|
 \le\operatorname{poly}(\beta)\delta_\beta^2                      \tag{2}
\]
has no N loss, no inverse-electric residual, no false original Fourier positivity.

## 3. Full transverse Parseval and true positive compatible gauge comparison

Use the genuine R78 positive \(\mu_r\) (not its fictitious transfer). Each projected compatible fixed-rank endpoint term has a real affine first-log derivative. Pair covariance splits, by compatible_mixed117 §1, into the positive-law covariance of these first derivatives, actual crossed second-log loop and superpoly error. Apply to P,R,O by real linearity; uniform fixed-rank derivative and comass bounds allow the weighted absolutely convergent path sums, with comparison errors multiplied by the coefficient weights. Each direction used in the comparison is individually a fully color-contracted **compatible projection** before summing, not a general incompatible raw odd mark.

On good fields the true direct loop \(-\frac12 {\rm Tr}(D^{-1}J_\alpha D^{-1}J_{\alpha'})\) is bounded by Combes–Thomas using the actual finite endpoint sets. For terms at x,y with reaches \(\ell,\ell'\) and weights w,w',
\[
 |L_{\alpha\alpha'}(x,y)|
 \le ww'\operatorname{poly}(\beta)
      e^{-c(d(x,y)-\ell-\ell'-C)_+/\beta}+ww'\,\mathrm{sp}.
\]
On bad fields apply the same undivided/compressed comparison/Markov bound. Summing the four-dimensional displacement row costs at most polyβ \((1+\ell+\ell')^4\), by interior-ball cardinality and exponential outer shells (wrap only reduces count). By (1) R-R has row polyβ \(\delta_\beta^2\)+sp; P-P and O-O have row polyβ. Affine labels are independent even at coincidence, so the true direct log-loop contacts are included.

The positive law real \(f_R\) has Fourier covariance nonnegative at every (u,p). Complete even source labels are periodic, including all spin seams. Exact spatial orthogonality and (2) give
\[
 V_s^{-1}\sum_p\widehat C^\mu_{RR}(u,p)
 =\sum_t e^{-iut}{\rm Cov}_{\mu_r}(f_R(t,0),f_R(0,0))
 \le\operatorname{poly}(\beta)\delta_\beta^2+\mathrm{sp}.
\]
Each restricted p sum is bounded by the full one. If P has the actual original absolute hard transverse soft bound polyβ W³ for \(W\ge c/N\), its positive representative does too, using P-P direct-loop row and soft-mode count. By positive Fourier Gram Cauchy–Schwarz and integrated Cauchy, P-R cross is at most
\[
 (\operatorname{poly}(\beta)W^3)^{1/2}
 (\operatorname{poly}(\beta)\delta_\beta^2+\mathrm{sp})^{1/2}
 \le\operatorname{poly}(\beta)W^3.
\]
Add O-O direct-loop and comparison errors, uniform per-p polyβ, to obtain the actual original literal hard bound for O. A direct mixed error O(δβ) is insufficient at W≈1/N: it is PSD of the real representatives, not original Fourier positivity, that permits the squared tail.

The sharpened adaptive cutoff \(e^{-.60\beta}\) also permits the independent direct fallback by full four-dimensional Parseval: true R78 real representative satisfies \(|f_R|\le\operatorname{poly}(\beta)\delta_\beta\) from its uniform fixed-rank trace-polynomial derivative bound and (1). Thus at ANY fixed u the normalized transverse covariance sum is bounded by \(N\operatorname{Var}_\mu f_R\le\operatorname{poly}(\beta)N^{-3.8}\), even without (2). The hard geometric argument gives the sharper \(N^{-4.8}\) and also works for a weaker cutoff. See separate review for details.

No physical nonzero soft angular/H3, noncontact Ward, complete E14 or D06 acceptance follows from the residual lemma itself. All estimates at each common real mass, centering before averaging; no G, score or route change.


## 4. Exact and strict finite replay

Native cloud Lean 4.36/mathlib `lake env lean -t0 -DwarningAsError=true [absolute]/r118_research/LiteralTail118.lean` exited 0: eight algebraic declarations, standard propext/Classical.choice/Quot.sound or fewer, no sorryAx. `python3 -I -B r118_research/verify_literal_tail118.py` exited 0: 60 compatible/involution (including two-slice) matrix checks, 88 exact finite spin-Gaussian CAR and coherent recovery checks with actual spin matrices, 360 finite forward geometric arc checks (including ties), 20 positive Gram/spatial Parseval checks. Independent review and separate exact checker are attached; they do not formalize the original path-integral estimates.
