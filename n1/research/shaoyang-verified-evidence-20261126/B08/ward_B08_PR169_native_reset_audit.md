# B08: PR169 identifies the native reset definition, not the two interacting faces

Read-only authenticated [SUSY #169 head 69817edb W6 README](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/69817edb34551be6eaee49055c539f87a946ddbd/n1/research/october_route_20261125/w6_two_parameter_shooting/README.md), Git blob `73dd97512332f2e314a3593f1878b26fb5b238bd`. This changes the earlier source audit: the native conditional scalar reset convention is now explicitly linked to [October Reset.lean](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/UVNext/COUPLING_RESET/Reset.lean#L64-L65). It is **not** the optional orthogonal Haar projector or a flat Hessian.

## Actual convention and derivative-free face test

For prescribed flag-free probe V and actual pushed body H on a given level, define (C(x)=\log H(x,1)-\log H(x,V)), (ell=\mathrm{leg}(V)), and (A(x,d)=\mathrm{add}(V,x,d)). The checked source residual is
$$
 F^\beta(x,d)=(b(x)+d)\ell+\mathrm{background}(V)+A(x,d)-C(x).
$$
The reset output is (B(x)=b(x)+d_*(x)), where (d_*) is the zero on the verified trial interval and (b=\mathrm{base}_\beta). This is an exact **extraction specification**, but not a proof that positive H, required V and (ell), response gain, predictor brackets and solved trial admission are known for the actual compact Wilson–Majorana source histories. W6 §5 explicitly leaves I1–I4/P1–P3 unproved; §6 is a constructed-residual/flow fixture.

For one such admitted reset on a source face, if a target T has (d_T=T-b(x)) inside the validated correction interval, then strict monotone gain gives the exact sign correspondence
$$
 B(x)<T \Longleftrightarrow F^\beta(x,d_T)>0,
 \qquad B(x)>T \Longleftrightarrow F^\beta(x,d_T)<0.
$$
Thus the shortest fit into a B08 increasing face certificate is a strict uniform positive lower bound of the residual at (T_--b(x)) across the left face and a strict uniform negative upper bound at (T_+-b(x)) across the right face, both on the actual same history with the prescribed V, log-body contrast and all correction terms included. It avoids evaluating the exact zero numerically; strict positive gain and solve/admit hypotheses are still needed. If a target lies strictly outside an already certified output range (b\pm r_\beta), the coarse bracket itself certifies that face. Neither test supplies an across-scale terminal map absent the actual sequence of resets.

## Cross estimate: trial correction versus bare physical input

W6's useful triangularity is (\varepsilon_{\beta\mu}=0) with respect to the *trial output* (d_\mu), fixing the whole incoming parameter x: the trial soul's body is one. It says nothing about varying the original physical bare mass (m) in x. The pushed body includes the incoming fermion factor and can vary with that bare mass. Likewise (A), and the base (b), may vary. The W6 opposite cross constant enters the actual mass branch budget (|F^\mu(x,0)|+\varepsilon_{\mu\beta}r_\beta\le(1-\lambda_\mu)r_\mu) even when no small cross-product condition is needed for the triangular trial solve.

For fixed V and (ell), a direct sufficient across-input modulus is
$$
 |B(y)-B(x)|\le |b(y)-b(x)|+
 \frac{|\ell|\,|b(y)-b(x)|+|A(y,d_*(x))-A(x,d_*(x))|+|C(y)-C(x)|}{\mu_\beta},
$$
by the checked posterior bound. With differentiable suppliers in a single admitted chart, one can instead use
$$
 \partial_m B=\frac{\partial_m C-\partial_m A+(\partial_d A)\partial_m b}{\ell+\partial_d A},
$$
where the partial (\partial_m A) holds the correction d fixed and the denominator is the true trial gain. The exact physical input log-contrast derivative, when the positive first-lift body applies, is the difference of the two *same-law* normalized mass-score expectations at 1 and V, including any actual mass dependence of the kernel/reference. A single-point score bound, triangular trial property or a Haar projection with unrelated remainder does not furnish this quantity. This is distinct from the physical-root mixed Jacobian (B_\beta H_m-B_m H_\beta), needed when proving uniqueness of fixed output along the actual Ward zero (H denotes the Ward numerator there, not the pushed body above). For existence only the strict residual face enclosures suffice once same-source overlap is independently certified.

No actual flag-free probe instance or corrected contrast values were furnished on the N48 or 144→48→16 Wilson–Majorana histories here. No official score or physical face result.


## Additional proof and provenance checks

Independent replay of the written abstract proof agrees with the weighted monotonicity bound, its one-zero-cross triangular limit, and the face signs. For the triangular actual trial at fixed input \(x\), a componentwise posterior obtained directly from the two scalar gains is
\[
 |d_\beta^*|\le |F^\beta(x,0)|/\mu_\beta,\qquad
 |d_\mu^*|\le
 \frac{|F^\mu(x,0)|+\varepsilon_{\mu\beta}|F^\beta(x,0)|/\mu_\beta}
 {1-\lambda_\mu}.
\]
This can improve the coarse second residual charge \(\varepsilon_{\mu\beta}r_\beta\) **after** having an admitted bracket; it cannot certify that bracket or change its domain. The continuity and fixed-input scalar uniqueness statements do not by themselves supply an interacting inverse across different admitted physical histories.

The positive mass slope \(z_{-,k}L_k>0\) in the present hypotheses does not imply expansion above 1. The radius relation does give the exact positive face margin provided the next input is admitted; for a pre-existing upper cap \(r_{\mathrm{cap},k+1}\), the containment check is
\[
 z_{-,k}L_k\,r_{\mathrm{cap},k+1}\ \ge\ 2(\rho_k+\sigma_k).
\]
This is a separate invariant, not a consequence of multiplication by \(L_k\ge3\). The reviewed W6 head does not carry the cited N14/ROUTE premises as companion files at the relative locations invoked; pin the matching text and verify its imported S2/H4 contracts before applying the assembly step. This observation is about the exact PR snapshot, not an assertion that the notes do not exist elsewhere.

### Recovered exact prerequisites and the incoming/outgoing interface

The missing relative links can be made reproducible without copying or guessing their versions. The [historical N14](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/14_coupled_shooting.md#L154-L178), blob e8eda6f729a8b0ac8f3c9a746864160d9a82f76c, and [ROUTE Proposition P](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/ROUTE.md), blob afa5de471f474bf3beb66b2f3694ff5f44965bc6, were independently recovered and verified.

- Correct W6's opening description of H4: the **input** \(Q\) has \(\mathrm{Surface}_{k+1}(Q,X)\), and the **output** \(T\) has \(\mathrm{Surface}_{k}(T,X)\). The actual H4 also requests all compact windows, Lives at both levels, and a Relays witness. S2 separately needs H3, the initial exact-coordinate surface; continuity and restriction rules S-i/S-ii are not obtained from the W6 scalar fit.
- Make the effective meaning of W6 I4 explicit. Trial acceptance/continuity plus two fitted scalar residuals is not a coefficientwise equality with the physical push. Relays requires original exact body remainder/shape matching and soul/source matching, or a directly verified equivalent statement. Do not treat W5 class membership as this equality.
- ROUTE P gives a positive **first push body** and a normalized body-one soul only under its signed orientation/reality, accretivity, small Gaussian correction, incoming positivity and nonzero-kernel hypotheses. It does not certify the final fully integrated signed quantity or an entire trajectory.
- Keep the bare coupling units identical: the N14 convention \(\beta=g^{-2}\) and \(s=3/(4\pi^2)\) cannot be compared directly against \(\beta_W=4/g^2\). Under a conversion multiply the full coupling part, including \(\alpha,s,\delta,r_\beta\), bracket coordinates and target, by four. Mass terms are not rescaled by that conversion.

This source readback makes the conditional theorem executable as a checklist, not an interacting supplier of H1–H4.
