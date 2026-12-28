# From compact rotations to the angular boost law

[Direct result](LocalBounds/CircularGap.lean#L24) · [Compact separation version](LocalBounds/CircularGap.lean#L63) · [Euclidean shell construction](EUCLIDEAN.md) · [Replay](REPLAY.md)

The angular primitive in Appendix B.3 of [Xu v2](https://arxiv.org/abs/2612.20720v2) needs a boost weight and two relations involving the differential on test forms. This step derives them at every real rapidity from a compact circle action on the tests and the finite tensor orbit of each field.

## Physical inputs

Fix a normalized spinor. Write $B$ for the finite space of test one-forms, $E$ for the scalar tests, $d:B\to E$ for the transposed differential and $w\in E$ for the distinguished evaluation. At a fixed direction the [ray data](LocalBounds/CircularLines.lean#L44) identify the same finite list of angular field coefficients with a linear map $X:B\to V^n$.

The [compact hypothesis](LocalBounds/CircularTensor.lean#L27) asks for unitary circle actions $L$ and $R$ on these test spaces. For $r=e^{i\theta}$ they satisfy
$$
 dL_r=R_r d,\qquad R_r w=w,\qquad
 A_z(i\theta)X_k(b)=e^{2i\theta} X_k(L_r b).
$$
Here $A_z$ is the complex rapidity action constructed from the given field representation. The hypothesis concerns every coefficient of this one table. It includes no uniform estimate on its size.

## What is continued

[ComplexLab](LocalBounds/ComplexLab.lean) expands the orbit of each field into finitely many real weights. Each exponential has a unique entire extension. On real parameters this yields the given boost. [EuclideanPeriod](LocalBounds/EuclideanPeriod.lean) identifies the action at $2\pi i$ with the spin center, so each coefficient above is even.

The map $u\mapsto e^{-2u}A_z(u)X$ is entire when tested by any algebraic linear functional. [EntireFields](LocalBounds/EntireFields.lean) and [EntireTuple](LocalBounds/EntireTuple.lean) prove that a linear constraint holding on the imaginary axis then holds for every complex $u$, by testing in the quotient by the constraint space. Only the finite test spaces need coordinates. The proof uses no topology on $V$ or analytic continuation of products of unbounded operators.

[AngularConstraints](LocalBounds/AngularConstraints.lean) includes a scalar coordinate for the fixed evaluation and scales the witness for the adjoint equation by the conjugate when checking linearity. At circle parameters unitarity gives the adjoint through the inverse. [CircularBoost](LocalBounds/CircularBoost.lean#L48) now gives, for each real $t$, linear maps $L_t,R_t,S_t$ with
$$
 dL_t=R_t d,\qquad dL_t^*=S_t d,\qquad R_t w=w,\qquad
 A_z(t)X_k(b)=e^{2t}X_k(L_t b).
$$
The existence proof selects these maps separately at each $t$. It makes no unitarity claim on the real axis.

The resulting [field law](LocalBounds/CircularLines.lean#L85) supplies the earlier stabilizer input. The realization of the compact action, the scalar charge relation, the Ward measurements and the short-distance expansions remain physical requirements. The conditional gap and the status of H1 and U1 are unchanged.
