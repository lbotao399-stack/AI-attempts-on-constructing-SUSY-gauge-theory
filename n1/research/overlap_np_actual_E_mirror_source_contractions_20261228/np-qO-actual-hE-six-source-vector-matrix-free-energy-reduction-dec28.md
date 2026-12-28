# Matrix-free actual h_E source-vector stationary reduction at order epsilon²

Same original h_E definition and E-mirror affine source, literal original stationary gauge program, primary November PDF blob 693327be07b624cd7c98344da10f6c6bab533fbb at commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02, (8.36)-(8.37),(9.22). This removes the need to compute the entire dense second derivative of the coarse Hessian; it retains the actual inverse and all original paths. Neither this reduction nor the signed direct local fixture is a completed h_E.

At the matched pure mirror Cartan background, all self-dual clover vectors L_i vanish exactly (including the sine). In unit angular color coordinates define \(v_{i,c}(B)\) as the complete real linear tangent covector of the clover row L_i in the color c, represented by the actual Euclidean bond metric, with the factor 2 from physical color convention separated as in the earlier source Hessian note. Then the literal source Hessian is \(8/t_s² \sum_{c}(v_{1,c}v_{1,c}^T-v_{2,c}v_{2,c}^T)\). Its contraction against actual stationary K_s(B) is therefore exactly a difference of six quadratic energies at the same affine background, i=1,2 and three unit colors, with the actual corresponding profile/root. Each v(B) is supported on the finite actual clover paths and gauge horizontal because the variation of a covariant clover under a gauge tangent is its adjoint action on L=0. This avoids treating charged affine terms as ordinary diagonal Fourier multipliers; the v_r are the literal rooted quaternion finite stencil derivatives.

For each v(B) write the quadratic problem in the original compatible chart with fixed coarse external tangent v:
\[
 \mathcal E(B)=\min_x\big[\langle x,K_f(B)x\rangle+
       \kappa\|v(B)-J(B)x\|²\big]
 =\kappa\|v(B)\|²-d(B)^T A(B)^{-1}d(B),
\quad A=K_f+\kappa J^TJ,\quad d=\kappa J^Tv .
\]
The exact stationary gap or true gauge-completed inverse is the one supplied for the original chart. The prior gauge-vertical reduction can be used with the actual moving quotient if justified, but here the actual fixed compatible real coordinate finite Hessian is sufficient; quotient-null directions do not change the minimum. Different genuine coordinate choices for tangent x change its metric, not the energy. Use Taylor coefficients (no factorial convention ambiguity) \(A=A_0+\epsilon A_1+\epsilon² A_2+\cdots\), similarly d and v. Let
\[
 A_0 x_0=d_0,\qquad f_1=d_1-A_1x_0,\qquad A_0 x_1=f_1.
\]
Then the exact mixed coefficient is
\[
 \mathcal E_2=\kappa(2\langle v_0,v_2\rangle+\|v_1\|²)
  +\langle x_0,A_2x_0\rangle-2\langle d_2,x_0\rangle
  -\langle f_1,A_0^{-1}f_1\rangle.
\]
Proof by expansion of the stationary quadratic value or completing the square at x0: linear and second-order displacement terms multiplied by \(A_0x_0-d_0\) vanish, and the remaining first-displacement terms give −f1^T A0^-1 f1. Thus the physical target h_E is the signed sum of six such scalar quantities, times 8/t_s², using the literal affine b=t_s/4. The only actual inverse solves required by this energy calculation are the flat A0 solve and the first curved forcing solve, not the second-order tangent solve or the dense K_s(B) matrix. In particular the cubic exchange-like term is a true nonpositive energy correction per v, while the E difference has both signs and no sign estimate follows merely from the negative sign.

This formula includes the full first- and second-background derivatives of v, J and K_f. A matrix-free implementation evaluates \(\langle x_0,A_2x_0\rangle\) by the literal direct mixed Hessian along the six flat stationary response fields, exactly the type tested in the newly computed first-step local fixtures. It evaluates d2 by the complete mixed predictor rows and actual source-stencil v_r. The source v0 is a finite stencil, not the single periodic mode used in the fixtures; hence the true x0 is its full flat Fourier synthesis (or actual finite residue inverse). At a charged affine background, the forcing f1 carries magnetic translation/momentum derivative terms. One cannot replace the actual local source by just the one verified mode or use a common diagonal p block for f1. Use the original gauge-completed finite chart, true support moment estimates and original actual recent-level classical joint action. This formula makes the next computational problem a finite number of source-specific scalar quadratic forms, but actual full selected inverse and mixed action entries are still required and no physical sign or nonzero correction is asserted.

## Independent audit
Independent 944_ward_math: narrow ACCEPT six-source-vector exact h_E energy reduction. L=0 source Hessian is signed rank-six covectors, horizontal via clover covariance. E2 stationary expansion exactly κ(2v0·v2+||v1||²)+x0ᵀA2x0−2d2ᵀx0−f1ᵀA0⁻¹f1, Taylor not derivative. Actual fixed compatible chart/gauge-completed inverse required; moving v/J/K_f and full source Fourier synthesis, charged magnetic forcing mixing retained. Signed difference means negative exchange does not prove h_E sign/value.
