# A short gauge scalar with a moving complex density

[Proof and scope](PROOF.md) · [Lean entry point](TargetLocalNoise/Marked.lean) · [Verification](RECEIPT.md)

This packet treats the noise, the differentiated density and the extraction in [Local §2](../overlap_adjoint_20261205/overlap_division_local_dec24.md#L300-L380). It starts with the [deterministic Ward calculation](../target_local_ward_20270103/README.md). The new estimate is for one integral of a product on the same sample space. It controls the value and all six orders of derivatives up to the boundary of the closed ball. It allows disconnected regions on which the complex density is nonzero.

For \(F=f\circ\rho\) in the link chart, let
\[
R(z)=\int Q_\omega(z) F(A_\omega(z))\,d\mu(\omega).
\]
Let \(M\) control the first six derivatives and the value of \(F\) along the specified radial segments. Let \(B\) bound \(|Q(0)|\), let \(V\) control the variation of the density and let \(aK\) measure the field and derivative errors, with \(0\le a\le1\). Use one nominal response \(T\) of norm at most \(C/L\), constant up to \(C/L^2\) on the lifted patch, with \(0\le C\le L\), \(L\ge1\). Write
\[
 b\ge\int B\,d\mu,\qquad j\ge\int (B+V)K(1+K)^5\,d\mu .
\]
Under the [sample hypotheses](TargetLocalNoise/Weighted.lean) and the measurability conditions in [measured_bound](TargetLocalNoise/Estimate.lean), a common bound on the seven norms is
\[
  2916\,M\left((720 C^3+2 C^2)b/L^3+5048\,a j\right).
\]
Only the origin mass \(b\) enters the leading term. The result includes integrability of the sample derivatives and the exact integral formulas for the derivatives within the closed ball. The seventh derivative and the vanishing of the Hessian on affine pairs are not used.

## Ways to apply the proof

* [rows_gaussian](TargetLocalNoise/Rows.lean) starts with an invariant scalar on the original gauge fields, an edge patch in a lifted interval in each relevant direction and two finite response arrays. It bounds the moments using only individual Gaussian laws. The choice of the coordinate giving a polynomial majorant may vary with the field.
* [scheduled](TargetLocalNoise/Scheduled.lean) keeps a separate bound on the origin mass. It gives a quantitative inverse logarithmic error with a moving roster and polynomial buffer costs. [zero_scaled](TargetLocalNoise/Uniform.lean) gives the scalar limit for every admissible moving lower argument.
* [Six.extract and marked](TargetLocalNoise/Marked.lean) separate the constant after the common integration. Centering keeps the same bound. The exceptional term keeps its actual mask. Summation uses the supplied coefficient weights at one specified label.

The proof still needs the chart domain, response rows, Gaussian and density estimates of the actual renormalization step. It supplies no vacuum lower bound, no smallness estimate for the missing exceptional histories and no construction of the common physical array. No score change is proposed.

[Work claim](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1639#issuecomment-8312837858) for [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), adjoint overlap. Guo Shaoyang (@guoshaoyang-pku) with OpenAI GPT-6.3 Astra and Gemini Neon research cross-checks on public inputs.
