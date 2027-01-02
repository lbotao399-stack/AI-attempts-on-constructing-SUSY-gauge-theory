# From the lifted patch to the integrated response

The target is the estimate for a single old scalar in [Local §2](../overlap_adjoint_20261205/overlap_division_local_dec24.md#L300-L380), before any sum over exceptional histories. All derivatives are real, including derivatives of a complex density. Use operator norms throughout. At order zero use the norm of the value. The estimate below retains the original probability or integration law and never divides by the density or its integral.

## 1. Domain and response

Take a finite dimensional real normed space \(E\), a lattice of period \(N>0\), the three-colour link coordinates of [Local Ward](../target_local_ward_20270103/README.md), a chart \(\rho\) in the sense of that packet and a scalar \(f\) on the group-valued fields. Put \(F=f\circ\rho\). Use its patch law at identity on \(P\), a lift of \(P\), and \(f(1)=0\). Suppose the nominal linear map \(T\) satisfies
\[
  \|T\|\le r,\qquad 0\le r\le1,\qquad
  {\rm Oscillation}(P,T,s),\quad s\ge0.
\]
The oscillation condition permits subtraction on \(P\) of a field constant by colour and link direction with residual norm bounded by \(s\) times the input norm. At zero the first derivative vanishes. The Hessian kills such constant directions in either argument, including the terms from directions that vanish on the patch. The Ward estimates need only the stated patch law in the chart. For a globally gauge-invariant scalar depending on \(P\), [row_law](TargetLocalNoise/Rows.lean) supplies that law, the lift and the two response bounds from the interval and row conditions there.

Fix a sample. Write \(d=aK\) for a nonnegative error, \(0\le a\le1\). Write \(A\) for the field and \(Q\) for the complex weight. On the closed unit ball in \(E\), assume \(Q\) is \(C^6\) at each point and
\[
 |Q(0)|\le B,\qquad |Q(z)|\le B+V,\qquad
 \|D^{i+1}Q(z)\|\le Vd(1+d)^i\quad(0\le i<6),
 \qquad B,V\ge0 .
\]
For every point \(z\) of that ball in the closure of the nonzero set of \(Q\), require
\[
 \|A(z)-Tz\|\le d,\quad \|DA(z)-T\|\le d,\quad
 \|DA(z)\|\le r+d,\quad \|D^i A(z)\|\le d\quad(2\le i\le6).
\]
Here \(A\) is \(C^6\) at \(z\). On the radial segment from zero to \(A(z)\), \(F\) is \(C^6\) at each point with all seven norms bounded by \(M\ge0\). No segment in the nonzero set of \(Q\) is required. At other points the product is identically zero in a neighborhood, so that even the field bounds can be omitted there. A zero on the support boundary generally needs the full hypotheses. See [Active](TargetLocalNoise/Active.lean), [Moving](TargetLocalNoise/ChangingDensity.lean) and [Data](TargetLocalNoise/Weighted.lean).

## 2. A radial estimate using the actual value and differential

For an active \(z\), set \(y=A(z)\) and \(D=DA(z)\). On \(\mathbb R\times E\) with the maximum norm use
\[
 S(u,x)=u y+Dx,\qquad S_0(u,x)=T(uz+x).
\]
Then \(\|S\|\le2(r+d)\), \(\|S-S_0\|\le2d\), and \(S_0\) has oscillation at most \(2s\). In the Hessian at zero one may subtract the constant parts of \(S_0\) from both slots. Thus
\[
 \|D^2(F\circ S)(0)\|\le M(2s+2d)^2 .
\]
Along the segment from zero to \((1,0)\) the third derivative has norm at most \(M(2(r+d))^3\). Apply the mean value estimate successively to the second derivative, the first derivative and the value. The last two vanish at zero. The sum of the displayed Hessian bound and the third derivative bound controls all three norms at \((1,0)\). Restricting the derivative slots to \((0,x)\) gives the corresponding terms for \(F\circ A\) at \(z\). The only additional term at order two is \(DF(y)D^2 A(z)\), of norm at most \(Md\). This argument uses the true \(y,D\) for the same sample. See [pair_low](TargetLocalNoise/Measured.lean) and [Restriction](TargetLocalNoise/Restriction.lean).

Put \(\ell(d)=d(1+d)^5\) and
\[
 U(M,r,s,d)=M(720 r^3+2s^2+4326\ell(d)).
\]
The preceding sum with \(Md\) is at most \(U(4M,r,s,d)\) since \((r+d)^3\le r^3+3\ell(d)\) and \((2s+2d)^2\le8s^2+8\ell(d)\). For \(3\le k\le6\) take \(D_k=\max(r+d,d^{1/k})\). Every inner derivative of order \(1\le i\le k\) has norm at most \(D_k^i\), by splitting at \(D_k=1\). Also
\[
 D_k^k\le r^3+6\ell(d).
\]
The norm estimate for composition gives \(k!M D_k^k\), which is bounded by \(U(M,r,s,d)\). It uses the \(k\)-th derivative itself, with no continuity modulus of the top derivative. See [Radius](TargetLocalNoise/Radius.lean) and [High](TargetLocalNoise/High.lean).

## 3. The variation cost

Put \(B_* = B+\min(d,1)V\). The mean value estimate from zero and the absolute cap give \(|Q(z)|\le B_*\). For \(i\ge1\) the derivative bounds imply \(\|D^iQ\|\le B_*(1+d)^i\). For \(i+j\le6\) one has
\[
 (1+d)^i\|D^j(F\circ A)(z)\|\le 2^i U(4M,r,s,d).
\]
For \(d\le1\) this follows immediately. For \(d>1\) use the direct composition bound \(j!M(1+d)^j\) and \((1+d)^6\le2\ell(d)\). This split keeps the total degree in the error at six. The Leibniz sum introduces only \(\sum_i\binom{k}{i}2^i=3^k\). See [Envelope](TargetLocalNoise/Envelope.lean), [Density](TargetLocalNoise/Density.lean) and [Guard](TargetLocalNoise/Guard.lean).

Now assume these sample hypotheses almost everywhere, simultaneously for all points of the closed ball. Let \(B\) be integrable, \(V,K\) almost everywhere measurable and nonnegative, and \(J=(B+V)\ell(K)\) integrable. Then
\[
 B_*\le B+aJ,\qquad B_*\ell(K)\le J,\qquad
 \ell(aK)\le a\ell(K).
\]
For \(r=C/L,\ s=C/L^2,\ 0\le C\le L,\ L\ge1\), one has \(720r^3+2s^2\le722\). Thus if \(\int B\le b\) and \(\int J\le j\), a common integrated upper bound for every order is
\[
 729\cdot4M\left(\frac{(720C^3+2C^2)b}{L^3}+(4326+722)a j\right).
\]
In particular the density variation needs no separate unweighted first moment. The factor \(722\) accounts for replacing \(B_*\) by \(B\) in the leading term. See [Variation](TargetLocalNoise/Variation.lean) and [Scale](TargetLocalNoise/Scale.lean).

## 4. Differentiation on a closed domain

Let \(S\) be any set whose closure contains the open unit ball. Assume that the values of the sample **product** at fixed points of \(S\) are almost everywhere strongly measurable as functions of the sample. Sequential approximation and continuity give the same statement on the ball. At an interior point take directional differences along a sequence tending to zero. Inductively, measurability extends to all the derivatives by reconstructing the linear map from its values on a finite basis, followed by the continuous uncurrying map. The bounds above give integrability at every order. This avoids a separate joint measurability assumption on each of the field, the density and their derivatives. See [Measurability](TargetLocalNoise/Measurability.lean) and [Sections](TargetLocalNoise/Sections.lean).

The integral of each derivative of order less than six has, at interior points, derivative equal to the integral of the next derivative after currying. This is the dominated parametric integral theorem with the same majorant at each step. Continuity of the sample jets up to the boundary transfers measurability to each boundary point. Dominated convergence gives continuity of all seven integrals on the closed ball. The derivative extension theorem on a convex open domain gives the derivative **within the closure** at each boundary point. The closed ball is a set of unique differentiability, so the successive jets coincide with the iterated derivatives within it. This proves [Six](TargetLocalNoise/Estimate.lean). See [the open step](TargetLocalNoise/UnderIntegral.lean), [the boundary step](TargetLocalNoise/ClosedStep.lean) and [the iteration](TargetLocalNoise/ClosedExchange.lean). No identification with derivatives of a prescribed extension outside this ball is needed.

## 5. Gaussian controls without independence

On a probability space, take \(k\ge1\) real variables \(G_i\) with Gaussian marginals, means bounded in absolute value by \(m\) and variances bounded by \(v\), including variance zero. Set
\[
 t=\sqrt{1+\log(2k)},\quad b_* = 1+m+(v/2+1)t,\qquad
 P=e^{t(1-b_*)}\sum_i(e^{tG_i}+e^{-tG_i}).
\]
The marginal Laplace transforms give \(\int P\le 2k\exp(t(1-b_*+m)+vt^2/2)\le1\). For every coordinate, \(u=1+|G_i|\) satisfies \(e^{t(u-b_*)}\le P\). If \(u\le2b_*\), then \(u^n\le(2b_*)^n\). Otherwise \(u/2\le t(u-b_*)\) and the exponential series gives \(u^n\le 2^n n! P\). Thus a possibly sample-dependent witness costs at most
\[
 H_n=(2b_*)^n+2^n n!
\]
after integration. The witness itself need not be chosen measurably. The bounded quantity to be integrated must be measurable.

Suppose \(B+V\le R(1+|G_i|)^p\) and \(K\le D(1+|G_j|)^q\) for some witnesses on each sample. Using whichever absolute coordinate is larger gives
\[
 \int J\le R D (1+D)^5 H_{p+6q}.
\]
The [integrated results](TargetLocalNoise/Integrated.lean) either keep a separate bound on \(\int B\) or take \(b=R H_p\). See [Marginals](TargetLocalNoise/Marginals.lean), [Moments](TargetLocalNoise/Moments.lean) and [Budget](TargetLocalNoise/Budget.lean). This is a sufficient moment regime for a scalar on one common history. No independence between \(Q\) and \(A\), or among the coordinates, occurs in the proof.

## 6. Delay and extraction

For the schedule of [Occupied Components](../overlap_adjoint_20261205/overlap_occupied_components_dec24.md#L15-L29), write
\[
 y=x+\frac{11}{3\pi^2}\log L,\qquad W=1+\lceil(\log x)^2\rceil,\qquad
 S_y=\exp((\log\log y)^2).
\]
Assume \(x\ge1\), \(a\le S_y/\sqrt y+1/S_y\), \(\log(2k)\le W^{2j_0}\), \(R\le R_0W^h,\ D\le D_0W^e\). The preceding moment cost is at most the [displayed constant in Lean](TargetLocalNoise/Cardinality.lean) times \(W^n\) for \(n=h+6e+j_0(p+6q)\). For any requested integer \(d_0\ge0\), [scheduled](TargetLocalNoise/Scheduled.lean) bounds the product of this cost with \(a\) by the same constant times
\[
 2\cdot3^n/(\log y)^{d_0}
 \quad\text{when}\quad
 x\ge\exp(\exp(\max(24,2n+d_0))).
\]
Indeed with \(u=\log\log y\), \(W\le3 e^{2u}\) and \(S_y/\sqrt y\le e^{-u^2}\) in this range. Apply \(2nu-u^2\le-d_0u\). The scalar limit holds even for \(1\le x(y)\le y\) eventually. Uniformity in any additional parameters still requires control of the constants. In particular the bound on the origin mass must be carried separately to keep a uniform leading term.

Finally take \(c=R(0)\) for the integrated function \(R\) of the [statement](README.md). A derivative bound \(U\) implies \(|R(z)-c|\le U\|z\|\) on the closed ball by convexity. All positive derivatives of the centered term are unchanged. For any mask, including a discontinuous one, use
\[
 \chi R=c+\chi(R-c)-(1-\chi)c .
\]
The derivative bounds concern \(R-c\) before masking. For a finite family at a fixed label, the sum of the absolute coefficient times the corresponding bound controls both the constant sum and the centered sum. For the exceptional term insert the actual upper bound on \(|1-\chi|\) separately in each summand. This is [marked](TargetLocalNoise/Marked.lean). Suppression of those exceptional weights, the actual input coefficients and the proof that the gauge step supplies the sample hypotheses remain outside this result.
