# Lifted gradients, periods and the deterministic response

## 1. A germ on the periodic lattice

Fix \(N\ge1\). Write \(e=(v,i)\), \(w=v+\widehat i\), and let \(P\) be any set of positive lattice edges. The real coordinate space is three copies of the space of functions on the edges, with the supremum norm. Write \(i_a u\) for the inclusion of the \(a\)-th colour. Our convention for the gauge action is \(U_e\mapsto g_vU_eg_w^{-1}\), so \((\nabla p)_e=p_v-p_w\).

Write \(F(x)=f(\rho(x))\). Both choices of [coordinates](TargetLocalWard/Coordinates.lean) give the identity at zero and restrict on \(i_a u\) to \(\exp(iu_e\sigma_a)\). One takes the product in the fixed order \(0,1,2\). The other exponentiates \(i\sum_a x_a(e)\sigma_a\) in the matrix algebra. The latter [generator](TargetLocalWard/Exponential.lean) is skew-adjoint and traceless. The [single-axis calculation](TargetLocalWard/ExactAxis.lean) and the [conjugation identity](TargetLocalWard/ExponentialTurn.lean) supply the required chart laws. The proof does not assume that an arbitrary product of links belongs to a particular logarithm chart.

Assume that for all pairs \(x,y\) in a neighbourhood of \((0,0)\), and **every** site gauge carrying \(\rho(x)\) to \(\rho(y)\) on \(P\), \(F(y)=F(x)\). This is [PatchLaw](TargetLocalWard/Patch.lean). Invariance of \(f\) and dependence only on \(P\) imply it. A based version tests the subgroup with \(g_o=1\).

## 2. Ward cancellation in both slots

Set \(H=D^2 F(0)\). All derivatives are real Fréchet derivatives. Conjugation by the constant \(i\sigma_a\) fixes the \(a\)-th axis and reverses both others. Differentiating the resulting equality of germs kills the first derivative on each axis and the second derivative on pairs from different axes. For the latter, use the flip fixing the first colour of the pair. The derivative calculation uses [linear precomposition](TargetLocalWard/Pull.lean) and works with any real normed target.

Suppose \(u_e=(\nabla p)_e\) on \(P\), with no conditions off \(P\). In a single colour the two-coordinate family \(i_a(sv+tu)\) is gauge equivalent on \(P\) to \(i_a(sv)\), by the gauge with angles \(t(p_x-p_o)\) applied to the latter. This follows by the exact arc addition law. Thus even the based law gives \(DF(0)i_a u=0\) and the same-colour mixed cancellation. The constant colour flips require the full law. Together the arguments give
\[
   DF(0)=0,\qquad H(x,y)=H(y,x)=0
   \quad\text{whenever all three } x_a|_P
      \text{ are restrictions of site gradients}.
\]
See [Slide](TargetLocalWard/Slide.lean), [Ward](TargetLocalWard/Ward.lean) and [Reduce](TargetLocalWard/Reduce.lean). The statement about the based first derivative is separate.

Conjugating a **single-colour** family by the [quarter turn](TargetLocalWard/Quarter.lean) of angle \(-\pi/4\) in the Pauli arc moves its colour to the next one. Taking two derivatives on this family identifies the three diagonal forms. Hence
\[
   H(x,y)=\sum_{a=0}^2 H(i_0 x_a,i_0 y_a).
\]
Each term on the right uses only the common axis reading, proving [chart independence](TargetLocalWard/Independence.lean). No nonlinear chart change formula or choice of a preferred extension of \(f\) is needed.

## 3. A single scalar for every possible failure

Choose one vertex per connected component of the unoriented patch graph, including isolated vertices. For each vertex \(v\) choose a path \(s_v\) in the patch to that representative. [Routes](TargetLocalWard/Route.lean) record reversed traversals and matching endpoints. There is no length minimization. For each \(e=(v,i)\in P\) form the circuit \(c_e=e\,s_w\,s_v^{-1}\). For a real edge function \(u\), let \(p_u(v)\) be its signed sum along \(s_v\). The period of \(u\) along \(c_e\) is
\[
    b_e(u)=u_e+p_u(w)-p_u(v)=u_e-(\nabla p_u)_e .
\]
This is [circuit_eval](TargetLocalWard/Chords.lean). The periods vanish precisely on restricted gradients. If a gradient is supplied, the signed route sum telescopes, and in the other direction the displayed \(p_u\) gives the witness.

Use the following function of the original links
\[
    D_P(U)=\sum_{e\in P}
        \left(1-\tfrac12\Re\operatorname{Tr}\operatorname{Hol}_{c_e}(U)\right).
\]
A reversal in the holonomy uses the group inverse. Gauge factors telescope along every route and conjugation preserves trace. The ordered-coordinate reading is \(C^6\) and has zero constant term. A single-colour restriction along \(tu\) is a sum of \(1-\cos(t b_e(u))\). Therefore the [full quadratic form](TargetLocalWard/Detector.lean) is
\[
   Q_P(x)=D^2(D_P\circ\rho_{\rm ord})(0)[x,x]
         =\sum_a\sum_{e\in P} b_e(x_a)^2 .
\]
It follows that \(Q_P(x)=0\) if and only if every real \(C^6\) patch reading vanishing at identity has zero second derivative on \((x,x)\). In this case the cancellation holds against every other slot and extends to \(C^2\) readings. The same sum of loops tests all \(x\). Empty patches and self-loops are included.

Define \(R x\) on \(P\) by these residual periods and off \(P\) by zero. The difference \(x-Rx\) is a restricted gradient in each colour and \(\|Rx\|_\infty\le\sqrt{Q_P(x)}\). Thus
\[
    \|H(x,y)\|\le\|H\|\sqrt{Q_P(x)}\sqrt{Q_P(y)}.
\]
For any bounded linear \(T\), the estimate \(Q_P(Tu)\le
\|D^2(D_P\circ\rho_{\rm ord}\circ T)(0)\|\|u\|^2\) gives [pulled_bound](TargetLocalWard/Pullback.lean). The coefficient in that inequality is one, whatever the choice of paths. The norm of the detector itself may depend on those paths.

## 4. Directional constants and the lift

A lift consists of four real coordinates \(\ell_i(v)\) increasing by \(\delta_{ij}\) over each patch edge of type \(j\). A field constant by link type there is the gradient of \(-\sum_i c_i\ell_i\) on the patch. Conversely, taking a potential for each of the four unit directions and reversing its sign gives a lift. Consequently **four diagonal probes of \(D_P\)** at any fixed Pauli colour are zero exactly when a lift exists. See [LiftCriterion](TargetLocalWard/LiftCriterion.lean).

A sufficient geometric test is to omit one start coordinate per direction, choosing the cut just after that coordinate. [Cut](TargetLocalWard/Cut.lean) includes a translated periodic box with width \(n<N\). For a field within \(s\) of a type-dependent constant on \(P\), keep that constant on \(P\) and the original field everywhere else. This gives a restricted gradient with global error at most \(s\). Applying this operation in both slots yields [local_bound](TargetLocalWard/PatchNorm.lean).

The entire period in one direction gives \(1-\cos(Nt)\) on a constant single-colour field. A unit plaquette for \(N>1\) is lifted, but putting the zeroth site coordinate on its type-one links and zero on all other types gives \(1-\cos t\). These are physical loop readings. The second example is exactly why the stronger condition in [Spin Gaussian §5](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md#L476-L550) is separate.

## 5. Derivatives through order six

Suppose \(\|T\|\le r\le1\), and for each input \(v\), \(Tv\) differs on \(P\) from a field constant by type by at most \(s\|v\|\). The constants may depend on \(v\). Let \(F(0)=0\), \(\|H\|\le M\) and bound derivatives of orders three to six by \(M\) on the image of the closed unit ball. Assume \(F\) is \(C^6\) there in the pointwise neighbourhood sense. At zero the value and first derivative of \(F\circ T\) vanish and the second derivative has norm at most \(Ms^2\). Orders \(k=3,\ldots,6\) cost at most \(Mr^k\le Mr^3\) by linear precomposition. Apply the derivative increment bound on the radial segment first to order two, then to one and zero. Each of these orders is bounded by \(Ms^2+Mr^3\) on the whole ball. See [Response](TargetLocalWard/Response.lean).

With the [row realization](TargetLocalWard/Kernel.lean), the supremum norm gives \(r=C/L\), \(s=C/L^2\) directly from the two absolute row sums in [Estimate](TargetLocalWard/Estimate.lean). Hence the zero-point second derivative costs \(MC^2/L^4\), and all orders cost at most \(M(C^3+C^2)/L^3\). The estimate is deterministic and imposes no vanishing on affine pairs.
