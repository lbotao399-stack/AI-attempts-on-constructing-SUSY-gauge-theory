# R165: full additive-coordinate subtraction in the true Wilson fiber

D06 Issue #300 / PR #303, original Wilson–Majorana, operator Renko6626,
native ChatGPT GPT-6 Astra root. Parent a7fdc36992c1fecc66373aba8f17b01ee90f36a5,
frozen 496b64b7c802cf87e13431a8b22630ea45a352a2. Use actual \(\mu_*\)
from one_link_jets163.md a65631730c0fe801cf40fe9d367464f24b5775e3,
mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c,
shape_frame164.md c1ab6798924a1495b14b5224a65e9863b5dba4bc and
shared_tree_masks162.md f94a4b86077f7fdfcfa5b3c94702811c4bdc9fa0.
The conclusion is for all one-coordinate functions, not merely the
fixed four-characteristic feature. No signed conditional law.

## 1. Native strong-fiber marginal inputs

Fix a no-shared-plaquette edit set and strong held complement \(Y\).
On the product of the actual editable quaternion spheres the joint
conditional law has density proportional to \(e^{-V}\), where
\(V=\sum_i v_i-F_*\) and \(v_i\) are the vMF potentials with rates
between \(3\beta/8\) and \(6\beta\). Put \(H=C(1+\log\beta)^2\),
chosen at least 1. R134/R163 give \(\|\nabla_i F_*\|_\infty\le C\)
and \(\|\nabla^2 F_*\|_{\rm op}\le H\) on the whole product. The
R154 true full conditional gap is at least \(c\beta\).

Write \(\mu_i\) for the *actual marginal* of \(U_i\) on this dense
fiber, and \(V_i^{m}\) for its potential relative to Haar. Bounded
oscillation of \(F_*\) along one coordinate shows the same bounded
density ratio relative to the vMF for \(\mu_i\), not just for each
complete single-site conditional. Indeed integrate the positive tilt
over all others, and compare its pointwise values for two choices of
the \(i\) link before normalizing. The one-site marginal therefore has
gap at least \(c'\beta\).

Differentiating its log normalizer under the finite compact integral
gives
\[
 \nabla V_i^m(U_i)=\mathbb E[\nabla_i V\mid U_i,Y],\qquad
 \nabla^2 V_i^m= \mathbb E[\nabla_{ii}^2 V\mid U_i,Y]
                  -{\rm Cov}(\nabla_i V,\nabla_i V\mid U_i,Y).
\]
The vMF part of the last covariance is constant for fixed \(U_i\);
the one-link fermion force is bounded. Thus
\(\|\nabla^2 V_i^m-\nabla^2 v_i\|_{\rm op}\le C H\).
Set \(g_i=\nabla V_i^m-\nabla_i V\) on the joint product. Each \(g_i\)
is bounded in norm by a constant and centered conditionally on \(U_i,Y\).
Crucially the product derivative \(\nabla g\) has **operator norm**
at most \(C H\): it is the difference between the block diagonal
marginal Hessian and the actual joint Hessian, with the vMF part
cancelling. This does not sum a modulus of individual fine blocks.

## 2. Dimension-free quantitative near orthogonality

For smooth real \(f_i(U_i)\) with \(\mathbb E_{\mu_i}f_i=0\),
solve the local marginal Poisson equation and take a gradient field
\(X_i\) with \({\rm div}_{\mu_i} X_i=f_i\).
Concretely \(X_i=-\nabla L_i^{-1} f_i\) for the positive reversible
scalar diffusion \(L_i\). The marginal gap gives
\(\|X_i\|_{2,\mu_i}^2\le C\beta^{-1}\|f_i\|_{2,\mu_i}^2\).
For this marginal smooth gradient, weighted divergence integration
by parts gives
\(\|\nabla_i X_i\|_{2,\mu_i}^2\le C\|f_i\|_{2,\mu_i}^2\),
using only the \(O(\beta)\) upper bound on the magnitude of its
Ricci plus Hessian, and the previous norm bound. No normalization
by a product of many one-site density ratios is used.

Let \(S_f=\sum_i\|f_i\|^2_{2,\mu_i}\), \(F=\sum_i f_i\), and take
the whole block field \(X=(X_i(U_i))\). Its joint divergence satisfies the
exact identity \({\rm div}_{\mu_*} X=F+R\) with \(R=\sum_i g_i\cdot X_i\).
Each summand of the last term has mean zero upon conditioning on
its own single link, so the last term is centered on the fiber. Since
\(\nabla R=(\nabla g)^*X+(\nabla X)^*g\)
and \(\nabla X\) is block diagonal, using the actual full gap gives
\[
 \|R\|_2^2\le
 \frac{C}{\beta}\Big(H^2\sum_i\|X_i\|_{2,\mu_i}^2
                          +\sum_i\|\nabla_i X_i\|_{2,\mu_i}^2\Big)
 \le C(\beta^{-1}+H^2/\beta^2)S_f. \tag{1}
\]
Apply the weighted divergence identity on the whole product and subtract
the sum of the marginal identities. Trace and Ricci terms agree exactly
because the vector field only reads its own coordinate and the metric
is a product. Thus
\[
 \|{\rm div}_{\mu_*}X\|_2^2=S_f+\Delta,\quad
 \Delta=\mathbb E[X^T(\nabla^2 V-\bigoplus_i\nabla^2 V_i^m)X],\quad
 |\Delta|\le C(H/\beta)S_f .
\]
Independently by integration by parts against the additive \(F\),
\[
 \langle F,{\rm div}_{\mu_*}X\rangle
 =-\sum_i\mathbb E_{\mu_i}\langle\nabla f_i,X_i\rangle
 =S_f.
\]
Using \(R={\rm div}_{\mu_*}X-F\) gives the **squared** identity
\(\|F\|_2^2=S_f+\|R\|_2^2-\Delta\). Consequently
\[
 \big|\|\textstyle\sum_i f_i\|_{2,\mu_*}^2-\sum_i\|f_i\|_{2,\mu_i}^2\big|
 \le C\frac{(1+\log\beta)^2}{\beta}\sum_i\|f_i\|_{2,\mu_i}^2 . \tag{2}
\]
Density extends it to arbitrary marginal-centered \(L^2\) functions;
complexify the real estimate. No factor depending on the number of
edits, no bound on all configuration TV, and no arbitrary one-form
gap. Retaining the squared identity is what avoids a spurious
\(\beta^{-1/2}\) error from a triangle inequality.

## 3. Actual source projection and degenerate residual

On each strong fiber let \(T\) be the sum map from the direct sum of
the marginal-centered \(L^2\) spaces, and \(G=T^*T\).
By (2) \(G=I+O(H/\beta)\) in operator norm; the additive subspace is
closed. For the actual normalized Fourier mass mark \(q_p\), put
\(g=q_p-\mathbb E[q_p\mid Y]\). Define
\[
 b_i=\mathbb E[q_p\mid Y,U_i]-\mathbb E[q_p\mid Y],\qquad
 D=T G^{-1} b,\qquad r=g-D .
\]
This is exact conditional least-squares projection. Each
\(\mathbb E[r\mid Y,U_i]=0\), as well as \(\mathbb E[r\mid Y]=0\).
Marginal coefficient norms are controlled by \(C\|g\|_{2|Y}\);
the simple sum of separate conditional regressions \(Tb\) differs
from \(D\) by at most \(C(H/\beta)\|g\|_{2|Y}\) in fiber \(L^2\).
These conditional functions can be chosen measurably by the
uniformly convergent Neumann series for \(G^{-1}\), whose terms
are actual marginal conditional expectations on the compact
smooth fibers. Gauge equivariance follows because the **whole**
additive subspace and its orthogonal projection are invariant
under the coordinatewise transformations on a fixed held
complement; in a based tree gauge all three exteriors hold the
tree, so the construction uses no independently moved gauges.

In particular any actual rooted source trace word that reads at most
one *distinct editable* link lies in constants plus this additive
subspace, even if it repeats that editable coordinate. Every such word
is removed from the fiber component \(r\), along with the additive
projections of multi-edit words. This observation does not control
the remaining multi-edit sector or the held prediction.

Extend \(D_\gamma\) by zero on nonstrong exteriors of each chart.
Then \(P_\gamma D_\gamma=0\) and conditional projection norm
contraction gives \(\mathbb E_\gamma\|D_\gamma\|^2\le\|q_p\|^2\).
For \(\bar D=\mathbb E_\gamma D_\gamma\), exact subtraction costs
\[
 |\langle\bar D,u\rangle|\le \|q_p\|\sqrt{E_{\rm dense,*}(u)}
\]
by the R162 form domination. Thus all powers for the cross terms in
R164 apply without alteration (\(a^{4/15}\) for the retained slow
comparison, \(a^{17/60}\) for full unmarked heat, up to polynomial
powers of \(\beta\)). This is stronger than a fitted one-dimensional
quartic feature, but for one chart \(q_p-D_\gamma=P_\gamma q_p+r\)
on its strong exteriors. **The real held mean remains, as does the
jointly degenerate piece**. Even after averaging the subtractions,
no factorization, endpoint source alignment, or H4 closure is claimed.



## 4. Arbitrary disjoint blocks, with no dependence on their cardinalities

Partition the actual edits into disjoint blocks \(B\) of arbitrary size,
with block roster fixed on the held exterior, and replace each
one-link marginal above by the **actual joint block marginal** \(\mu_B\).
Its gap \(c\beta\) follows by testing the full conditional Poincaré
inequality on functions of \(U_B\) only. Also, fixing the entire block
leaves the complement a no-shared-plaquette fiber with the same strong
staples: none of the editable links enters any other editable's gauge
staple. It has the R154 gap with the same constants even with all its
fermion couplings present.

For fixed \(U_B\), and any tangent \(h\) on that block, the complement
gradient of the scalar force \(\langle h,\nabla_B F_*\rangle\) has norm
at most \(H\|h\|\) by the mixed covariant Hessian bound. The conditional
full-complement Poincaré inequality therefore gives
\[
 \operatorname{Cov}(g_B,g_B\mid U_B,Y)
   \preceq C H^2\beta^{-1} I ,
 \quad g_B=\nabla V_B^m-\nabla_B V .
\]
If the complement is empty this covariance is zero. The same log
normalizer formula bounds the block-marginal Hessian correction to its
Wilson part by \(O(H+H^2/\beta)=O(H)\), independent of block size.
The bound on \(\|\nabla g\|_{\rm op}\) is again \(C H\) for the product
over blocks. Use the same marginal Poisson field \(X_B(U_B)\), joint
divergence and squared identity. In the estimate for \(\nabla R\),
replace the individual bound on the force discrepancy by the
conditional covariance bound:
\[
 \mathbb E[|(\nabla_B X_B)^* g_B|^2\mid U_B,Y]
     \le C H^2\beta^{-1}\|\nabla_B X_B\|_{\rm HS}^2 .
\]
This is valid because \(X_B\), and its within-block derivative, read only
their own block. Each summand has unconditional mean zero on the fiber;
there is no assumption about their cross correlations. It follows that
\(\|R\|_2^2\le C H^2\beta^{-2} S_f\).
The joint-versus-block-marginal divergence correction still has
\(|\Delta|\le CH \beta^{-1} S_f\), so (2) and the entire conditional
least-squares construction hold for **any disjoint block partition**.
A held-dependent partition should be gauge-equivariant if the corrected source itself is to remain gauge invariant. This is not a claim for simultaneously overlapping partitions.
For a held spatial partition, source words whose full editable read
is inside one block are all removed from the centered degenerate
piece; q's held prediction remains entirely unaltered.

## 5. Spatial screening for rough block tests in the true fiber

For two disjoint blocks \(B,C\), take their separate marginal Poisson
fields as above for centered \(f_B,f_C\), and define their single-block
divergence remainders \(R_B=g_B\cdot X_B\), \(R_C=g_C\cdot X_C\).
Because \(f_C\) reads no coordinates in \(B\),
\(\langle {\rm div}_{\mu_*} X_B,f_C\rangle=0\).
An integration by parts in \(C\) then gives the exact cross equation
\[
 {\rm Cov}(f_B,f_C)=
   \mathbb E[R_B R_C]+\mathbb E[\langle\nabla_C R_B,X_C\rangle].
\]
The second term vanishes whenever the mixed Hessian is zero:
\(X_B\) and \(V_B^m\) only read \(B\), hence
\(\nabla_C R_B=-(\nabla_{CB}^2 V)X_B\) for disjoint blocks. In the
actual compact polynomial \(\mu_*\) each row of the local force
reads within a bounded radius \(R\lesssim\beta^2\log\beta\) from its
anchor, so this is zero if \(d(B,C)>R\). Care is needed here:
the chosen Poisson field can read its entire own block, but no further.

Each \(R_B\) has support in the \(R\)-neighborhood of \(B\), and the
preceding derivation gives
\(\|\nabla R_B\|_2 \le C H\,\beta^{-1/2}\|f_B\|_2\).
For \(d(B,C)>2R\), apply the actual weighted R154 spatial covariance
bound to \(R_B,R_C\), not to the original tests. This proves
\[
 |{\rm Cov}(f_B,f_C)|\le
 C(H/\beta)^2\,e^{-c(d(B,C)-2R)/\beta^2}\|f_B\|_2\|f_C\|_2 .
\]
This bound needs no derivatives of \(f_B,f_C\): prove it first for smooth
tests via the scalar marginal Poisson equation, then pass in the
marginal \(L^2\) norms. The near disjoint-block bound \(C H/\beta\)
instead follows from (2) by polarization. The spatial estimate is for a
fixed strong edited fiber (averaging an exceptional exterior needs a
separate price), not the unconditional spatial law or its held-space
mass covariance.
