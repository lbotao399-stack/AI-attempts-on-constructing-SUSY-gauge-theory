# Two-site same-history local-source Hessian of the covariant kinetic resolvent

Use the original AP adjoint covariant operator \(L_U\), scalar untwisted comparison heat kernel \(k_t(z)\) on the torus, and original absolute native mark \(\nu_M\) of RG_NATIVE_MARKED_DYADIC_HEAT_ANNULUS. In particular \(\nu_M(1)\le C_M\) and \(\int V_p d\nu_M\le C_M B_\beta\) on the admitted strict strip, where \(B_\beta=\log(2+\beta)/\beta\). No comparison measure is substituted for \(\nu_M\). Write \(H_U=h+L_U\), \(h>0\), and, for \(T\ge 2\), define the actual annulus operator and positive scalar envelope
\[
 F_U=\int_T^{2T} e^{-ht}e^{-tL_U}\,dt,\qquad
 f(z)=\int_T^{2T} e^{-ht} k_t(z)\,dt .
\]
There are numerical constants \(\epsilon,c,C>0\) such that, for \(|z|\le\min(\epsilon\sqrt T,N/4)\) in a nearest lift, any two sites \(y=x+z\) (including distinct sites), and any \(h>0\),
\[
0\le 3 f(z)^2-\|F_U(x,y)\|_F^2,\qquad
\int \left(3f(z)^2-\|F_U(x,y)\|_F^2\right)d\nu_M
 \le C C_M f(z)^2\left[
  B_\beta T^2\log^2(3+T)+T^2 e^{-cT}
  +T^2 e^{-cN^2/(N+T)}\right].\tag{1}
\]
Absolute integration of the defect gives the same absolute error for its integral against the original signed mark. The two heat histories here share exactly the same fine links \(U\); their Poisson/lazy walks, not their gauge histories, are independent. Estimate (1) measures the response to two local scalar mass-form insertions, not just the single trace of the return heat. The annulus is inside the native lower-form resolvent as a positive quadratic form on source profiles, as proved below.

## Diffusive open bridges

For the lazy increment law in the earlier heat-annulus proof let \(p_m(z)\) be its \(m\)-step cover probability. Its nonnegative characteristic function \(\phi\) has \(1-\phi(\xi)\ge c|\xi|^2\) on the centered cube. Fourier inversion, \(1-\cos(\xi\cdot z)\le|\xi|^2|z|^2/2\), and Gaussian integration give
\[
0\le p_m(0)-p_m(z)\le C |z|^2(1+m)^{-3},\quad
c(1+m)^{-2}\le p_m(0),\quad \sup_a p_m(a)\le C(1+m)^{-2}.
\]
For \(m\in[t/2,2t]\), \(t\in[T,2T]\), choose \(\epsilon\) small enough that \(p_m(z)\ge c'(1+m)^{-2}\); consequently \(k_t(z)\ge c''(1+t)^{-2}\), since the Poisson count has uniformly positive probability of lying in that interval for \(t\ge2\).

Condition on \(S_m=z\) with \(m\) in the indicated range. Any set of \(\ell\le m/2\) increments has conditional likelihood relative to its original independent law bounded by \(\sup_a p_{m-\ell}(a)/p_m(z)\le C\). Its displacement fourth moment is at most \(C\ell^2\), expanding centered bounded increments. For \(\ell>m/2\), the displacement is \(z\) minus the complementary displacement; \(|z|^4\le C m^2\le C'\ell^2\), hence the same bound. At each node of the ordered dyadic filling, the child lengths \(\ell,r\) therefore bound the \(L^2\) norm of its ordered interchange area by \(C\sqrt{\ell r}\). Summing per level and then over depths yields \(\mathbf E[A^2\mid S_m=z]\le C m^2\log^2(2+m)\), including all repeated faces.

## Same-history squared block, with AP

For a walk \(\omega\) let \(O_\omega\) be its orthogonal adjoint shift transport, including its exact AP sign. Two independent rate-\(s,t\) histories ending at \(y\) on the torus contribute \(\operatorname{tr}(O_\omega O_{\omega'}^T)\) to the Frobenius inner product of the two heat blocks. Exactly
\[
3-\operatorname{tr}(O_\omega O_{\omega'}^T)=\tfrac12\|O_\omega-O_{\omega'}\|_F^2 .
\]
On the two good events (nearest lifted endpoint \(z\), and the respective Poisson lengths in their typical ranges), the ordered coordinate comparator is the same for both paths, including the AP sign even if this choice of sites crosses a time seam. Each path differs from this comparator by a product of conjugated actual adjoint plaquettes. Orthogonal telescoping and Cauchy–Schwarz bound the right side by \(C(A+A')\sum_{\text{both face lists}}V_p\). Gauge expectation then costs \(C C_M B_\beta(A+A')^2\) for fixed walks; the bridge fourth moments control the expectation at scale \(T^2\log^2(3+T)\). Division by \(k_s(z)k_t(z)\) costs no extra powers here, because the walk weights are conditioned on reaching the endpoint before the typical-count estimates are applied.

On the other walks the trace defect is still at most 6. The atypical count costs \(C e^{-ct}\) before conditioning. Reaching a different lifted endpoint costs \(C e^{-cN^2/(N+t)}\) before conditioning: for lengths at most \(4(t+1)+N\), Hoeffding and \(|z|\le N/4\) apply to a displacement at least \(3N/4\) in one coordinate, and the remaining Poisson tail is \(O(e^{-c(N+t)})\). Divide by \(k_t(z)\ge c(1+t)^{-2}\), and use the union bound for the pair. The bound is uniform over \(s,t\in[T,2T]\); integrate their positive \(e^{-h(s+t)}\) weights, yielding (1), uniformly in \(h\).

## Native lower-form source response

At every fixed gauge field, for a real scalar multiplication source \(A=\operatorname{diag}(a_x I_3)\), define \(R_U=H_U^{-1}\). Finite-dimensional differentiation gives
\[
-\left.\partial_\lambda^2\,\operatorname{Tr}\log(H_U+\lambda A)\right|_{\lambda=0}
 = \operatorname{Tr}(R_U A R_U A)\ge \operatorname{Tr}(F_U A F_U A)
 =\sum_{x,y} a_x a_y\|F_U(x,y)\|_F^2 .
\]
Indeed \(R_U=F_U+J_U\) with \(J_U\ge0\) by the spectral theorem, and the difference is \(2\|F_U^{1/2} A J_U^{1/2}\|_F^2+\|J_U^{1/2} A J_U^{1/2}\|_F^2\). This is a **quadratic-form** comparison, not coefficientwise lower domination of the off-diagonal pair \(\|R_U(x,y)\|_F^2\). For \(a_x\ge0\) supported in a set of diameter at most \(\epsilon\sqrt T\) and \(N/4\), the original absolute marked true Hessian is consequently bounded below by
\[
\big[3\nu_M(1)-C C_M (B_\beta T^2\log^2(3+T)+T^2e^{-cT}+T^2e^{-cN^2/(N+T)})\big]\sum_{x,y}a_xa_y f(y-x)^2.
\]
For signed profiles, keep the full quadratic form and compare termwise using absolute products only for the error. For an original signed gauge mark (1) still gives the annulus comparison, but the one-sided fieldwise Hessian inequality need not survive signed integration. This is a response of the actual adjoint kinetic lower form, not the Wilson–Majorana Pfaffian Hessian, clover current, or physical Ward determinant. No tuning or score gate follows.