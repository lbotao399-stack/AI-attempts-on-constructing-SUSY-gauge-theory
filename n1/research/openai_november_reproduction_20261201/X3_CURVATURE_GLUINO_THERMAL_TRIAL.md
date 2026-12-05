# A concrete Gauss-invariant curvature–gluino multiplication trial and native sector tests

The trial below lives in the physical Gauss-invariant Wilson link algebra. It is not identified with the unpadded Ward current or with a Euclidean field before its transfer adjoint is applied. All comparisons use the original accepted reflected/padded native source \(V=\mathcal L\) when the latter's chosen polarization is self-adjoint, and the original \(N^3 Z_N\) normalization.

## A real bounded odd frame, with an exact occupation normalization

Let \(\chi^a_A(x)\) be the *canonical* Majorana generators on a spatial slice, chosen real self-adjoint in the physical adjoint convention, with
\(\{\chi^a_A(x),\chi^b_B(y)\}=2\delta_{xy}\delta_{ab}\delta_{AB}I\).
Local gauge transformations act by the real adjoint rotation at \(x\); fermion parity anticommutes with each \(\chi\). This convention must not be silently imposed on a bare Euclidean \(\lambda\) on a marked slice; it defines a trial in the already accepted transfer algebra.

From each actual spatial clover based at \(x\) take its anti-Hermitian traceless part and write \(B_i(x)\) in a fixed real adjoint basis, \(B_i^a\in\mathbb R\). The clover is the original product of oriented links based at \(x\), not an insertion averaged over other gauges; \(B_i(x)\) therefore transforms by the same adjoint rotation as \(\chi(x)\). Fix a real spin-vector tensor \(e_{iA}\) in a polarization compatible with the actual reflected magnetic clover channel, and a real deterministic smearing \(h_x\) (e.g. use sine and cosine separately at the actual declared momentum). Define
\[
 A(U)=\sum_{x,i,a,A}h_xe_{iA}B_i^a(x;U)\,\chi^a_A(x),\qquad
 a(U)^2=\sum_{x,a,A}\left(\sum_i h_xe_{iA}B_i^a(x;U)\right)^2 .
\]
Every coefficient is real. Thus \(A=A^\dagger\), it is gauge invariant as a multiplication operator on the joint link/fermion Hilbert space, and it is odd. The exact Clifford identity gives \(A(U)^2=a(U)^2I\). For a strictly positive fixed physical regulator \(\eta\) choose
\[
 W_\eta(U)=\frac{A(U)}{\sqrt{a(U)^2+\eta}},\qquad
 w_\eta(U)=\frac{a(U)^2}{a(U)^2+\eta}.
\]
This is a bounded, globally defined, gauge-invariant odd self-adjoint frame, smooth also at a flat slice. Additional bounded real functions \(g(U)\) of gauge-invariant retained coarse slice data give trials \(W_{\eta,g}=g(U)W_\eta(U)\); they need not be selected from the bare equal-time overlap alone. In particular \(W_{\eta,g}^2=f(U)I\) where \(f=g^2w_\eta\). Actual overlap with the chosen magnetic component \(V\), or with a full padded current combining magnetic and electric terms, is a native thermal covariance to be measured, **not an identity**. If an overlap vanishes by the reflection/spin/momentum channel, this trial does not certify that current.

Use the actual half-cycle physical kernel \(\mathcal K(x,y)=T^{N/2}(x,y)\) with Gauss projection and fermion fibers. Set \(B=(\mathcal K^\dagger\mathcal K)^{1/2}\) and let \(B_\pm\) be its positive parity blocks. Then the exact thermal normalization, including all fermion and gauge weights, becomes
\[
 C_{WW}(0)=\frac1{Z_N}\int f(y)\operatorname{tr}(B_+^2+B_-^2)(x,y)\,dxdy.
\]
It is the actual thermal diagonal spatial measure, with scalar weight \(f\), not an assumed equipartition average of classical curvature. The corresponding dimensionless overlap is \(\rho=C_{VW}(0)/\sqrt{C_{VV}(0)C_{WW}(0)}\). Rescaling \(h,\eta\), or the physical current renormalization, does not by itself increase \(\rho\) or reduce the **fractional** midpoint energy \(\epsilon\); the required physical squared scale remains \(N^3 Z_Ns_N\).

## An exact parity occupation constraint on the bridge singular block

Where \(a(y)>0\) and \(g(y)\ne0\), the slice-normalized odd frame is an odd self-adjoint unitary \(W(y)/\sqrt f\), so in the even/odd decomposition it has an off-diagonal unitary \(J(y)\) (a harmless sign of \(g\) may be absorbed). Fiber null subspaces can be kept with zero singular values; this is legitimate in the full Fock fibers with the Gauss projection in the kernel. Let \(s_{\pm,i}(x,y)\) denote the singular values of \(\mathcal K\) within each parity listed in decreasing order. Then
\[
 \epsilon_{\rm sing}
  :=\frac{D_{\rm sing}}{2C_{WW}(0)}
  =1-
  \frac{2\int f(y)\operatorname{tr}(B_+J^\dagger B_-J)\,dxdy}
       {\int f(y)\operatorname{tr}(B_+^2+B_-^2)\,dxdy}
 \ \ge\
 \frac{\int f(y)\sum_i(s_{+,i}-s_{-,i})^2\,dxdy}
      {\int f(y)\sum_i(s_{+,i}^2+s_{-,i}^2)\,dxdy}.
\]
The equality is the squared commutator expansion; the inequality is the rearrangement bound for positive matrices (the squared overlaps of their eigenvectors are doubly stochastic). An even cheaper necessary parity check retains only \((\|B_+\|_{\rm HS}-\|B_-\|_{\rm HS})^2\) in the numerator by the Euclidean triangle inequality. This explicitly compares the two **actual** thermal singular-sector occupations. A mismatch on a set carrying substantial \(f\)-weighted bridge metric defeats any unitary odd local frame if its polar angular variation is already negligible. Conversely a matched spectrum is only necessary: the actual curvature frame \(J\) can couple the wrong eigenvectors and the angular term in the bridge may remain. Multiplying by \(g\) is an honest regime selection under the original normalization, but if it discards nearly all \(C_{VW}(0)\), the sharp mixed trial ceases to help.

## First two-step coarse clock: no heatbath proxy and no separate partition

A first coarser-step test at additional clock length \(k=2\) can be made exactly with the same padded physical family. For the trial's true thermal time correlator, with \(W=W^\dagger\), set
\[
 \delta_2=1-\frac{C_{WW}(2)}{C_{WW}(0)}
 =\frac{\Re\langle[T^2,W],[T^{N-2},W]\rangle_{\rm HS}}
        {2Z_N C_{WW}(0)} .
\]
The \(T^{N-2}\) block is indispensable: a bridge constructed only from \(\|T^2(x,y)\|^2\) uses the wrong thermal occupation. For \(S=T\mathcal L T\), use legal actual source shifts and retain its internal transfer factors; in a comparison using only the \(\mathcal L\) clocks, state that correspondence first.

The thermal joint energy contrast under this test has an exact spectral description. With symmetric probability weights
\[
 \rho_{ab}=\frac{(t_a^N+t_b^N)|W_{ba}|^2}{2Z_NC_{WW}(0)},\qquad
 \Delta_{ab}=|\log(t_a/t_b)| ,
\]
one has
\[
 \delta_2=\mathbb E_\rho\left[
 1-\frac{\cosh((N/2-2)\Delta_{ab})}{\cosh((N/2)\Delta_{ab})}\right].
\]
The energy weights are under the native partition. At \(\Delta=O(N^{-1})\), the two-step loss is \(O(N^{-1})\); an \(O(\beta^{-1})\) loss at merely thermally small \(\Delta\asymp\beta^{-1}\) does not yield physical propagation. Conditional on a verified native \(\delta_2\le A/N\), Jensen implies \(C_{WW}(N/2)/C_{WW}(0)\ge(1-A/N)^{N/4}\); the sharp mixed bound with actual \(\rho\) then certifies \(V\) if \(\rho^2>1-(1-A/N)^{N/4}\) uniformly. Alternatively directly measure the parity/fiber contrast and polar variation under the **actual** half-cycle bridge for sharper control. None of these actual covariances is claimed verified for the interacting lattice here.


### Direct mixed-arc parity occupation diagnostic at the first coarser clock

For \(L=T^{N-2}(x,y)\), \(K=T^2(x,y)\) on the *same physical paired histories*, parity blocks \(L_\pm,K_\pm\), and the source \(W\) above,
\[
 C_{WW}(2)=Z_N^{-1}\int\Re\operatorname{tr}\{L(x,y)W(y)K(x,y)^\dagger W(x)\}\,dxdy .
\]
Applying the singular-value trace inequality to each parity contraction bounds its absolute value by
\[
 Z_N^{-1}\int\sqrt{f(x)f(y)}\sum_i
 \big(s_i(L_+)s_i(K_-)+s_i(L_-)s_i(K_+)\big)\,dxdy.
\]
This is an exact *necessary* test for sustaining a proposed nearly lossless first step: if the right side is less than \((1-A/N)C_{WW}(0)\), no choice of local odd unitary orientation with that same amplitude can meet that first-step sufficient criterion. It involves the short and *long* actual singular-sector occupations paired on the same slice coordinates, not a short-kernel Frobenius normalization. It does not conversely imply that a large upper bound makes \(W\) a successful trial; signs and orientations of the actual two-clover contraction still matter. Nor is a nearly lossless first step necessary for every possible native physical-clock lower bound: a current with fixed infrared weight plus a large ultraviolet component may fail the first-step ratio yet survive at \(N/3\).

The exact replay check_X3_curvature_clifford_parity_coarse.mjs passed 421,346 CAR, sorted parity matching, and two-step same-normalization identities. No underlying interacting covariance was simulated.


## Exact scalar boundary heatbath adaptation: signed edges and genuine fermionic loss

This turns the above concrete frame into an actual coarse variational problem. Write \(J_0(y)=A(y)/a(y)\) where \(a>0\), the real self-adjoint odd unitary, and \(J_0=0\) on its zero set. A scalar trial is \(W_b(y)=b(y)J_0(y)\) with real gauge-invariant \(b\) vanishing where \(a=0\); the smooth regulator trial has \(b=g\sqrt{w_\eta}\). All formulas use the same physical midpoint kernel \(\mathcal K\) and its symmetric positive probability bridge \(d\lambda=Z_N^{-1}\|\mathcal K(x,y)\|_{\rm HS}^2dxdy\), with thermal one-boundary marginal \(\mu\). Put
\[
 c(x,y)=\frac{\Re\operatorname{tr}\{\mathcal K(x,y)J_0(y)
                 \mathcal K(x,y)^\dagger J_0(x)\}}
                {\|\mathcal K(x,y)\|_{\rm HS}^2};
\]
take it zero where the denominator vanishes. Fiber norm Cauchy–Schwarz gives \(|c|\le1\), and Hermiticity of \(K\) gives symmetry. Thus \(C_{W_b W_b}(0)=\int b^2d\mu\), \(C_{W_b W_b}(N/2)=\iint b(x)b(y)c(x,y)\,d\lambda\). Their exact difference has the positive decomposition
\[
 \mathcal D(b)=\frac12\iint |c|(b(x)-\operatorname{sgn}(c)b(y))^2\,d\lambda
                  +\int b(y)^2\,k(y)\,d\mu(y),\quad
 k(y)=\mathbb E_{\lambda}[1-|c(X,Y)|\mid Y=y].
\]
This is the actual boundary heatbath trial energy, including a nonnegative scalar loss (“killing”) from fermionic singular mismatch or incompatible frame. It is not legitimate to use only a gauge Dirichlet form with \(c=1\), or even to ignore its sign. If \(b\) is a function only of retained gauge-invariant coarse data \(z\), the formula disintegrates over the **actual** joint pushforward \((z(x),z(y),c)\); there is no exterior freezing or change of vacuum normalization. In particular a coarse regime-indicator trial can be analyzed by its measured boundary conductance in \(|c|\lambda\), adverse internal sign edges, and genuine killing. For an indicator \(1_G\): a crossing edge contributes \(1/2\) to the edge quadratic, and an internal edge with negative \(c\) contributes \(2|c|\).

The actual equal-time covariance with \(V\) is a bounded real linear functional on \(b\in L^2(\mu)\), of norm at most \(\sqrt{C_{VV}(0)}\); write it as \(\int b\,\ell\,d\mu\) by real Riesz representation. For coarse trials replace \(\ell,k\) by their actual conditional expectations onto \(z\). The sharp earlier trial can succeed only if some \(b\) gives \((\int b\ell\,d\mu)^2>C_{VV}(0)\mathcal D(b)\). Since \(\mathcal D(b)\ge\int k b^2\,d\mu\), one exact negative check is
\[
 \int \ell^2/k\,d\mu\ \le\ C_{VV}(0)
 \quad\Longrightarrow\quad\text{no scalar amplitude reweighting can pass this test}.
\]
Use extended \(+\infty\) at \(k=0,\ell\ne0\) and 0 at \(k=\ell=0\). This follows by weighted Cauchy–Schwarz and is a failure of this trial family, not evidence the current itself vanishes. Conversely if a fully gauge-integrated coarse region has enough above-threshold \(\ell\) and small actual edge plus loss, its measured indicator/smoothed weight is a concrete sufficient trial. These quantities give a finite coarse Dirichlet/absorption problem on true boundary cells, with no inverse of the transfer and no separate heatbath normalization.
