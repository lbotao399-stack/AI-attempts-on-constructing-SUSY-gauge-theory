# C15: exact local transgression of terminal gauge density to fine overlap index density

Work on the whole genuine all-good hard collar with the established gapped Wilson-sign kernel and fixed width terminal gap \(\Re(D+\tau P)\ge gI\), \(\tau>0\), \(P=Q_U^\dagger Q_U\) for the literal full mixed transported block coisometry. Write \(\Gamma=\gamma_5\) and \(\Pi_-=(I-\Gamma)/2\), and use original AP signs in every operator. Neither the gauge measure nor the physical terminal variance is replaced.

## Projection interpolation without moving any gauge links

For \(T\) nonnegative Hermitian commuting with \(\Gamma\), and \(L=[T(I+T)]^{1/2}\), define
\[
  A_T=D+T,\qquad K_T=L A_T^{-1}L-T,\qquad
  \mathcal P_T=\Pi_-+\Gamma K_T.
\]
At positive definite \(T\), multiply the equation \(\Re K_T=K_T^\dagger K_T\), after stripping L, on the left by \(A_T^\dagger\) and right by \(A_T\). The difference reduces to
\[
 \Re A_T-L^2+T A_T + A_T^\dagger T-A_T^\dagger A_T=0.
\]
The identity follows by \(L^2=T+T^2\) and the native GW normalization \(\Re D=D^\dagger D\). Continuity covers nonnegative T wherever \(A_T\) remains invertible. Since \(K_T^\dagger=\Gamma K_T\Gamma\), \((\Gamma K_T)^2=K_T^\dagger K_T=\Re K_T\); also \(\{\Pi_-,\Gamma K_T\}=\Gamma K_T-\Re K_T\). Thus \(\mathcal P_T\) is an orthogonal projection.

Take \(T_s=\tau P+s^2(I-P)\), \(0\le s\le\sqrt\tau\). Then \(L_s=\sqrt{\tau(1+\tau)}P+s\sqrt{1+s^2}(I-P)\) is smooth through the degenerate end, and \(A_{T_s}\) is uniformly accretive by the actual terminal gap. At \(s=0\), \(K_{T_s}=Q_U^\dagger K_b Q_U\) is exactly the original embedded particle–hole species matrix, with the fixed background \(\Pi_-\) on the fine complement. The diagonal trace over a fine block of \(\mathcal P_{T_0}-\Pi_-\) agrees exactly with the coarse trace for that block by the literal block supported coisometry and spin/charge compatibility. At \(s=\sqrt\tau\) begin the commuting scalar continuation using \(t=1/\tau'\in[0,1/\tau]\), with
\[
  K(t)=(1-D)(I+tD)^{-1}.
\]
Here \(\Re(I+tD)\ge I\). At \(t=0\) the projection is \(\Pi_-+\Gamma(1-D)=(I-\operatorname{sign}H_W)/2\) with the native \(D=(I+\Gamma\operatorname{sign}H_W)/2\). Its difference from \(\Pi_-\) has the literal fine overlap index density. In C15 units all displayed diagonal traces are multiplied by the same factor (half in complex trace normalized to quaternion count).

D and the fixed block P are exponentially local. On each compact parameter piece the uniform accretive inverse bound and weighted conjugation give exponential locality of each projection and its parameter derivative, uniformly in cutoff and arbitrary admitted U. The latter uses the exact inverse derivative with the local bounded derivative of \(T_s\) or \(tD\); no assumption about a Wilson gap along a gauge interpolation is made.

## Local current identity

For any orthogonal projection family \(\mathcal P_\lambda\), set \(B_\lambda=[\partial_\lambda\mathcal P_\lambda,\mathcal P_\lambda]\). Differentiating \(\mathcal P_\lambda^2=\mathcal P_\lambda\) gives \(\partial_\lambda\mathcal P_\lambda=[B_\lambda,\mathcal P_\lambda]\). The site-diagonal trace of this commutator is exactly the sum over y of the antisymmetric scalar
\[
 j_\lambda(x,y)=\operatorname{tr}\bigl(B_\lambda(x,y)\mathcal P_\lambda(y,x)
                -\mathcal P_\lambda(x,y)B_\lambda(y,x)\bigr).
\]
This follows by the finite matrix block product and spin/color trace cyclicity. It is real since \(B_\lambda\) is skew-Hermitian, and gauge invariant since each transported block pair traces a closed color loop. Integrate with the path orientation fine-to-terminal to obtain \(\mathbf j\) obeying \(|\mathbf j(x,y)|\le C e^{-c d(x,y)}\). For every actual gauge field,
\[
 \widetilde m_U(x)-q_U(x)=\sum_y \mathbf j_U(x,y).
\]
Here \(\widetilde m_U\) is the embedded fine diagonal terminal density; for coarse tests f, its pairing with the block-constant fine lift equals the actual coarse pairing. The topological zero mode is therefore exactly shared, and the difference for general tests is \(\frac12\sum_{x,y}(f_x-f_y)\mathbf j_U(x,y)\) with f lifted where needed.

## Weak thermal consequence, not a susceptibility bound

One may subtract the free current: both free endpoint diagonal traces vanish (free spin/chirality trace), so the same divergence identity holds. The full-collar endpoint expansion used for the intrinsic variance also applies along this fixed parameter path to \(\mathcal P_\lambda\), \(\partial_\lambda\mathcal P_\lambda\), their commutator and the pair trace. In particular use exact resolvent identities with one then two distinguished link deviations, followed by bounded products of fixed-path block transports and parameter derivatives. The linear trace term contains just one adjoint deviation \(R-I\) or its transpose between color-scalar free kernels and hence is quadratic in its size, by \(\operatorname{tr}(R-I)=-\|R-I\|_{\rm F}^2/2\). Every remainder has two distinguished deviations in a linked exponential chain through x,y. The same x-centered local gauge estimate as for the intrinsic comparison gives
\[
 |\mathbf j_U(x,y)-\mathbf j_0(x,y)|
 \le C e^{-cd(x,y)}
       [\sum_p e^{-cd(x,p)}e_p(U)+e^{-cN}].
\]
All constants are fixed-width. In the actual all-good law \(\mathbb E e_p=O(\beta^{-1})\) at \(\beta=4\log N\), and hard-cap energies are bounded. Thus the L1 current bound is \(C(\beta^{-1}+e^{-cN})e^{-cd(x,y)}\); the corresponding L2 bound is only \(C(\beta^{-1/2}+e^{-cN})e^{-cd(x,y)}\) without a further plaquette or current covariance estimate. Pair summation along coordinate paths gives \(\mathbb E|\langle f,\widetilde m-q\rangle|\le C(\beta^{-1}+e^{-cN})\sum_{\langle x,y\rangle}|f_x-f_y|\) and its L2 version with the weaker prefactor. These estimates are not extensive covariance bounds.

This reduces the shared zero mode exactly to the fine topological density and identifies an explicit local divergence for every other mode. It gives neither an ambient fine topological susceptibility nor volume-summable spatial correlation of the transgression current, no hard-collar prevalence, and no C15 closure or score.

An exact modular algebra replay over F_1009 checked the resulting symmetric idempotent in 100 four-dimensional real-Cayley GW configurations with [D,T] nonzero, using literal diagonal nonuniform T and exact square roots L with L²=T(I+T). This checks the noncommuting projection identity, not the spatial or thermal bounds.
