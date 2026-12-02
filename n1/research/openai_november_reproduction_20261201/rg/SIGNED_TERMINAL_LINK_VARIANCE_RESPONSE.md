# Signed local responses of prescribed terminal links and block variances

Use the [deep angular restoration](UNIFORM_DEEP_ANGULAR_SIGN_RESTORATION.md), including its hypothesis for conditioning on the final outgoing gauge \(V_d\). These estimates concern the exact retained-zero normalization and complete fixed marked coefficients, on its fixed strictly subcritical strip.

For a fixed finite set of terminal links, vary \(V_e(z)=\exp(zX_e)V_e\) with unit Lie generators. First take the collapsed lift, contact and observable to depend only on incoming histories and final tag seeds, so that only the last outgoing noise density contains \(V_e\). For \(V_e\in\mathrm{SU}(2)\) the real quaternion trace equals half the fundamental matrix trace, giving its canonical analytic continuation in \(z\) on \(\mathrm{SL}(2,\mathbb C)\). The normalized noise ratio at fixed history is
\[
 K_{V(z)}/K_{V(0)}=
 \exp\left\{\frac{k_d}{2}\sum_e\operatorname{tr}\big[(\exp(zX_e)-1)V_e Q_e^{-1}\big]\right\}.
\]
On a disk of radius \(c_s/k_d\) it differs from one by at most \(1/4\), uniformly in every incoming history. Hard tag choices are already functions of incoming links and seeds, so there is no differentiation of a tag switch in this calculation. Multiply the original angular absolute restoration error by this bounded test. Both normalized denominators have a positive uniform modulus relative to the base positive angular partition, and the normalized signed and angular fixed-row coefficients differ there by \(C_j h^{-j}e^{-c\beta^2}\) for \(2j\) general unit rows. Cauchy derivatives on a smaller disk cost \(C_{s,r} k_d^r\). The first real derivative is precisely the original signed covariance with the bounded score \(k_d\operatorname{tr}(X_eV_e Q_e^{-1})/2\), plus any controlled explicit derivative of the marked coefficient. This proof does not allow arbitrary nonanalytic outgoing dependence of the mark or the precision.

A depth-uniform complex disk is available for finitely many scalar changes of retained Gaussian variances. In a disjoint terminal cell \(X\), replace \(c_X\) by \(c_X/(1+t_X)\), with its mean and row block \(Q_X\) fixed. The exact contact acquires the factor \((1+t_X)^{-r_X/2}\), where \(r_X\) is the size of that complete real covariance block. The exact precision changes by \(t_X P_X\), \(P_X=L^{-1}Q_X^\mathsf{T}c_X^{-1}Q_X\succeq0\). The physical angular precision satisfies
\[
 \operatorname{Re}A\ \succeq\ H+\sum_X P_X
\]
since the fine angular form already dominates \(H\). In this larger metric each \(P_X\) has sandwich norm at most one and rank \(r_X=O(1)\). On the fixed disk \(\sum_X|t_X|<c_s\), the inverse in the same metric remains bounded, and the determinant lemma gives an analytic Pfaffian/contact ratio \(1+O_s(\sum_X |t_X|)\) with constants independent of depth. The branch is fixed by the entire unperturbed Gaussian and the value at zero. In restoring the angular correction at complex \(t\), the same metric gives local Gram bounds at uniformly bounded cost per selected site pair (and \(C_jh^{-j}\) for the general external unit rows). Thus the original signed and angular normalized functions and each fixed derivative agree up to \(O(e^{-c'\beta^2})\) on a smaller disk, with no \(L\)-dependent derivative cost. The actual angular scalar score is
\[
 -r_X/2+\tfrac12\operatorname{Tr}(A^{-1}P_X).
\]
Use the unchanged marked Gaussian with its explicit insertion derivative if reading a connected response. The contact term in the scalar vacuum score is essential.

The two disks can be combined when only the final normalized noise likelihood depends on \(V\). This gives response comparison, not a bound on the magnitude or spatial decay of the actual connected response, and not permission to propagate across later unsmoothed tag changes.

For two distinct terminal variance blocks the direct cross curvature of the positive angular log weight is \(-\tfrac12\operatorname{Tr}(A^{-1}P_XA^{-1}P_Y)\); the contact scalar has no cross derivative. It decays like \(C\exp[-2c\,\operatorname{dist}(X,Y)/\max(\beta,L)]\). To see this, use a unit Lipschitz distance weight constant on each supported cell, with exponent \(c/\max(\beta,L)\). The weighted real form is at least \(H/2+\sum_XP_X\) by the terminal row-sum and range estimate, so the inverse sandwiched between the two positive \(P_X^{1/2}\) is bounded before undoing the weights. The two opposite directions each gain one exponential factor; the trace has bounded rank. After averaging, the mixed log response also has the connected covariance of the two local scores. The above analytic comparison transfers its combination with the direct term into original signed normalization up to exponentially small error; it does not bound the separate gauge-history covariance.

For \(s\ge2\) distinct variance cells, the fixed-history mixed log derivative is the sum of cyclic traces
\[
 \frac{(-1)^{s-1}}{2s}\sum_{\pi\in S_s}
 \operatorname{Tr}(A^{-1}P_{\pi_1}\cdots A^{-1}P_{\pi_s}).
\]
Each cycle gets the product of its edge-distance exponentials on the same length, by factorizing the \(P_i\)'s and applying the weighted bound to the intervening blocks. For the averaged log partition the derivatives include genuine connected gauge-history cumulants, so fixed-history cycle locality does not prove their decay.
