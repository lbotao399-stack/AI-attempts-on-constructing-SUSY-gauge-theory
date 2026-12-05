# Positive-gap native AP trial annulus without a transfer inverse

Retain the real AP operator Hilbert space, the actual Gauss-positive transfer \(T\), the true source \(U,V\), and the physical separated \(n=N/3\) normalization of AP_NATIVE_ODD_TWO_SIDED_TRIAL_BAND. Write \(a=N/6\) as there, but for the trial use left and right multiplication \(\mathcal L,\mathcal R\) by \(T^{a/2}\) and the same genuine odd trial \(Y=T^{n/2}\widetilde A T^{n/2}\). At positive eigenvalues \(t,s\), a bounded Cayley square is
\[
 q(g)=\left(\frac{t^{a/2}-s^{a/2}}{t^{a/2}+s^{a/2}}\right)^2
       =\tanh^2(ag/4),\qquad g=|\log(t/s)|.
\]
It is only used to prove estimates, never evaluated by inverse transfer powers. For the desired open annulus \(\Lambda_-/N<g<\Lambda_+/N\) with \(0\le\Lambda_-<\Lambda_+\), put \(q_\pm=\tanh^2(\Lambda_\pm/24)\). Choose \(q_-<\theta<q_+\) and \(\rho=\min(\theta-q_-,q_+-\theta)>0\). The exact trial maps are
\[
 X=(\mathcal L+\mathcal R)^2Y,\qquad
 J=((\mathcal L-\mathcal R)^2-\theta(\mathcal L+\mathcal R)^2)Y .
\]
On every pair \(J=(q(g)-\theta)X\). Consequently \(X^*(1-P_{\mathrm{ann}})X\preceq\rho^{-2}J^*J\), including both boundary gaps and exact \(g=0\) in the outside region. Transfer-null endpoints vanish due to the original \(n/2\) end factors. With \(G=X^*X\), \(H=X^*U\), and \(C=C(n)\), the same argument as the low-band trial gives
\[
 G_n((\Lambda_-/N,\Lambda_+/N))\succeq(\alpha-\epsilon)^2 C(n)
\]
when \(G>0\), \(J^*J\preceq\rho^2\epsilon^2 G\), \(H^*G^{-1}H\succeq\alpha^2 C\), and \(0\le\epsilon<\alpha\). In particular a perfectly conserved trial supported entirely at exact zero will fail the leakage criterion for any \(\epsilon<1\). The certificate requires both approximate concentration in this bounded window and actual overlap with the source, not merely tiny commutator norm.

The double degree is consistent with the native AP trace: each \(X,J\) inserts total time power \(a\), same as \(U\), so their Gram and cross products use \(2n+2a=N\). Expanding the polynomials uses only separated clocks between \(n\) and \(N-n\); for \(12\mid N\) all the shifts are integral. Otherwise the true positive fractional transfer powers are necessary. No UV/contact evaluation is hidden by the trial residual. The same finite generalized eigenspace procedure now optimizes this shifted quadratic commutator residual over the genuine trial dictionary. The actual interacting matrix inputs and uniform physical overlap/renormalized scale remain unproved.

The exact replay checks 337 rational identities or \(2\times2\) Loewner assertions on 24 graded finite-transfer dictionaries, with exact zero, interior, and high-gap pair blocks. It tests the true quadratic residual on every pair and certifies an annulus excluding the exact zero block. No physical score claim.

