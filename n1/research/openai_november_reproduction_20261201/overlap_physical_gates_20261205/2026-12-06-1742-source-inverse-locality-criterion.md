# From the new complete-source inverse to an amputation locality criterion

Use the [upstream exact source proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/0ae1ee7f77a6c5c5fa0fa2c26223755685f58e26/n1/research/overlap_adjoint_20261205/full_source_legendre_axial_dec07.md) after the literal original gauge integral. Write \(G_b=s_b I+K_b\), \(s_b=(1+b^{-1})/2\), \(K_b^*=-K_b\). Its inverse \(F_b=G_b^{-1}\) is uniformly bounded. This controls physical amputation at fixed positive resolution, but does not itself give decay in any local gauge-covariant frame.

For any anti-Hermitian comparison \(K_{b,R}\), put \(F_{b,R}=(s_b I+K_{b,R})^{-1}\). For any Schatten norm including operator norm,
\[
\|F_b-F_{b,R}\|_p\le s_b^{-2}\|K_b-K_{b,R}\|_p .
\]
This is the resolvent identity with both exact accretive inverse bounds. On cells retain actual spin/color blocks. As one option take the distance-\(R\) truncation of \(K_b\) (anti-Hermiticity is preserved). If its maximal unweighted block row sum is \(L_R\) (also controls column sums), any weight by \(e^{a\,d(x,X)}\) perturbs it by at most \((e^{aR}-1)L_R\) in operator norm by weighted Schur. Choose \(aR=\log(1+s_b/[2(1+L_R)])\). The conjugated inverse has norm at most \(2/s_b\) by the Neumann estimate. Hence
\[
\|P_Y F_{b,R} P_X\|\le (2/s_b)e^{-a\,d(X,Y)}.
\]
There is no smallness supposition on \(K_b\) itself. In \(d=4\) and fixed cell dimension this gives volume-normalized squared amputated tail at distance \(\ell\) bounded by \(C s_b^{-4}V^{-1}\|K_b-K_{b,R}\|_2^2+C s_b^{-2}a^{-4}e^{-a\ell}\) for \(a\le1\) (reduce the exponent if needed using the standard spherical sum). Thus a proven connected-source truncation error and a truncated row budget would suffice for quadratic locality. A true long-range dressing or higher connected coefficients require separate work. In particular the recent *auxiliary-terminal* quadratic bound on an auxiliary-positive tilt is not a bound on \(K_b=b^{-1}\mathbb E_0[Q_b(D^{-1}-I)Q_b^\dagger]\) of the original physical vacuum.

Algebraic stress test: on an even spatial ring, take \(S\) the antipodal shift, \(S=S^*=S^{-1}\). Let \(J=\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right)\) act in chirality space and double it by a real Kramers pair. \(G=sI+\kappa S\otimes J\otimes I_2\) has scalar Hermitian part \(sI\), standard chiral Hermiticity for \(\Gamma=\operatorname{diag}(1,-1)\), charge symmetry for \(C=I\otimes\operatorname{diag}(1,-1)\otimes J\), and the commuting Kramers antiunitary. Nevertheless \(G^{-1}=(sI-\kappa S\otimes J\otimes I_2)/(s^2+\kappa^2)\) has order-one amplitude at antipodal separation for fixed \(\kappa>0\). Consequently the exact new amputation bound, circle relation and charge/chirality alone cannot imply locality. This is not a native Wilson gauge history and is not a counterexample to the original locality gate.
