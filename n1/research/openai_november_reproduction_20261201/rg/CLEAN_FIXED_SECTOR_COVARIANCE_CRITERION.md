# A fixed-clean-sector covariance criterion for the first shell

Use the same chart, forest, exterior and tags. Suppose the conditional positive joint law in scaled coordinates is the **actual** density proportional to \(e^{-H}\) on a product cube, with Haar Jacobian, Wilson action, predictor/noise and the lifted Pfaffian all included in \(H\). Assume a smooth Hessian with
\[
H''\succeq\kappa I,\qquad
\sup_i\sum_j (e^{a d(i,j)}-1)\|H''_{ij}\|\le\kappa/2
\]
uniformly in the cube, where \(i,j\) label coordinate blocks in the physical link metric, \(a,\kappa>0\). These hypotheses must refer to a single native chart, not a reference law with its nonlinear factors discarded.

For the reflecting scalar generator \(\mathcal L=-\Delta+\nabla H\cdot\nabla\), differentiating its Neumann Poisson equation gives the one-form operator \(\mathcal L I+H''\). On the flat cube its components have Dirichlet condition on their normal faces and Neumann conditions on the others. The identity can first be obtained on smooth compatible data and then by the corresponding quadratic forms. The one-form operator is bounded below by \(\kappa\), and its inverse in the covariance representation sends \(\nabla F\) to the gradient of the scalar Poisson solution of \(F-\mathbb EF\). If \(\nabla F\) is supported in \(A\) in the coordinate index, conjugate by the constant-on-configuration diagonal weight \(w_i=e^{a d(i,A)}\). Its only commutator comes from the Hessian; symmetry and the ratio bound give operator norm at most \(\kappa/2\) by the Schur test. The weighted inverse has norm at most \(2/\kappa\). Pairing with \(\nabla G\) supported in \(B\) gives
\[
|\operatorname{Cov}(F,G)|
 \le \frac{2}{\kappa}e^{-a d(A,B)}
                  \|\nabla F\|_2\|\nabla G\|_2 .
\]
The distance estimate uses the exact positive conditional law. The [clean lifted Pfaffian estimate](FIRST_SHELL_PFAFFIAN_INTERACTION.md) makes its contribution to the weighted Hessian \(O(\beta^{-1})\). It therefore preserves the criterion when the rest of the exact clean-sector density has fixed coercivity and weighted-row slack. Neither coercivity for the actual joint gauge/noise chart nor recombination over exteriors and hard sector boundaries is automatic. In particular this does not establish an estimate for the signed physical marginal or the same-history Ward root.
