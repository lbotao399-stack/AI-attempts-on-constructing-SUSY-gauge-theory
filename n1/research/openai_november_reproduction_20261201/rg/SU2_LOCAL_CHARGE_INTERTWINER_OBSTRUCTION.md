# Sharp local obstruction to a charged-transfer intertwiner bound

Use the actual finite-volume original zero-\(\theta\) canonical Wilson–Majorana transfer and charge projection, and the charged interval notation of the temporal-tail packet. The precise canonical source is 47d2c5de6e57f84328261c47aefac4ae17a6a7fb, signed_mass_transfer_boundary.md. This is an operator statement before the thermal current state is chosen, and applies throughout the original real negative mass cap. It does not infer a counterexample for a particular current state.

## 1. Single-link charge insertion in the actual positive transfer

Fix a spatial edge \(e=(x,y)\) on a plaquette with four distinct edges and an irreducible spin \(J>0\). Let \(\rho=V_J(x)\otimes V_J^*(y)\). The physical one-link isometry \(B_J:\mathcal H_0\to\mathcal H_\rho\) multiplies by the vectorized matrix \(D^J(U_e)/\sqrt{d_J}\), \(d_J=2J+1\). Both spaces impose the **original** Gauss projection on fields and occupations, tensoring the stated static charge only for the second. Let \(T_\sigma=A_\sigma^{1/2}K_\sigma A_\sigma^{1/2}\) be the actual transfer (equivalent by the correct unitary polar changes to \(X_\sigma\)), with \(A=vF_m\), and \(K\) the product of original one-link central Wilson convolution operators. The original scalar spatial multiplication and matrix Fock multiplier act independently of the added static carrier. \(B_J\) therefore intertwines \(A_0^\nu,A_\rho^\nu\) for real \(\nu\), but does not in general intertwine \(K\).

A prospective proof with \(B_J^*T_\rho B_J\preceq C T_0\) cannot succeed at any finite \(\beta\), even at fixed original geometry. To see this, consider
\(\phi_\ell(U)=\chi_\ell(U_{\mathrm{plaq}})\otimes|0\rangle_{\mathrm{Fock}}\)
in the neutral physical space, for \(\ell\ge J\). It has norm one by Haar orthogonality, and is a simultaneous \(K\)-eigenvector: spin \(\ell\) on each of the four plaquette edges, spin zero on the remaining links. Choose the plaquette orientation with edge \(e\) positive. Only this edge changes upon dressing \(B_J\phi_\ell\). Its exact spin distribution is
\[
 \left\|P_j^{(e)} B_J\phi_\ell\right\|^2
      =\frac{2j+1}{(2\ell+1)(2J+1)},\qquad
        j=|\ell-J|,|\ell-J|+1,\ldots,\ell+J.
\]
Indeed integrate the product of the other three plaquette links, which has normalized Haar, leaving \(1/d_\ell\) times the sum over all old matrix indices. The isometry supplies \(1/d_J\) and sums all carrier indices. By orthogonality of the Clebsch–Gordan basis and matrix coefficients, the \(j\)-summand of this sum has Hilbert–Schmidt weight \(d_j^2/d_j=d_j\). The same argument works in the gauge-invariant charged Hilbert space since \(B_J\phi_\ell\) is already invariant under the combined action; no unprojected state is being tested.

Writing \(n=2\ell+1\), the Wilson eigenvalue is proportional to \(I_n(\beta)\) with common factor independent of \(\ell\). Positive Bessel series imply, with \(k=2J\),
\(
 I_{n-k}(\beta)/I_n(\beta)\ge (2/\beta)^k n!/(n-k)!
\)
by comparing each term after factoring the two leading powers. Thus
\[
 \frac{\langle B_J\phi_\ell,K_\rho B_J\phi_\ell\rangle}
      {\langle\phi_\ell,K_0\phi_\ell\rangle}
 \ge \frac{2(\ell-J)+1}{(2\ell+1)(2J+1)}
       (2/\beta)^{2J}\,\frac{(2\ell+1)!}{(2\ell+1-2J)!}.
\]
This tends to infinity with \(\ell\). The remaining plaquette edges and all spectator kinetic eigenvalues cancel exactly. At fixed finite volume \(A\) is invertible with bounded inverse on its corresponding physical spaces throughout the original cap. The neutral test vector \(A_0^{-1/2}\phi_\ell\) turns the quotient for \(T\) into exactly the one just computed, because \(B_J\) commutes with \(A^\nu\) in the stated intertwining sense. This tests the **actual** interacting canonical transfer at a matched cutoff and full Fock dimension, not an auxiliary pure gauge change. The result transfers unitarily to \(X\), with its transported isometry.

## 2. A sharp weighted substitute at an individual cut

Let \(P_\ell^{(e)}\) be the spin decomposition on the marked edge; it commutes with the Gauss projections. The rest of \(K\) commutes with the dressing. For arbitrary neutral \(f\), at most \(2J+1\) incoming \(\ell\)'s fuse to an output \(j\). Cauchy in this finite band and the isometry give
\[
 \langle B_J f,K_\rho B_J f\rangle
 \le d_J \sum_\ell
 \left(1+\frac{2(2\ell+1)}{\beta}\right)^{2J}
 \langle P_\ell^{(e)} f,K_0 P_\ell^{(e)} f\rangle.
\]
For the coefficient, \(I_{\nu+1}/I_\nu\le1\) follows from its integral representation: integrating by parts expresses the ratio as the mean of \(t\in[-1,1]\) under weight \(e^{\beta t}(1-t^2)^{\nu-1/2}\). Then the standard verified recurrence \(I_{\nu-1}=I_{\nu+1}+(2\nu/\beta)I_\nu\) bounds each step lowering order by \(1+2\nu/\beta\); increasing orders cost at most 1. Up to the fixed band factor the growth power \(2J\) cannot be improved for all \(f\), by the lower bound above. At the actual dressed cut, apply the inequality to \(f=A_0^{1/2}u\). It charges the required kinetic Casimir moment of the **actual current vector at that cut**, not a vacuum trace moment or unsigned Pfaffian. This estimate concerns a single step only; it cannot be iterated as an operator power inequality since the charged transfer can leave the range of \(B_J\).

## 3. What this proves about the long temporal-current invoice

An endpoint-local comparison independent of the current's edge spin distribution is false even for the one-step, single-link charge injection. Thus the sought current-sandwiched norm at nonempty \(r\)-interval needs either such a source-sensitive moment bound plus a multi-step charged transport argument, or a thermally integrated comparison exploiting locality of charge and original signed-current amplitudes. Positivity of the untouched fast-pivot Pfaffian and boundedness of the open-line isometry do not give either premise. Vacuum polynomial Casimir moments are not bounds on the normalized actual current state; replacing the latter could change the prescribed two-history denominator. This does not imply a negative result for physical current correlation tails, or change a score.
