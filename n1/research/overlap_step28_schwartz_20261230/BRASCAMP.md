# A finite weighted covariance inequality

[Verification](VERIFY.md) · [Finite grid](ChargeLimit/BLGrid.lean)

On a finite rectangular grid write \(T_i\) for a forward shift.
The final bond in each row is inactive, so a forward difference
\(D_i f\) there is zero. The shift itself is completed to a
permutation for reindexing sums. [BLConnected](ChargeLimit/BLConnected.lean)
checks connectivity on the resulting reflecting mesh.

Take strictly positive \(w(x),a_i(x)\) with
\(w(x)a_i(x)=w(T_i x)\) on active bonds. Write \(w_i=w\circ T_i\),
\(Z=\sum_x w(x)\) and
\[
 B_{ij}(x)=a_j(x)-a_j(T_i x),\qquad
 E_m(f)=\sum_{i,x}m_i w_i(x)|D_i f(x)|^2 .
\]
Assume \(m_i>0\), \(\kappa\ge0\), and at every site
\[
 \sum_{ij}m_i w_i(x)v_i B_{ij}(x)v_j
 \ge \kappa\sum_i m_i w_i(x)v_i^2
\]
for every vector vanishing on inactive bonds. Then
[`Grid.Rates.covariance`](ChargeLimit/BLCovariance.lean)
gives, for the law \(w/Z\),
\[
   2\kappa |\operatorname{Cov}(f,g)|
      \le Z^{-1}\big(E_m(f)+E_{1/m}(g)\big).
\]
The formal statement is cross-multiplied. The curvature condition
uses the full mixed form. It also specifies how the continuation of
the rates past the last bond enters this sufficient test.

## Boundary terms

The positive generator \(P\) acts by summing
\(D_j u(T_j^{-1}x)-a_j(x)D_j u(x)\).
[Summation by parts](ChargeLimit/BLParts.lean) identifies its
Dirichlet form. [BLRange](ChargeLimit/BLRange.lean) solves
\(Pu=f-b\) for a constant \(b\). To differentiate this equation
on an active bond, write \(P_i\) for the operator with rates
\(a_j(T_i x)\). [BLBoundary](ChargeLimit/BLBoundary.lean) gives
\[
 D_i Pu=P_i D_i u+\sum_j B_{ij}D_j u+
      {\bf1}_{\text{missing backward bond}}D_i u.
\]
[BLEdge](ChargeLimit/BLEdge.lean) proves positivity of the first
term paired with \(D_i u\) in weight \(w_i\). At the other endpoint
\(D_i u\) vanishes, exactly where shifted detailed balance can fail.
The remaining boundary term is a nonnegative square.

The [weighted Bochner estimate](ChargeLimit/BLBochner.lean)
therefore yields
\(\kappa^2 E_m(u)\le E_m(Pu)=E_m(f)\).
One further use of the Dirichlet form and the scalar Young inequality
gives the stated covariance bound.
