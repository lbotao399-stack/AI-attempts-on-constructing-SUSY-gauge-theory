# Connected signed Pfaffian expansion for separated repaired defects

This extends [the two-defect formula](WILSON_REPAIRED_DEFECT_PFAFFIAN_INERTIA.md) to an arbitrary finite family by a criterion independent of the number of blocks. Assumptions: one actual full AP reference with a gap, disjoint repair supports, and a certified isolated signed Schur gap at each block. Do not take Dirichlet inverses. All subsets below keep the same reference, boundary conditions and Pfaffian orientation.

Let \(I\) be the set of defects and let \(W_i\) be the isolated Hermitian defect block. Write \(E_{ij}=-U_i^\dagger H_0^{-1}U_j\) for \(i\ne j\) and \(E_{ii}=0\). Let \(F_i=|W_i|^{-1/2}\), \(S_i=\mathrm{sgn}\,W_i\), and define \(K_{ij}=F_i E_{ij}F_j\). Set \(b_{ij}=\|K_{ij}\|\), a real symmetric nonnegative matrix with zero diagonal. The check can use \(b_{ij}\le \|E_{ij}\|/\sqrt{\delta_i\delta_j}\) for \(\delta_i=\sigma_{\min}(W_i)\). Fix a metric \(d\) on the defect labels, and assume for some \(\mu\ge0\) that
\[
 q_\mu=\sup_i\sum_{j\ne i} b_{ij}e^{\mu d(i,j)}<1 .
\]
For decay estimates one may instead use a metric on chosen anchors if off-block decay has been converted from support separation with their actual radii.

For every subset \(A\), \(\|K_A\|\le \|b_A\|\le q_0\) by the block norm comparison and symmetric row-sum bound. Thus \(S_A+tK_A\), \(0\le t\le1\), is invertible; its Hermitian inertia is that of \(S_A\). Congruence and the original finite Schur formula give
\[
 \operatorname{sgn}(p_A/p_\varnothing)
 =\prod_{i\in A}\operatorname{sgn}(p_{\{i\}}/p_\varnothing).
\]
The sign of the common reference is not assumed positive.

For \(r(A)=\log|p_A/p_\varnothing|-\sum_{i\in A}\log|p_{\{i\}}/p_\varnothing|\), the convergent real expansion is
\[
 r(A)=\frac12\log\det(1+S_AK_A)
 =\frac12\sum_{n\ge2}\frac{(-1)^{n+1}}n
       \mathrm{Tr}\big[(S_AK_A)^n\big].
\]
The real determinant is positive from the same homotopy; the trace identity does not assume \(SK\) itself Hermitian. Expand each trace in closed block walks. For a set \(B\subseteq I\), let \(c(B)\) be the contribution of the walks whose visited set is exactly \(B\); equivalently \(c(B)=\sum_{A\subseteq B}(-1)^{|B|-|A|}r(A)\). This equivalence is exact by the finite inclusion-exclusion identity on visited sets. Thus \(r(A)=\sum_{B\subseteq A,\ |B|\ge2}c(B)\). Pair subtraction leaves only walks visiting at least three defects. In particular a three-block path with \(K_{13}=0\) starts at fourth order, whereas a triangle may start at third.

Let \(\ell(B)\) be the metric minimum spanning tree length. Every closed walk visiting \(B\) has length at least \(\ell(B)\). For each fixed \(i\) and integer \(k\ge2\),
\[
 \sum_{B\ni i,\ |B|\ge k}
    e^{\mu\ell(B)} |c(B)|
 \ \le\ \frac{\dim_\mathbb C W_i}{2}\frac{q_\mu^k}{1-q_\mu}.
\]
Indeed, for each \(n\), in the sum over walks visiting \(i\), replace the indicator by the number of occurrences of \(i\) among the \(n\) cyclic vertices. Rotate each distinguished occurrence to the start using cyclicity of the trace (also valid for rectangular interblock factors). The \(n\) possible positions cancel the \(1/n\); bound the trace at the new root by \(\dim_\mathbb C W_i\) times the product of block norms. The exponentially weighted product sums to at most the row-sum bound \(q_\mu^n\). Since \(n\ge k\), summation gives the result. This is an anchored tail, rather than a bound with total lattice volume at each anchor.

Independent algebra controls: in real scalar blocks doubled to Kramers pairs, take \(S=\mathrm{diag}(1,-1,1)\) and \(K_{12}=x,K_{23}=y,K_{13}=0\). The original signed determinant factor after taking the positive square root in complex doubled dimension is \(1+x^2+y^2\); after subtracting the pair terms, \(c(123)=\log[(1+x^2+y^2)/((1+x^2)(1+y^2))]\), starting at \(-x^2y^2\). For an all-positive triangle of scalar doubled blocks with off-diagonal \(x,y,z\), the corresponding factor is \(1-x^2-y^2-z^2+2xyz\) and the connected cubic term is \(2xyz\). In either example all the signs agree with the homotopy for the indicated small row sums.


## Separated two-pin open paths on the same repair class

For nonsingular backgrounds the exact Woodbury identity has the **plus** sign in these conventions:
\[
 H_A^{-1}=H_0^{-1}+H_0^{-1}U_A W_A^{-1}U_A^\dagger H_0^{-1},
 \qquad W_A^{-1}=F_A\sum_{n\ge0}(-S_AK_A)^nS_AF_A .
\]
For \(v,w\) fixed native pin vectors (multiply by the exact \(\gamma_5\) and charge-conjugation matrices when converting from \(H^{-1}\) to the inverse Majorana skew form), put \(v_i=F_iU_i^\dagger H_0^{-1}v\), \(w_j=F_jU_j^\dagger H_0^{-1}w\). The \(i,j\) block of the inverse series, after dropping lengths \(n<r\), has norm at most \(e^{-\mu d(i,j)}q_\mu^r/(1-q_\mu)\) in the \(F_i,F_j\)-normalized variables, by the triangle inequality along each path and the same row bound. Therefore the scalar remainder is bounded by
\[
 \frac{q_\mu^r}{1-q_\mu}
 \sum_{ij}e^{-\mu d(i,j)}\|v_i\|\|w_j\|.
\]
Alternatively the unweighted bound is \(q_0^r/(1-q_0)\) times \((\sum_i\|v_i\|^2\sum_j\|w_j\|^2)^{1/2}\) by the full operator-norm geometric series. This controls truncation of the two-pin inverse on the certified class without removing the AP dependence in the endpoint vectors. The ordered raw two-pin cofactor uses the **actual** Pfaffian factor multiplying that inverse entry (with the fixed Grassmann pin order). The above sign and connected log formula controls that specific factor; it does not average it or control a source-weighted ratio in ensemble units.

This yields a pinned many-defect vacuum comparison, with an exact orientation and locally summable connected corrections on the certified class. The original signed Ward reader is not an unmarked log determinant. The near-zero isolated blocks, construction and prevalence of repairable configurations, higher or completely transported source derivatives, and the required relative normalization by the native propagated current all remain open. No heavy-endpoint or continuum score credit.
