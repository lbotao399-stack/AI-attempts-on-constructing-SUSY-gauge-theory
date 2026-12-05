# Native Wilson complete-source mass jet without a Dirac inverse

Keep the original fixed-field Wilson–Majorana source polynomial \(\Psi(D)\) on the original AP lattice, before division by any Pfaffian, and use its ordered orthonormal coefficient norm. Set \(K=CD\) with the native unitary charge matrix \(C\). At real \(m\), \(\Psi(D)\) is isometric, by the fixed signed-complement permutation, to \(\exp(\lambda^TK\lambda/2)\). Here \(D\) may have arbitrary kernels. The calculation below supplies the derivative for all Grassmann coefficients under an actual common sea/source mass; if a marked row has explicit mass in its definition, its own derivative must be included too.

For direction \(H\) in \(D\), with \(CH\) skew, put
\[
 R=(I+D^\dagger D)^{-1},\quad L=(I+ DD^\dagger)^{-1},\quad
 \pi_H=\tfrac12\operatorname{tr}(R D^\dagger H),\quad
 U_H=\partial_H\Psi-\pi_H\Psi .
\]
Then \(\langle\Psi,U_H\rangle=0\) and the exact cross-direction identity is
\[
 \frac{\langle U_H,U_J\rangle}{\|\Psi\|^2}=
 \tfrac12\operatorname{tr}(R H^\dagger L J).
 \tag{1}
\]
The inner product is conjugate-linear in its first argument. These are inverses of positive, uniformly gapped Gram matrices, not of \(D\) or \(K\).

Proof: the exterior Gaussian kernel near coincident arguments obeys
\[
 \langle \Psi(K_1),\Psi(K_2)\rangle^2=\det(I+K_1^\dagger K_2).
\]
One proof writes the left-side unsquared sum over principal Pfaffian minors and expands the block Pfaffian with diagonal blocks \(K_2,-\overline{K_1}\) and off-diagonal blocks \(-I,I\). Squaring and eliminating the identity off-diagonal by block operations gives the stated determinant (the unsquared sign is fixed by the constant coefficient at zero; near the diagonal the kernel is nonzero). Take one holomorphic derivative of the logarithm at the second argument to obtain \(\pi_H\). Taking a second, conjugate-first-argument derivative gives the squared-norm-normalized perpendicular Gram, because the subtraction from differentiating the denominator is exactly the parallel product. The matrix calculation uses \(I-K (I+K^\dagger K)^{-1}K^\dagger=(I+KK^\dagger)^{-1}\). Unitary \(C\) converts the resulting trace into (1).

## Native bare mass and local response

For the common bare-mass jet \(H=I\), \(\|U_I\|/\|\Psi\|\le \sqrt{6|\Lambda|}\); this keeps the actual lattice Dirac matrix, sea, prescribed AP boundary and complete source norm. More generally for \(H=\sum_x v_x P_x\) with \(P_x\) the original site projection and \(v_x\) real, the perpendicular bound is \(\sqrt{6\sum_x |v_x|^2}\), by the Hilbert–Schmidt contraction in (1). The actual parallel term is **not** claimed to vanish, as it can be extensive for Wilson. In particular no use is made of the adjoint-overlap spectral-circle cancellation.

At two actual distinct mass locations,
\[
 |g_{xy}|=\tfrac12|\operatorname{tr}(R_{yx}L_{xy})|
 \le6 q^{2\lceil d(x,y)/2\rceil},\qquad
 q=M^2/(1+M^2),
\]
where \(M\) is any uniform bound on \(\|D\|\), and \(d\) is the cyclic graph distance (the AP seam is a unitary sign). Indeed \(D\) has range one, and each of \(R,L\) is a norm-convergent series in \((M^2I-D^\dagger D)/(1+M^2)\), or its left analogue, with coefficient \(1/(1+M^2)\); the first possible nonzero block is at order \(\lceil d/2\rceil\), and the geometric tail gives \(q^{\lceil d/2\rceil}\). The internal block is 12-dimensional. Thus the connected source-vector jet has a uniform local bound independent of any small Dirac eigenvalue, even at the actual light masses of the project. This is a coefficient Gram, not a physical Ward contact or a claim of a cutoff-uniform signed/current-normalized margin.

## Keep the moving absolute reference's true response

Write \(F_j\) for the complete real raw signed rows and \(A=\sum_j\lambda_j|F_j|\), with their original weights. Let \(a=\int WA\), \(\mu_j=\int WF_j/a\), where \(W\) is the original mass-independent Wilson weight. On \(A>0\) write \(r_j=F_j/A\). The common real Wilson mass has real \(\pi=\pi_I\) by gamma-five Hermiticity (since \(D^\dagger=\gamma_5 D\gamma_5\), \(L=\gamma_5 R\gamma_5\), and \(R D^\dagger=D^\dagger L\)). Define \(\epsilon_j=F'_j-\pi F_j\); for mass-independent linear rows \(\epsilon_j\) is the same row applied to \(U_I\), bounded pointwise by its actual dual source norm times \(\sqrt{6|\Lambda|}\|\Psi\|\). With any explicit derivative of the row added separately, set \(e_A=\sum_j\lambda_j\operatorname{sgn}(F_j)\epsilon_j\). At regular masses, differentiation retains
\[
 \mu'_j=\frac{\int W\epsilon_j}{a}
          -\mu_j\frac{\int We_A}{a}
          +\operatorname{Cov}_{WA/a}(r_j,\pi).
 \tag{2}
\]
At raw-row zero sets of positive measure use the one-sided derivative of \(|F_j|\), so that \(e_A=A'-\pi A\); formula (2) is still valid one-sided with the first two terms written as the displayed original Haar integrals. For nonzero analytic rows common zero loci are Haar-null, and bounded finite-volume polynomial derivatives justify dominated differentiation with the usual almost-everywhere derivative.

The covariance in (2) is indispensable. Normalizing the source vector pointwise and discarding its parallel derivative would miss this outer term even when every local quotient is momentarily constant along its own ray. This identity separates intrinsic jet size from the one physical mass-reweighting response to measure on the original exterior. There is no score change and no physical light endpoint sign inferred.

Companion replay: 3,437 exact rational comparisons across 92 skew mass fixtures (including zero matrices), 89 moving-reference quotient fixtures, and 47 local Gram-resolvent subtraction fixtures. Finite arithmetic verifies the coefficient-Gram identity independently by the explicit recurrence for all principal Pfaffian coefficients and their directional derivatives. Wilson locality is the analytic calculation above, not inferred from the fixtures.


## The retained parallel trace is itself quasi-local in the actual gauge links

For the common jet write \(T(D)=R D^\dagger\), so \(\pi_x=\tfrac12\operatorname{tr}P_x T(D)\) and \(\pi=\sum_x\pi_x\). When one actual bond changes, put \(E=D_U-D_V\), supported on the two endpoints with the original Wilson spin projections; \(\|E\|_1\le c\|\operatorname{Ad}U_e-\operatorname{Ad}V_e\|\) with fixed spin/color constant. The exact Gram-resolvent subtraction is
\[
 T(D_U)-T(D_V)=R_U E^\dagger
 -R_U(D_U^\dagger E+E^\dagger D_V)T(D_V).
\]
Since \(\|R_U\|\le1,\ \|T(D_V)\|\le1/2,\ \|D_i\|\le M\), its trace norm is at most \((1+M)\|E\|_1\), and the original \(|\pi(U)-\pi(V)|\le (1+M)\|E\|_1/2\). There is no division by a marked mean or by a raw row. For the density at a specific site \(x\), the first term is zero when \(x\) is not an endpoint. The second middle factor is supported in the fixed one-step enlargement \(B_e\) of the endpoints. Each outer factor on the \(x,B_e\) block has the same two-hop geometric decay as above, with at most one extra step for \(D_V^\dagger\). Thus for uniform \(M\) there exist \(C_M<\infty\) and \(0<q_M<1\) independent of volume and the original AP boundary,
\[
 |\pi_x(U)-\pi_x(V)|\le C_M q_M^{d(x,e)}\|\operatorname{Ad}U_e-\operatorname{Ad}V_e\|.
\]
Combine the block bounds over the finitely many sites in \(B_e\) and use \(|\operatorname{tr}(P_x QP_x)|\le12\|P_x QP_x\|\). Telescoping over several links gives the corresponding sum of local scores. This is an actionable exterior-control identity for the genuine \(\pi\) covariance of (2), not a mixing or observable-specific covariance estimate by itself.
