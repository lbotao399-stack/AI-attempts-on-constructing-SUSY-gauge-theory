# Ordered contacts for one strength spectator

## 1. Variables and normalization

Use the doubled Wilson family of `Paper` at \(N,\beta,c\). Denote the two-link product by \(V\), the opposite-seam overlap by \(D=D(V)\), and the target on-site charge matrix by \(C\). Thus \(C^T=-C\), \(C^2=-I\), and the Gaussian uses \(CD\). Write \(p_0\) for the empty density and \(X_{ij}\) for the ordered density with \(\lambda_i\lambda_j\). Both densities include the original Wilson weight divided by the same **integrated** empty partition function. In particular neither is obtained by dividing a pointwise insertion by a pointwise Pfaffian.

The comparison is with [the centered equation (4)](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md), [the two orientations (2)](../overlap_adjoint_20261205/ward20_current_and_defect.md) and [the separated variation analysis](../native_referee_source_packet111_20261230/PR1639-Step25-actual-raw-exact-separated-variation-to-centered-Wick-equation-deletions-dec30.md). In that comparison \(C_{\rm original}=-C\), hence \(C_{\rm original}^{-1}=C\). All equalities below are for the target array. No transport of a measure between the original and doubled lattices is used.

## 2. Resolving a centered four-slot insertion

Let \(L\) be the derivative of \(D\) along the stored left link turn and \(g\) the corresponding scalar weight derivative in logarithmic coordinates on nonzero support. Set \(M=CL\) and
\[
  [ij]=\lambda_i\lambda_j-C_{ij},\qquad
  F_M=\tfrac12\sum_{jk}M_{jk}\lambda_j\lambda_k.
\]
The order is \(i,j,k,l\). In [Four.lean](TargetForceContacts/Four.lean), `expand_four` gives
\[
\begin{aligned}
 [ijkl]={}&\lambda_i\lambda_j\lambda_k\lambda_l
 -C_{ij}\lambda_k\lambda_l+C_{ik}\lambda_j\lambda_l-C_{il}\lambda_j\lambda_k\\
 &-C_{jk}\lambda_i\lambda_l+C_{jl}\lambda_i\lambda_k-C_{kl}\lambda_i\lambda_j\\
 &+C_{ij}C_{kl}-C_{ik}C_{jl}+C_{il}C_{jk}.
\end{aligned}
\]
Indices may coincide. The transpose here is a plain transpose. From \((LC)^T=-LC\) we obtain \(M^T=-M,\ CM=-L,\ MC=-L^T\) and \(\sum M_{jk} C_{jk}=\operatorname{tr} L\). Contracting the six single contacts and three double contacts gives
\[
 \tfrac12\sum_{jk}M_{jk}[ijkl]=
 [il]F_M-\tfrac12\operatorname{tr}(L)[il]
  +\sum_k L_{ik}\lambda_k\lambda_l+\sum_k L_{lk}[ik].
\]
Add \(g[il]+\tfrac12\operatorname{tr}(L)[il]-\sum_k L_{ik}[kl]\).
The scalar remainder \((LC)_{il}-\sum_k L_{lk} C_{ik}\) vanishes by the same skew relation. The resulting [ordered identity](TargetForceContacts/Force.lean) is
\[
  R_{il}=[il]\,(g+F_M)+\sum_k L_{lk}\lambda_i\lambda_k.
\]
In particular, discarding the scalar term before converting both pairs would give a different answer.

## 3. The raw force integrates to zero

Write \(W_y=\sum_l v_l\lambda_l\) for the actual strength letter with fixed orientation and spin, so \(v\) is supported at \(y\) and \(\|v\|_2\le\sqrt3\). Take \(i=(x,r,a)\). The assumption \(x\ne y\) gives \(\sum_l v_l[il]=\lambda_i W_y\). Thus `split_force` in [Spectator.lean](TargetForceContacts/Spectator.lean) yields the raw force times \(\lambda_i W_y\) plus the signed pair from [the row calculation](../target_overlap_row_20270101/TargetOverlapRow/Joint.lean). At zero Wilson weight the two *weighted* expressions agree by zero multiplication. There is no logarithmic differentiation at a zero.

For a turn at \(z\), the second separation condition is \(z\ne y\). This makes the strength coefficient invariant under the turn of the first fine link. [Parts.lean](TargetForceContacts/Parts.lean) applies `Paper.link_identity` to the product with a smooth scalar multiplier also invariant under this turn. It supplies integrability and a zero signed integral for the raw term. The outgoing multiplier is one. For \(z=x-\hat\mu\), the multiplier is \((\operatorname{Ad}V_{z,\mu}^{-1})_{ab}\) and the turn has color \(b\). Conjugation of the Pauli matrix of color \(b\) by its own arc leaves it fixed. [Fixed.lean](TargetForceContacts/Fixed.lean) proves the exact invariance required for each summand. This keeps the incoming random factor inside the same integral.

The two raw terms therefore drop out after integration. [Exact.lean](TargetForceContacts/Exact.lean) proves the equality for `IsCutoff` alone. For the physical generator \(-i\sigma_a/2\), the turn parameter has derivative \(-1/2\). Including \(g_{\rm YM}^2/2=2/\beta\) gives the total factor \(-1/\beta\). For \(1+2m<d(y,x)\) both links have a distant endpoint, namely \(x\). Applying the signed-row bound with `OnSupport` and the incoming absolute row sum \(\le\sqrt3\) yields the first estimate of [README](README.md). All differentiated rows still sum over the entire lattice.

## 4. The fermion equation requires no index guard

In [Equation.lean](TargetForceContacts/Equation.lean) the raw equation is \(DX=p_0 C\), including singular fields. The centered version is
\[
 D(X-p_0C)=p_0(I-D)C.
\]
This follows before gauge integration. Off the diagonal at distance greater than \(1+2m\), replace \((I-D)C\) by
\[
 -\gamma_5(P-P_m)C
\]
where \(P_m\) is the finite-propagation polynomial of the Hermitian Wilson matrix in the original projector approximation. The identity term vanishes, and the polynomial vanishes there because both spin matrices preserve sites. Its remainder has norm at most \(256(511/512)^m\) on every regular field. See [Charged.lean](TargetForceContacts/Charged.lean) and [Tail.lean](TargetForceContacts/Tail.lean).

The resulting density against any coefficient vector \(v\) satisfying the support and regular-set continuity assumptions in [Vacuum.lean](TargetForceContacts/Vacuum.lean) is bounded by
\[
  256(511/512)^m\,B\,|p_0|,\qquad \|v\|_2\le B.
\]
The estimate extends by zero outside nonzero Wilson support. The integral of \(|p_0|\) is exactly one by the mass-coefficient positivity and normalization. The true strength vector permits \(B=\sqrt3\). A second measurable multiplier bounded by one preserves the estimate. Finite deterministic sums cost their absolute coefficient sum, so exponential decay dominates every fixed polynomial as stated in `separated_limit`.

## 5. Boundary of the result

The force identity is for a signed integral. Taking absolute values before the Haar cancellation would require a different estimate. The fermion bound is absolute before that integration. Only one strength letter was used, so second spectator derivatives vanish. For additional letters, mixed contacts and derivatives of spectators can survive. The strength is a specified oriented plaquette. Replacing it by another discretization requires the corresponding combination of insertions and their support checks. No choice of a limiting theory, no vacuum-energy sign and no downstream supersymmetry statement is used.
