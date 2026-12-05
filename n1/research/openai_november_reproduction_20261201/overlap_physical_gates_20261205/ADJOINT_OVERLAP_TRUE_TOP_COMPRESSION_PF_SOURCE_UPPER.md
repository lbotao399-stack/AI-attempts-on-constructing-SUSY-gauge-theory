# Exact cutoff-uniform full overlap / positive top-compression bound

This packet uses the actual half-normalized massless adjoint overlap operator, not the earlier massive reference as terminal. Write \(D=(I+V)/2\) where V is unitary, on the finite AP Hilbert space at the actual gauge history. Thus \(\operatorname{Re}D=D^\dagger D\) and \(\|D\|\le1\). Use \(A=CD\) skew, \(K=\ker Q_b\), \(H=K^\perp\), for the literal normalized covariant rooted-tree average. In the real adjoint representation all its transports are real orthogonal in color and spin independent; hence the orthogonal split is compatible with the Majorana C pairing, and with \(\gamma_5\). In a real orthonormal site-color split extended trivially on spin, C remains block diagonal and unitary. Let \(T_b\) denote the positive terminal represented by the correctly normalized Pfaffian on K. If a top coefficient is expressed in a different \(B=b^{-1/2}Q_b\) exterior basis, convert by the exact basis-volume factor to this matched compression; no factor is inferred from pressure or silently suppressed.

## Schur is itself half-normalized overlap-circle

When \(D_{KK}\) is invertible, define \(S=D_{HH}-D_{HK}D_{KK}^{-1}D_{KH}\). For any u on H put \(v=(u,-D_{KK}^{-1}D_{KH}u)\), so \(Dv=(Su,0)\). Then exactly
\[
 \operatorname{Re}\langle u,Su\rangle
 =\operatorname{Re}\langle v,Dv\rangle=\|Dv\|^2=\|Su\|^2.
\]
Polarization gives \(\operatorname{Re}S=S^\dagger S\); \(2S-I\) is an isometry and hence unitary in finite dimensions. In particular \(\|S\|\le1\), uniformly in the cutoff, block rank, configuration, collar, and inverse size of the eliminated block. With the invariant split \(\gamma_5S\gamma_5=S^\dagger\) by Schur of the original gamma-five Hermiticity. This is only the operator-level circle property; it does not give a local overlap kernel or reflection positivity for S.

The Majorana block skew congruence has determinant 1 and factors
\[
 \operatorname{Pf}A=\pm\operatorname{Pf}(C_KD_{KK})\operatorname{Pf}(C_HS),
 \quad
 \frac{|\operatorname{Pf}A|}{T_b}=|\operatorname{Pf}(C_HS)|\le 1.
\]
The sign depends only on the paired orthogonal basis orientation and the remaining signed effective Pf; no positive full sign is used. The log ratio is \(\frac14\log\det(S^\dagger S)\le0\), with \(-\infty\) for an unsaturated effective zero. For a spectrum \(s_j^2\) of \(S^\dagger S\), it is equivalently \(-\frac14\int_0^1 \#\{s_j^2<t\}\,dt/t\). This exact spectral loss has no converse bound without low spectral control.

## Retain the original blocked source and remove even compressed zeros

A retained decomposable source \(\omega=w_1\wedge\cdots\wedge w_{2k}\), whose w_i lie in H (e.g. actual adjoint \(B^\dagger v_i\)), is unchanged by the skew triangular change of variables when the K variables are integrated out first. Its full raw source coefficient factors as \(\operatorname{Pf}(C_KD_{KK})\) times the identical retained insertion evaluated with \(C_HS\). In an orthonormal source-adapted basis the latter is the source wedge norm times a complementary skew compression Pfaffian. Its matrix has norm at most one, so
\[
 |{\cal F}_{\omega}(A)|\le T_b\|\omega\|
\]
without any mass denominator, minimum singular value, invertible source hypothesis, or dependence on block rank. For a finite sum of decomposable source terms use the actual sum of wedge norms; alternatively a general form requires its decomposable projective norm, not a dimension-free Euclidean-form claim. B scaling is explicit in the w_i (for coisometric Q_b, \(\|B^\dagger v_i\|=b^{-1/2}\|v_i\|\)). If the given source has a K component, use a separate source-minor estimate: an eliminated zero mode may be saturated and the factor T_b then cannot hold in general.

For singular \(D_{KK}\) the inequalities extend with the **same** matched terminal: replace D only for a limiting proof by \(D_\epsilon=(1-\epsilon)D+\epsilon I\). It is invertible on every compression since \(\operatorname{Re}D_\epsilon\ge\epsilon I\). Further,
\[
 \operatorname{Re}D_\epsilon-D_\epsilon^\dagger D_\epsilon
 =\epsilon(1-\epsilon)(I-\operatorname{Re}D)\succeq0 ,
\]
so the same lift gives a contractive Schur S_\epsilon. Continuity of the full raw source polynomials and residual Pfaffian yields both inequalities as \(\epsilon\to0\), requiring no uniform inverse bounds. There is also a direct reason: if \(u\in K\) satisfies \(D_{KK}u=0\) then \(\|Du\|^2=\operatorname{Re}\langle u,D_{KK}u\rangle=0\), hence a full zero mode in K cannot be saturated by H-only sources. The entire theorem is meaningful in the trivial-volume/top-zero case without defining a ratio there.

## Actual same-history partitions and shell meaning

On the original Wilson/collar history \(dW_\beta\), unnormalized partition and raw source comparisons are \(|\int\operatorname{Pf}A\,dW_\beta|\le\int T_b\,dW_\beta\) and \(|\int {\cal F}_\omega(A)\,dW_\beta|\le\int T_b\|\omega\|\,dW_\beta\). The exact normalized terminal reweighting keeps the sign of the full Pf and every inserted source; conversion to the original normalized massless law still divides by its actual signed ratio \(Z_{\rm massless}/Z_{\rm top}\), with no proved lower. All beta contacts therefore remain. The theorem is pointwise on the common history and is independent of pressure estimates. In nested skew elimination at any *existing* effective overlap S, the exact algebra applies again if the next split is C compatible. Its Schur quotients remain contractions; eliminated block Pf factors can be kept explicitly on the same history. This is not a proof of positive endpoints, of locality of repeated effective block fields, of a nonvanishing overlap current, or of a continuum/critical trajectory.

## Exact retained Cayley spectral loss and a quantitative shell criterion

Where D itself is invertible, circle identity gives \(D^{-1}+D^{-\dagger}=2I\). Set \(J=-i(D^{-1}-I)\), a Hermitian operator on the actual background, and \(J_H=P_HJP_H|_H\). The block inverse identity on the **same** orthogonal retained subspace gives
\[
 S^{-1}=I_H+iJ_H,\qquad -\log\left(\frac{|\operatorname{Pf}A|}{T_b}\right)
 =\tfrac14\operatorname{Tr}_H\log(I_H+J_H^2)
 =\tfrac12\int_0^\infty \frac{u}{1+u^2}\,n_{|J_H|>u}\,du .
\]
In particular it is the compression of the Hermitian Cayley reader that must be estimated, not the ambient \(|D|^{-1}\) or leading pressure. As a pointwise sufficient upper bound on loss without assuming a lower singular gap, expand actual eigenprojections \(J E_I\) in disjoint spectral shells. The Hilbert–Schmidt triangle gives
\[
 -\log(|\operatorname{Pf}A|/T_b)\le\tfrac14\|J_H\|_{\mathrm{HS}}^2
 \le \tfrac14\left(\sum_I\|P_HJE_IP_H\|_{\mathrm{HS}}\right)^2
 \le \tfrac14\left(\sum_I \sup_{u\in I}|u|\;\operatorname{Tr}(P_H E_I P_H)\right)^2.
\]
For the last inequality use \(\|XE^\dagger\|_1\le\|X\|_{\mathrm{HS}}\|E\|_{\mathrm{HS}}\) with \(E=P_H E_I\) and \(\|J E_I\|_{\rm op}\) bounded in the shell, then \(\|\cdot\|_{\mathrm{HS}}\le\|\cdot\|_1\). Thus even an arbitrarily small singular value of D need not cost appreciable log ratio if its retained projection weight is correspondingly small; conversely an exact retained zero gives infinite logarithmic loss. A cruder projection-free upper bound is obtained by replacing \(n_{|J_H|>u}\) by \(\min(\dim H,n_{|J|>u})\), from separate positive/negative eigenvalue interlacing. For independent shells or separated scales no cancellation is presumed in the sum. An estimate for the actual native retained spectral weights, and signed cancellation if present, remains to be supplied; this contains no hidden lower Pf assumption.
