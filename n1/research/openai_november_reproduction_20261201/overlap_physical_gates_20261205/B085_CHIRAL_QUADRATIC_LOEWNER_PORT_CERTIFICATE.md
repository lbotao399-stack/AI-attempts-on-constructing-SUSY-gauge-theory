# A quadratic, correlated certificate for the native positive-width port

Let \(M=D+aQ\) be the original positive-width reference on its invertible locus, \(U^\dagger U=I,\ Q=UU^\dagger\), and require that the actual source-complete port is chirality invariant, \(\Gamma U=U\Gamma_Q\). Assume the native normalization \(\operatorname{Re}D=D^\dagger D\) and \(\Gamma\)-hermiticity. The exact projected inverse is \(T=U^\dagger M^{-1}U\). Given the fine numerical approximation \(X\), form
\[
 R=U-MX,\qquad Y=\Gamma X\Gamma_Q,\qquad
 T_c=U^\dagger X+Y^\dagger R .
\]
The adjoint residual is \(S=U-M^\dagger Y=\Gamma R\Gamma_Q\), hence \(T-T_c=S^\dagger M^{-1}R\) exactly. No new adjoint solve is needed; this is an algebraic correction, not a runtime benchmark. Moreover with \(H_c=\Gamma_Q T_c,\ H=\Gamma_Q T\), the computed center is already Hermitian:
\[
 H_c=\Gamma_Q U^\dagger X+X^\dagger U\Gamma_Q-X^\dagger\Gamma MX,\qquad
 E=H-H_c=R^\dagger\Gamma M^{-1}R.
\]

Put \(B=D^\dagger D+aQ\succ0\); invertibility of \(M\) excludes a common zero vector of \(D,Q\). Because \(B\) commutes with \(\Gamma\), the normalized matrix \(J=B^{1/2}\Gamma M^{-1}B^{1/2}\) is a Hermitian contraction: \(B^{-1/2} M B^{-1/2}\) has real part \(I\) and hence its inverse is a contraction. Therefore, for an algebraically verified split \(R=UV+D^\dagger Z\),
\[
 -W\preceq -W_0\preceq E\preceq W_0\preceq W,\qquad
 W_0=R^\dagger B^{-1}R,\quad W=V^\dagger V/a+Z^\dagger Z .
\]
Here the row \(A=(\sqrt a\,U,D^\dagger)\) has \(AA^\dagger=B\), and \(W-W_0\) is exactly the Gram matrix of the component of \((a^{-1/2}V,Z)\) orthogonal to \(\operatorname{ran} A^\dagger\). The least common envelope \(W_0\) is attained by \(V_0=aU^\dagger B^{-1}R,\ Z_0=DB^{-1}R\); computing that minimizer is not required and not presumed cheap. A verified positive Loewner majorant of \(W\) may be used for directed arithmetic. If a residual has unresolved off-port components, their separate cost is needed; a small Euclidean residual alone does not supply it.

## Carry the correlation into the finite ordered Pfaffian

For each real linear Taylor coefficient \(\mathrm{tr}(L E)\), take the Hermitian part of \(L\). The exact support over the interval \(-W\preceq E\preceq W\) is
\[
 \sup|\mathrm{tr}(L E)|=\|W^{1/2}LW^{1/2}\|_1 .
\]
This holds at singular \(W\), since \(E=W^{1/2}JW^{1/2}\) for a Hermitian contraction on the support of \(W\); take its sign on the Hermitian product to attain the bound. A complex coefficient can be tested in any phase direction by applying this to its real part after that phase rotation. For a single source-pair entry a simpler bound is \(|E_{ij}|\le\sqrt{W_{ii}W_{jj}}\). These options retain the correlation lost by independently maximizing entries.

Apply the fixed charge conversion and the literal source/contact formulas to map \(H_c+E\) to the small ordered skew matrix. For a \(2k\)-row Pfaffian of that matrix, if the absolute known-center entries are bounded by \(b\) and the converted absolute error entries by \(\varepsilon\), then all terms of Taylor degree at least two are bounded by
\[
 (2k-1)!!\sum_{j=2}^k {k\choose j} b^{k-j}\varepsilon^j .
\]
This is simply the matching expansion; use its exact linear functional and the correlated \(W\) bound rather than this coarse bound on the linear part. Since \(\varepsilon\) is quadratic in certified residual size, this remainder is fourth order. Use the matched original prefactors and reference denominator only where certified; the polynomial remains valid for singular target/compressed skew bodies. In particular none of these deterministic estimates controls the sign of the original interacting gauge-average or replaces its source normalization.

Exact rational replay: 2,816 identities and PSD checks on 256 finite normal overlap reference systems, including 64 singular unshifted D and 256 genuine off-port residuals. The replay checks both exact corrected-center identities, both sides of the Loewner enclosure, and minimum split reconstruction. These are model algebra tests, not physical ensemble experiments.
