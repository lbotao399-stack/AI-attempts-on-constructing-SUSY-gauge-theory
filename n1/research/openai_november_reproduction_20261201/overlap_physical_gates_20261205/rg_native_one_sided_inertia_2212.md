# One-sided native relative inertia on a compact exterior

Use the original AP adjoint overlap \(A=\Gamma_5D\) with normalization \(D=(I+\Gamma_5\operatorname{sign}W)/2\). Write counts in complex multiplicity throughout, or divide every trace, index, rank and count by two for the quaternionic convention. Let \(N_A(s)\) count eigenvalues \(<s\); let \(z_\pm\) be chiral counts at the true kernel, \(z=z_++z_-\), \(I=z_+-z_-\), and \(d=\dim A\), in the chosen convention.

## Direction of the chiral relation

Let \(R=\Gamma_5-A\). The exact GW relations give \(\{R,A\}=0\) and \(R^2=I_{\rm id}-A^2\). Thus \(R\) is invertible between \(+s\) and \(-s\) eigenspaces for \(0<s<1\). On the \(\pm1\) endpoint spaces it vanishes, so \(\Gamma_5=A\) there. The trace of chirality on the nonendpoint nonzero pairs vanishes, since both \(A\) and \(R\) have zero trace on each pair. Therefore the unit endpoints have imbalance \(e_+-e_-=-I\). At \(0<s<1\) off the spectrum,
\[
 N_A(s)+N_A(-s)=d+I,\qquad
 n_A^+(s)=2N_A(s)-d-I-z ,
\]
where \(n_A^+(s)\) counts the strictly positive singular values of \(D\) below \(s\). The second identity excludes all null vectors and retains the index endpoint correction. In a true mixed physical massless/positive-mass pair restricted to common massless support, both \(I\) and \(z\) vanish, so the relative *singular* count is twice the one-sided relative count. Chiral pairing doubles this term; it does not cancel it. The complementary massive-only conditional weight is unchanged in the affinity estimate.

## Bordered inertia without the inverse of the finite-rank perturbation

Take a literal same-exterior pair \(A,A'\), differing through at most \(k\) selected links. With uniform Wilson gap, the degree-\((2L+1)\) polynomial sign truncation gives \(A'=B_L+E_L,\ B_L=A+F_L,\ \|E_L\|_1\le C k(L+1)q^L\), with \(q<1\). The range of \(F_L\) lies in the common exterior Krylov mark obtained by applying \(W^j,\ 0\le j\le 2L\), to the selected Wilson endpoint subspace. The mark does not change between completions: the Wilson difference maps into the endpoint subspace, so induction on powers works in both directions. The actual perturbation rank is at most \(C k(L+1)\).

On the nonzero range factor \(F_L=VJV^*\), with \(J\) the diagonal sign and \(V=U_L|T|^{1/2}\) for a spectral factor \(F_L=U_LT U_L^*\). Off the spectra of \(A\) and \(B_L\), Schur complements in the bordered Hermitian matrix with diagonal blocks \(A-s\) and \(-J\) give
\[
 N_{B_L}(s)-N_A(s)=
 n_+(J+V^*(A-s)^{-1}V)-n_+(J).
\]
Thus no inverse of the smallest nonzero eigenvalue of the finite-rank perturbation enters. The common exterior mark applies before multiplying by the actual perturbation-dependent \(V\). In particular the inertia is unchanged relative to \(J\) whenever \(\|V^*(A-s)^{-1}V\|<1\); the test is sufficient and may be discarded in favor of retaining the exact signed count.

## One-sided integrated identity and error

For the common-support pair and \(0<v<u<1\), let
\(w_\lambda(s)=\lambda/[s(s^2+\lambda)]\) with \(\lambda=m^2/(1-m^2)\). Its middle-band signed positive-soft mismatch is
\[
 \Xi_{v,u}=2\int_v^u w_\lambda(s)
      [n_+(J+V^*(A-s)^{-1}V)-n_+(J)]\,ds
      +O(k(L+1)q^L/v).
\]
Use the exact one-sided relation for \(A,A'\) first, and only then substitute the auxiliary \(B_L\); the auxiliary matrix is not assumed chiral. The primitive \(\psi(t)=\int_v^u w_\lambda(s)1_{\{t<s\}}\,ds\) is constant below \(v\) and globally Lipschitz with constant at most \(1/v\); its trace comparison between \(A'\) and \(B_L\) proves the error with no eigenvalue-spacing condition. Finite sets of pole frequencies have no effect on the integral. If both true endpoints have no singular values below \(v\), the omitted near-zero mismatch is exactly zero. In general its effect in the bounded mixed affinity loss is bounded by the actual probability that either endpoint has such a mode, not an unbounded log moment.

The positive-frequency bordered count and its true native distribution are the remaining quantitative input. Neither one-sided chirality nor compact rank bounds that input in the physical ensemble. No original gate or score changes.
