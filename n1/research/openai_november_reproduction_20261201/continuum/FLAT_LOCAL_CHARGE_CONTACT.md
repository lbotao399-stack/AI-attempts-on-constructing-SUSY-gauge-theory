# Constant local color-charge contact in the flat AP reference

At negative bare mass \(m=-b_*/\log N\), with \(b_*>0\) fixed, the flat
fermion-only odd separated diagonal is superpolynomially small by
[the flat fixed-cluster theorem](FLAT_FIXED_CLUSTER_ODD_SELECTION.md).
The local native Fock contact behaves completely differently:
it is bounded below uniformly on the entire bare cap in both the
unrestricted flat trace and its global color-singlet restriction.
Thus not even a uniform charge-contact floor alone would certify a
physical low-gap odd diagonal. The flat calculation below is not a
claim about the fluctuating local-Gauss Wilson ensemble.

## Exact native Nambu representation

Take the canonical two-spin, three-color operators \(c_{x,s,a}\) and
\(\rho_x^j=c_x^\dagger (I_2\otimes J^j)c_x\), with spin-one generators
\(\operatorname{tr}(J^j)=0\), \(\operatorname{tr}(J^jJ^k)=2\delta_{jk}\).
Write \(V=N^3\) and use \(N\) AP time steps. In the flat Fock transfer of
[the canonical source theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/stage25_20261124/source_transfer_theorem.md#3-a-volume-independent-bound-for-half-conjugated-fermions)
let
\[
 b=1+m+\sum_i(1-\cos p_i),\qquad
 d(p)=\sum_i\sin^2p_i,\qquad
 P(p)=-\sum_i(\epsilon\sigma_i)\sin p_i .
\]
Indeed the symbol of \(A/(2\kappa)\) is \(P\), while that of
\(B/(2\kappa)\) is \(b\); \(P^\dagger P=PP^\dagger=d I_2\) by the Pauli
relations, and \(P(-p)=-P(p)\). In the Nambu block coupling \(p,-p\)
the color-blind conjugation matrix is
\[
 S_p=\begin{pmatrix}(b+d/b)I_2&P^\dagger/b\\ P/b&I_2/b\end{pmatrix},\qquad
 \cosh E_p=\tfrac12[b+(1+d)/b],\qquad
 \Delta_p=\tfrac12[b+(d-1)/b].
\]
Its shifted square is
\((S_p-\cosh E_p)^2=(\Delta_p^2+d/b^2)I_4=\sinh^2 E_p\,I_4\).
KMS cyclicity and CAR for the finite positive Fock transfer give the
matrix of \(\omega(c_\nu^\dagger c_\mu)\) and its corresponding doubled
annihilation/creation blocks as \((I+S_p^N)^{-1}\): if \(z\) is the
Nambu column and \(F z F^{-1}=S z\), take
\(G_{ij}=\omega(z_j^\dagger z_i)\); then
\(\omega(z_i z_j^\dagger)=\sum_k(S^N)_{ik}G_{kj}\) and add CAR.
Hence the normal block equals \(n_p I_2\), where
\[
 n_p=\tfrac12\left[1-
  \tanh(NE_p/2)\frac{\Delta_p}{\sinh E_p}\right],
\]
with \(n_p=1/2\) when \(S_p=I\). Every anomalous block is odd in \(p\)
and therefore vanishes after summing over the symmetric spatial mesh
to obtain the onsite covariance. The same statement holds for the
Gaussian vacuum, replacing \(\tanh(NE_p/2)\) by \(1\) on nonzero
energies. At \(E_p=0\) choose all original modes there empty, which is
an invariant gauge-color choice and leaves no anomalous block.

## A charge floor and its normalization

With \(n=V^{-1}\sum_p n_p\), the reduced onsite state in the
unrestricted trace is a Gaussian state of independent occupations,
same \(n\) in all six modes. Wick's rule gives exactly
\[
 \omega_{\rm flat}(\rho_x^2)
 =n(1-n)\sum_{j=1}^3\operatorname{tr}[(I_2\otimes J^j)^2]
 =12 n(1-n).
\]
The same formula applies to the chosen Gaussian vacuum with its
value of \(n\). Uniformly in \(N\ge36\) and \(|m|\le 1/2592\), the
shell \(p_i\in[\pi/3,2\pi/3]\) for every axis has at least
\((N/8)^3\) momenta. There \(4d\ge9\) and
\(|b^2+d-1|<38\), so
\[
 \frac{|\Delta_p|^2}{\sinh^2 E_p}
 =\frac{(b^2+d-1)^2}{(b^2+d-1)^2+4d}
 \le \frac{1444}{1453}.
\]
All occupations and holes are nonnegative, and each shell occupation
and hole is at least \(\frac12(1-\sqrt{1444/1453})>0\), both thermally
and in the vacuum. Consequently \(n,1-n\) have positive uniform floors.

The charge observable is positive and globally color invariant, and
the flat invariant vacuum belongs to the global singlet space. Its
Boltzmann probability in that restricted AP trace is at least
\(\prod_{p,j,a}(1+e^{-NE_p})^{-1}\ge e^{-C}\), by the same uniform free
dispersion bound as in the [flat cubic benchmark](FLAT_CUBIC_PHYSICAL_GAP_BENCHMARK.md).
This supplies the same positive-floor conclusion for \(\rho_x^2\) in the
global singlet ensemble, without asserting that that restricted trace
is Gaussian. The actual projection \(Q_x\) onto nonzero charge obeys
\(\rho_x^2\le6Q_x\) on the local six-mode Fock space, so its flat
expectation also has a uniform floor. None of these facts lower the
odd macroscopic resonance in the original local-Gauss state. They
separate persistent microscopic charge fluctuation from finite
physical time propagation in one exact native-dispersion reference.

## The transfer-log mixing floor also persists in the flat reference

Let \(H_{\rm flat}=-\log X_{\rm flat}\) with its vacuum energy subtracted,
and let \(\Omega\) be the above invariant vacuum. Set
\(q=\langle\Omega,Q_x\Omega\rangle\). The contact floor gives \(q\ge c\).
The probability of the local six-mode empty state is \((1-n)^6\ge c'\)
in the vacuum's local Gaussian state, and that state is color-neutral.
Hence \(1-q\ge c'\) and
\[
 \|(Q_x-q)\Omega\|^2=q(1-q)\ge c''.
\]
Expand this vector in flat quasiparticle occupations. The fixed local
CAR polynomial for \(Q_x\) has degree at most eight; after Wick ordering,
its vacuum vector has even quasiparticle ranks \(2,4,6,8\), with the
rank-zero part removed. Each coefficient for a specified ordered
rank-\(r\) tuple is bounded by \(C V^{-r/2}\). To see this use the
unitary Euclidean Nambu coefficient bound in the flat plane-wave
expansion for each uncontracted onsite mode; the finitely many local
Wick contractions themselves have norm at most one. Antisymmetrizing
and passing to ordered distinct occupied modes loses only fixed
rank-dependent factors.

Every tuple of total energy below \(a\) lies entirely in the set of
one-particle momenta with energy below \(a\). Its cardinality, including
the fixed color and spin labels, is at most \(C V(a+N^{-1})^3\), from
\(E(p)\ge c\,\operatorname{dist}(p,2\pi\mathbb Z^3)\) and lattice point
counting in a ball. In particular the soft spectral weight of the
centered vector is at most \(C(a+N^{-1})^6\) for a sufficiently small
fixed \(a>0\) and large \(N\). Taking \(a\) sufficiently small absorbs
at most half the positive variance, so
\[
 \|[H_{\rm flat},Q_x]\Omega\|^2
 =\|H_{\rm flat}(Q_x-q)\Omega\|^2\ge a^2c''/2.
\]
The same positive lower bound up to a constant follows for the
unrestricted and global-singlet AP expectations of the squared
commutator, since the vacuum has uniformly positive thermal
probability and the commutator preserves global singlets. This is
order-one **ultraviolet** charge mixing; it does not contradict the
superpolynomially small separated odd weight at the logarithmic bare
mass. The [physical Gauss trace calculation](../majorana_elimination/local_gauss_charge_spectrum.md) transfers this ultraviolet contact and mixing floor to the fluctuating signed ensemble.
