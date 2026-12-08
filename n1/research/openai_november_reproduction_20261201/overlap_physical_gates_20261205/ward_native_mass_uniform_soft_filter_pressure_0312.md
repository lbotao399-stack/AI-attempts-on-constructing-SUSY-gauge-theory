# Native Ward: mass-uniform deep-spectrum reduction for inverse powers

The complete original overlap Ward sources are separated by the physical clock \(t=N/3\) and its fixed \(t\pm1\) offsets, with the original AP frame. The Gaussian comparison used for bounded-mass smooth cuts extends to the native fixed-clock Ward readers, including massless regular fields and inverse powers. It needs no lower gap of the fine overlap operator.

Put \(D=D_m\), \(A=D^\dagger D\), \(G=D^\dagger A^+\), with \(+\) denoting the Moore–Penrose inverse. At positive mass this is the ordinary inverse; at mass zero it is the regular inverse, with zero at exact kernel. Uniform collar locality makes \(A\) and \(D^\dagger\) exponentially local. With weight \(e^{a d}\) and distance \(d\) from the probe, the Hermitian part of the conjugated \(A\) is at least \(A-Ca^2I\) by the even \(\cosh\) kernel estimate. Let \(B=e^{-uA}\) and
\[
 H= D^\dagger\int_0^u e^{-vA}\,dv=G(1-B).
\]
This holds also on the kernel, where \(D^\dagger=0\). The conjugated \(H\) has norm at most \(Cu e^{Ca^2u}\). Normality gives for each fixed positive integer \(k\)
\[
 G^k = H^k + G^k \big[1-(1-B)^k\big].
\]
Thus for any two site sets separated by \(\delta N\), the first term has cross norm at most
\[
 (Cu)^k \exp(-a\delta N+kCa^2u).
\]
Take \(u=c_{\delta,k,J}N^2/\log N\) and \(a=\delta N/(2kCu)\) for large cutoff. The crossed contribution is smaller than \(N^{-J}\) with a sufficiently small fixed choice of \(c_{\delta,k,J}\), uniformly in the actual admissible field and uniformly as \(m\downarrow0\). For the second term above a singular cutoff \(\tau=C_{\delta,k,J}\log N/N\), its global norm is at most \(k\tau^{-k}e^{-u\tau^2}\) because \(0\le1-(1-e^{-v})^k\le k e^{-v}\). This gives the deterministic native replacement
\[
 L_1G^k L_2 =
 L_1 G^k \mathbf1_{\{\sqrt A\le\tau\}}
       \big[1-(1-e^{-uA})^k\big] L_2
 +O_J(N^{-J}),
\]
for separated local supports and their polynomial-size sums. The cutoff keeps the actual filtered amplitude, not unity over the full band. The same argument works with a fixed polynomial in \(D,D^\dagger\) multiplying the inverse powers, by its uniform conjugated norm.

In particular every original massless regular two-row Ward reader is within arbitrary inverse powers of its same-history soft-filtered reader. At positive mass this includes the original mass slope from the inverse factor \(-G(I-D_0)G\), retaining its \(k=2\) filter and the separate Pfaffian weight derivative in any integrated slope. Taking the chiral even/odd part is compatible with the spectral cutoff, since \(\gamma_5 A\gamma_5=A\). All contact terms at the original separated clock are treated by the spectrum or exact support, not by substituting a new insertion. Exact kernel-type cofactor contributions at \(m=0\) are evaluated separately as raw Pfaffian minors; the regular inverse is not used to set those to zero.

For reference, the two-site normalized absolute envelope for a normal spectral factor \(T\) is
\[
 |E_m[G_0\,h_x T h_0]|
 \le C N^{-4} E_m[G_0\operatorname{Tr}|T|]
\]
when \(G_0\ge0\) is a translation-invariant gauge weight, by polar-factor Cauchy at both endpoints and actual AP translation of the on-site positive traces. Summation over the \(N^3\) spatial sink sites gives \(CN^{-1}\) times that trace, still on the very same law. The massless even group therefore needs a first inverse moment in the *physical soft band*, rather than control of all inverse powers on all bands. Neither an adequate marked mean there nor the signed massless determinant is obtained by the filtering. No score entry changes.

## Native pressure supplies the first-inverse test at fixed cutoff

In the trivial-center component, A09's real zero multiplicity is a multiple of four. Write \(z=m^2\). Each nonreal adjoint conjugate Kramers quartet then contributes one affine factor \(s^2+(1-s^2)z\) to the positive Pfaffian; a real zero quartet contributes \(z\), and modes of \(D_0=1\) contribute 1. On this physical ensemble \(Z(z)\) is therefore a polynomial with nonnegative coefficients. At positive \(z\), for \(\kappa=s/\sqrt{1-s^2}\) and multiplicities counted in the full spin-color space,
\[
 E_z\sum_j(z+\kappa_j^2)^{-1}=4\,\partial_z\log Z(z).
\]
At \(z=0\) on the nonsingular support, \(E_0\sum_j\kappa_j^{-2}\le4 Z'(0)/Z(0)\). The coefficient derivative also receives nonnegative contributions from fields with one real zero quartet, so equality there is not assumed. The chiral even propagator weight has magnitude \(\kappa/(z+\kappa^2)\); in a \(\kappa\le\epsilon\) band its normalized absolute Ward bound is at most \(4C\epsilon N^{-1}\partial_z\log Z\), including the one-sided \(z=0\) inequality. The odd weight has \(m\) in place of \(\kappa\). All statements compare moments on the original law at the mass indicated. Log-convexity of \(Z(e^v)\) gives a directly testable finite-mass upper bound \(z\partial_z\log Z(z)\le [\log Z(cz)-\log Z(z)]/\log c\) for \(c>1\), without sampling the Ward mark at another mass. This proves fixed-cutoff integrability but not the needed cutoff-uniform pressure rate or signed comparison.
