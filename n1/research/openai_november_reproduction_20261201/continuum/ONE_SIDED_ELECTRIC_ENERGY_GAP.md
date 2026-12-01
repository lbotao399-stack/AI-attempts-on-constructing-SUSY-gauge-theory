# One-sided transfer: the decaying orientation and a Wilson kinetic obstruction

Use the original positive physical AP transfer \(T\), in the native kinetic
frame, and the signed normalization \(Z=\operatorname{Tr}(T^N)\).
On its support put \(H=-N\log(T/\|T\|)\). Write \(x=H_i-H_j\) for the
outgoing minus incoming gap at mark \(M_{ij}\), and \(g_H=g(\operatorname{ad}_H)\).
Use \(V=1+C_e/\beta\) (or the sum for two links), \(a+c=N/2\).
Assume \(MM^\dagger\preceq Q\) with polynomial \(Q\) in a fixed sum
or mean of Casimirs, and the original true-state polynomial-in-\(N\)
moment bounds of each fixed finite order for \(V,Q\), as for the
previous two-collar estimate. For a bounded mark \(Q=\|M\|^2I\).

## The one-collar estimate with the correct orientation

Let \(a\ge0,\ c\ge\delta N\), and let \(h_-\) vanish for \(x\ge-R\)
and equal one for \(x\le-R-1\), with a smooth fixed transition profile.
Then even at \(a=0\),
\[
 Z^{-1/2}\|V^{1/2}T^a(h_-)_H(M)T^c\|_2
 \le C_{\delta,\varepsilon}N^D e^{-\varepsilon R},
 \qquad 0<\varepsilon<\delta/2.
\]
For \(a\ge\delta N,\ c\ge0\) the same result holds on the positive
orientation \(h_+\), supported on \(x\ge R\).

Indeed in the first case
\[
 T^a(h_-)_H(M)T^c=T^{a+\varepsilon N}g_H(M)T^{c-\varepsilon N},
 \qquad g(x)=e^{\varepsilon x}h_-(x).
\]
The identity follows entrywise, and the transfer norm cancels since the
sum of the heat lengths is fixed. In the positive case use the opposite
shift and \(e^{-\varepsilon x}h_+(x)\). Both shifted collars \(a',c'\)
are now macroscopic. Translation by the cutoff location and the
\(H^1(\mathbb R)\) Fourier estimate give
\(\|\widehat g\|_1\le C_\varepsilon e^{-\varepsilon R}\).
For \(u=a'/2,\ r=N/(2u)\), split at \(u,u,c'\) and apply ordered
Schatten Hölder with exponents \(N/u,N/u,N/c'\). Araki–Lieb–Thirring
bounds the root factor by \([\operatorname{Tr}(T^N V^r)]^{1/(2r)}\)
and the mark factor by
\(\|\widehat g\|_1[\operatorname{Tr}(T^N Q^r)]^{1/(2r)}\).
For the mark factor commute each modular unitary with \(T^u\),
not with \(V\); use \(T^uMM^\dagger T^u\preceq T^uQT^u\).
The final factor is \(Z^{c'/N}\), so the powers of \(Z\) sum to
\(1/2\). The moment order \(r\) stays bounded as \(N\) grows.
Finite transfer spectral compressions establish the identity on the
core. The shifted factors converge by density in the respective
Schatten classes, first for bounded truncations of \(V\); monotone
convergence handles the actual \(V\). Thus a weighted norm of the
unfiltered one-sided word need not be presumed finite.

For the actual joined quadratic contact \(B\) obeying
\(|\langle v,Bw\rangle|\le C\|V^{1/2}v\|\|V^{1/2}w\|\), the
paired oriented tail is bounded by the displayed right side times the
**independently controlled** normalized weighted norm of the second
history. This is Cauchy–Schwarz for the original form, with the original
contact and \(Z\). It does not control a pairing whose bad-side norm is
unknown.

## Why the opposite direction cannot follow from electric moments

Take an auxiliary pure Wilson **kinetic** transfer on a four-link cycle
with full vertex Gauss projection. The physical space is the class
functions of cycle holonomy; its orthonormal states are characters
\(\chi_d\) of dimension \(d\). Each occupies spin \((d-1)/2\) on all
four edges, contracted to vertex singlets. Thus
\[
 T\chi_d=t_d\chi_d,\qquad
 t_d=\lambda_d(\beta)^4,\qquad
 \lambda_d(\beta)=2e^{-\beta}I_d(\beta)/\beta.
\]
This projected compact-gauge example is not the full interacting
Wilson–Majorana model. The ground state is \(\chi_1\), and
\(I_d/I_1\le (I_2/I_1)^{d-1}\). One route to the latter inequality is
log-concavity of the symmetric sequence \(e^{-\beta}I_{|d|}(\beta)\):
it is the convolution of a Poisson law with its reflection, by the
series for \(I_d\). A Poisson sequence has all nonnegative \(2\times2\)
Toeplitz minors by its monotone adjacent ratios and interval support;
its reflected sequence has the same property, and the property
passes to convolution by Cauchy–Binet and summation limits.
The fixed-order Bessel expansion (or Laplace expansion of the character
Fourier integral) gives \(I_2/I_1=1-3/(2\beta)+O(\beta^{-2})\).
At \(\beta=4\log N\), let \(q=(I_2/I_1)^{4N}\).
Then the normalized thermal ratios are bounded by \(q^{d-1}\),
where \(q\to0\); consequently \(Z/t_1^N\to1\) and every fixed
scaled one-edge Casimir vacuum moment is bounded (and converges to
its ground-state value).

Let \(W\) multiply by the fundamental Wilson character \(\chi_2\),
so \(\|W\|\le2\) and \(W\chi_1=\chi_2\).
The outgoing energy gap is
\[
 x_{21}=6N/\beta+O(N/\beta^2)>0.
\]
For \(a=0,c=N/2\) and \(R=o(N/\beta)\), this one matrix entry gives
\[
 Z^{-1}\|V^{1/2}(h_+)_H(W)T^{N/2}\|_2^2
 \ge (1+3/(4\beta))\,t_1^N/Z \longrightarrow 1.
\]
So the harmful orientation survives any fixed \(K\log N\) bandwidth
even for this bounded smooth gauge-invariant source.

There is also a native differential test on the same physical space:
\(D=i[C_e,W]/\sqrt\beta\). This is first order by the product rule,
with the exact zeroth-order term included. The character recurrence
\(W\chi_d=\chi_{d+1}+\chi_{d-1}\), \(\chi_0=0\), shows that the
commutator coefficients are \(O(d)\); the weighted shift bound proves
\(DD^\dagger\preceq C(1+C_e)/\beta\) as forms. Since
\(D\chi_1=3i\chi_2/(4\sqrt\beta)\), its squared tail has the same
lower bound times \(9/(16\beta)\). Thus even the first-generator source
majorant plus all scaled Casimir vacuum moments do not yield
superpolynomial suppression of the harmful one-sided tail.

On the original Ward word, the missing orientation is a transition
from an incoming low-energy state to high energy on the output with
no macroscopic collar (or its reverse for the opposite order).
An estimate for those specific matrix elements, or a cancellation
including the original contact, is needed. The kinetic example is
not a counterexample to such an interacting cancellation and does
not establish a mass bracket, current floor or score change.
