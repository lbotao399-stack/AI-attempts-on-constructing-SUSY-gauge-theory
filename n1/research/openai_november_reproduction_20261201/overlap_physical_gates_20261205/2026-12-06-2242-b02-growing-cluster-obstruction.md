# B02: growing clusters lose an absolute free reflection margin already at degree two

Take the same free massless native AP overlap comparator, with a fixed spatial slice and its reflected slice at distance \(1\le t\le N/4\). The Fourier transforms below are in space only. Its mixed reflected one-particle kernel \(K_t(p)\) includes the same spin/charge conventions as the exact 22:12 AP time-periodized proof. It is uniformly bounded in \(t,N,p\). For \(|p|\ge q_*>0\), where \(|p|\) is representative torus distance from the only soft spatial pole, it also obeys \(\|K_t(p)\|\le C e^{-ct}\). Indeed, the free Wilson gap and absence of any zero of \(D\) at these spatial momenta give a fixed complex strip in time; the infinite-time kernel is exponentially decaying by shifting its contour, and its signed AP images give the same bound for \(t\le N/4\). At low momenta the two exact massive-in-spatial-momentum pole contributions both have bounded amplitudes since \(1+e^{-EN}\ge1\); the remaining analytic part obeys the same uniform bound. At \(p=0\) continuity gives the unique bounded AP limit.

For distinct spin labels \(\alpha,\beta\), take the on-site color singlet
\[
 M(x)=\frac1{\sqrt3}\sum_{a=1}^3:\psi^a_\alpha(x)\psi^a_\beta(x): .
\]
It is sitewise gauge invariant, not only invariant under a simultaneous global rotation: the adjoint matrix preserves \(\delta_{ab}\) and the free on-site Wick subtraction is scalar. Choose \(J=M_0+1\) consecutive sites (with \(M_0<N\)) and the real norm-one coefficient vector
\[
 a_j=(-1)^j\binom{M_0}{j}/\sqrt{\binom{2M_0}{M_0}},
 \qquad F=\sum_{j=0}^{M_0}a_j M(x+j\hat e_1).
\]
Different sites have disjoint quadratic labels, so the input coefficient norm is one. Its exact discrete momentum weight is
\[
 |A(k)|^2=\frac{4^{M_0}}{\binom{2M_0}{M_0}}|\sin(k_1/2)|^{2M_0},
 \qquad N^{-3}\sum_k|A(k)|^2=1.
\]
Wick ordering removes the intra-half contractions. The free reflected quadratic norm is a fixed finite spin–color contraction of the two-propagator sum
\[
 N^{-6}\sum_{p,q}|A(p+q)|^2\,K_t(p)\otimes K_t(q),
\]
with the requisite antisymmetrization. If both \(p,q\) have torus norm at most a small fixed \(q_*\), then the weight is at most \(C\sqrt{M_0+1}(\sin q_*)^{2M_0}\) by the central binomial estimate. Otherwise one of the two matrices is \(O(e^{-ct})\), and the average of the nonnegative weight over all pairs \(p,q\) is exactly one by the discrete Parseval identity. Hence the smallest free Gram eigenvalue on this span is bounded above by
\[
 C\left[\sqrt{M_0+1}(\sin q_*)^{2M_0}+e^{-ct}\right].
\]
For \(M_0\asymp t\to\infty\), \(t\ll N\), the absolute margin is at most exponentially small already in the gauge-invariant, fixed quadratic sector. For the full degree-graded sitewise singlet algebra there is a separate still smaller bound: the product of top Wick monomials over \(J\) sites is gauge invariant and has unit coefficient norm. Its Gram is the determinant of the free reflected covariance on \(12J\) one-particle legs. By free RP that covariance is PSD; each diagonal is at most \(Ct^{-3}\), from the exact pole sum and three-dimensional spatial momentum count (the zero-mode \(O(N^{-3})\) is covered for \(t\le N/4\)). Hadamard bounds the determinant by \((Ct^{-3})^{12J}\).

These are exact comparator obstructions, not negative eigenvalues. They show why the fixed-cluster strategy cannot simply employ a depth-polynomial or dimension-independent absolute free lower margin on growing regions, even limiting probes to actual on-site color singlets. They neither disprove positivity of the true interacting Gram nor exclude relative errors or other proofs adapted to small eigen-directions. No score, ambient gate, or repository change.