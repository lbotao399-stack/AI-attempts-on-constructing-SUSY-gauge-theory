# Unequal native AP arcs with a true transfer-log filtered reader

Use the original one-link adjoint-band kinetic commutator of
[the kinetic-collar estimate](NATIVE_KINETIC_COLLAR_SPIN_TAIL.md).
Write \(T=UXU^\dagger\), \(H=-\log X\), \(Y=M[K,C]M\) with the
actual polar map \(U\), and
\(R_C=K^{-1/2}[K,C]K^{-1/2}\) on its native form core. The common
original partition is \(Z=\operatorname{Tr}X^N\). The previous
result gives
\[
 M_0=X^{N/2}R_C X^{N/2},\qquad
 \|M_0\|_1/Z\le C\beta^{-1/2}\|C\|.
\]

Let \(a+b=N\), \(a,b\ge1/2\). For a bounded reader \(B\) in the
kinetic frame and smooth fixed \(\eta\) supported on \([-1,1]\),
write \(B_\Lambda=\eta(\operatorname{ad}_H/\Lambda)B\).
This operator is the Fourier integral of the bounded modular
unitary conjugation of \(B\); no assertion about a bare or
spatial one-particle spectrum enters its definition. For
\(\theta=(a-b)\Lambda/2\) the exact trace identity is
\[
 \frac{\operatorname{Tr}
       (T^{a-1/2}Y T^{b-1/2}U B_\Lambda U^\dagger)}{Z}
 =\frac{\operatorname{Tr}
       [M_0 (e^{\theta\,\cdot}\eta)(\operatorname{ad}_H/\Lambda)B]}{Z}.
\]
On physical spectral matrix elements this is first just
\(X^aR_CX^b\) with \(B_\Lambda\) moved across the asymmetric
exponents by cyclicity. The tilted sign is \(a-b\) on the reader.
Pass from finite spectral compressions by trace-class convergence
of the original left trace and of \(M_0\), using the uniformly
bounded Fourier convolution of the reader. A direct check of
the left trace class uses \(Y=M[K,C]M\) and the polar half
collars, or the original smoothing at finite \(N\).
No unbounded similarity transform of the unfiltered \(B\) is taken.

In the one-dimensional Fourier integral, two integrations by
parts and the support of \(\eta\) give an \(L^1\) bound
\(C_\eta(1+\theta^2)e^{|\theta|}\) on the transform of
\(x\mapsto e^{\theta x}\eta(x)\). Consequently the absolute
normalized unequal-arc pairing is bounded by
\[
 C_\eta\|C\|\|B\|\beta^{-1/2}(1+\theta^2)e^{|\theta|}.
\]
For the original clocks \(a=N/3+O(1)\), in particular, choose
\(\Lambda=(3-\epsilon)\log\beta/N\), \(0<\epsilon<3\).
The resulting rate is \(O_\epsilon((1+\log\beta)^2
\beta^{-\epsilon/6})\). Uniformly over all \(a,b\) as above
one may instead use \(\Lambda=(1-\epsilon)\log\beta/N\),
\(0<\epsilon<1\), with exponent \(-\epsilon/2\).
This is an actual unequal-arc bound, only for the genuinely
transfer-log filtered part of a bounded reader.

The midpoint control and a first moment alone do not bound
the unfiltered unequal-arc trace norm. For example, take
\(X=\operatorname{diag}(1,r)\), \(0<r<1\),
\(G=\operatorname{diag}(1,r^{-N})\),
\(R=G^{1/2}\varepsilon\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}G^{1/2}\).
Then \(\operatorname{Tr}(X^NG)/Z\le2\), but the normalized
\(\|X^a R X^b\|_1\) equals
\(\varepsilon(r^{a-N/2}+r^{b-N/2})/(1+r^N)\).
It is small at midpoint and can grow exponentially at \(a=N/3\).
This is an abstract form counterexample, not a claim about the
Wilson high-gap complement. The latter, unbounded readers, the
two multiplier commutators, and signed Ward scales remain open.
