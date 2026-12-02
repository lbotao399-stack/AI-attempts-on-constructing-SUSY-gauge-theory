# Flat pressure cost of slice soft reflection and the four-dimensional mixing deficit

Use the original free AP Wilson symbol with negative mass \(m=-a\), three
adjoint colors and four spin components. Take \(a\to0\) and \(N\sqrt a\to\infty\),
including \(a=b/(4\log N)\) at fixed \(b>0\). The spatial lift is the one in
section 6 of [adaptive spatial sign lift](../continuum/ADAPTIVE_SPATIAL_SPECTRAL_SIGN_LIFT.md).

## Sharp deterministic cost on the flat field

For spatial momentum \(p\), put \(w_s=\sum_i(1-\cos p_i)\),
\(d=\sum_i\sin^2p_i\) and \(h=(a-w_s)_+\). On affected modes \(h>0\),
the scalar parameter \(A=1-h\) becomes \(A'=1+h\). For temporal AP
\(\omega=2\pi(k+\tfrac12)/N\), the scalar kernel satisfies
\[
 q(A)=A^2+1+d-2A\cos\omega,\quad q(A')-q(A)=4h(1-\cos\omega).
\]
The four-spin Dirac determinant is \(q^2\); three colors and the
Pfaffian square root give \(q^3\). Both flat Pfaffian orientations
are positive by continuation from positive mass (the free temporal
AP symbol has no zero in the interpolation within the small cap).
The log ratio is exactly \(3\sum_{p,\omega}\log(q(A')/q(A))\).

Uniformly on changed modes \(d\le2a\). The fractional increment
is nonnegative and bounded by \(2h/(1-a)\) using
\(q(A)=h^2+d+2(1-h)(1-\cos\omega)\). Outside the centered temporal
cutoff \(|\omega|\le a^{1/4}\) it is \(2h(1+O(\sqrt a))\).
The excluded fraction is \(O(a^{1/4}+N^{-1})\), while the error
from replacing the logarithm by its fractional increment is
\(O(h^2)\) uniformly. The temporal average is thus \(2h(1+o(1))\)
uniformly for positive \(h\). The spatial grid mesh upon rescaling
by \(\sqrt a\) tends to zero; the support in rescaled momentum remains
bounded. Therefore
\[
 \frac1{N^3a^{5/2}}\sum_p h
 \longrightarrow
 \frac1{(2\pi)^3}\int_{\mathbb R^3}(1-|x|^2/2)_+\,dx
 =\frac{2\sqrt2}{15\pi^2}.
\]
This proves
\[
 \boxed{\lim \frac{\log(p_{\rm soft}(I)/p_{-a}(I))}
                       {N^4a^{5/2}}=\frac{4\sqrt2}{5\pi^2}.}
\]
Thus this native canonical lift already attains the deterministic
envelope power on a flat, everywhere admissible field. The cost is
from temporal modes outside the infrared cutoff, not from using a
crude spatial heat rank. This does not bound the original physical
distribution of the lift cost or its integrated pressure from below.

## Full four-dimensional reflection: zero flat cost, exact off-flat defect

Let \(W=W_{\rm sp}+W_{\rm AP,time}\) and \(D=W-a+K\) with \(K^\dagger=-K\).
Use \(V=2(a-W)_+\). For commuting flat holonomies the four-dimensional
reflection changes only the sign of the scalar mass in each shifted
Fourier mode and leaves its squared singular form exactly unchanged.
Thus the Pfaffian modulus cost on those fields is zero. Off-flat,
\[
 (D+V)^\dagger(D+V)-D^\dagger D=[V,K].
\]
This commutator is Hermitian of trace zero and is indefinite if nonzero.
A fine-space Löwner comparison is therefore unavailable.

The exact modulus comparison follows from a Schur deficit.
Let \(P=\mathbf1_{[0,a)}(W)\), \(E=1-P\), \(V_P=2(a-W_P)>0\) on \(P\).
If \(D_{EE}\) is invertible, define \(Y=-D_{EE}^{-1}D_{EP}\) and
let \(Q\) be the original Schur block. Its harmonic form identity is
\[
 \operatorname{Re}Q=-V_P/2+A,\qquad
 A=Y^\dagger(W_E-a)Y\succeq0.
\]
The fast equation kills the lower component of \(D(x,Yx)\),
and \(W\) has no \(PE\) block. Since \(D_{EP}=EKP\), this leakage
arises only from cross kinetic coupling. Denote congruence by
\(V_P^{-1/2}\) with a tilde. Then
\[
 (\widetilde Q+I)^\dagger(\widetilde Q+I)
             -\widetilde Q^\dagger\widetilde Q=2\widetilde A.
\]
When the lifted Pfaffian \(p_4\) is nonzero it is positive by accretive
mass continuation; the common fast determinant cancels. Thus
\[
 |p|/p_4=\det(I-J)^{1/4},\qquad
 J=2(\widetilde Q+I)^{-\dagger}\widetilde A
                      (\widetilde Q+I)^{-1},\qquad 0\preceq J\preceq I .
\]
A singular original \(Q\) is allowed. The fourth root reflects both the
squared singular form and the Pfaffian square root. Multiplying the
factors \(1-\lambda\), \(\lambda\in[0,1]\), gives
\[
 0\le1-|p|/p_4\le\min(1,\operatorname{Tr}J),\qquad
 \operatorname{Tr}J=
 2\|(W_E-a)^{1/2}Y(Q+V_P)^{-1}V_P^{1/2}\|_{\rm HS}^2.
\]
If the fast or lifted block is singular, first add \(\epsilon I\)
to original and lifted fine matrices while fixing \(P,V_P\). The same
formula has \(A\) replaced by \(A+\epsilon(I+Y^\dagger Y)\), with
the corresponding regularized harmonic extension. Continuity proves
the pointwise absolute majorant even at zeros; no quotient is needed
when the lift has zero Pfaffian.

This formula identifies the exact four-dimensional modulus defect
but not the sign of the original Pfaffian, the tilted integrated
pressure, or a uniform gap for \(Q+V_P\). The four-dimensional soft
update is not the original positive one-step transfer. Improvement
at the true signed denominator still needs a canonical comparison
and genuine spectral control of the displayed weighted leakage.
