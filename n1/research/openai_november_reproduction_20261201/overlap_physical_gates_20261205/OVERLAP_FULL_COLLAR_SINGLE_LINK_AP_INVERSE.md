# Uniform one-link AP overlap inverse over the full production collar

Take free adjoint overlap with Wilson parameter and donor mass \(r_W=M=1\), in its original normalization \(D_0=(I+\gamma_5\operatorname{sgn}H_0)/2\). Use the actual AP temporal torus, even \(N\ge6\), and a single changed link, with all other links frozen to identity. This is a scale-uniform one-link conditional ingredient, not an ambient claim or a bound for extensive deformations.

Let \(a(p)=\sum_{\mu=1}^4(1-\cos p_\mu)\), and \(q(p)=\sum_\mu \sin^2p_\mu\). The free donor has \(H_0^2=(a-1)^2+q=1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\ge1\). The squared scalar symbol of \(D_0\) is \(d=\frac12(1+(a-1)/\sqrt{(a-1)^2+q})\). If \(a\ge1\) then \(d\ge1/2\ge a/16\). If \(0<a\le1\) then \(q\ge a\) and \(h=(a-1)^2+q\le2\), so
\[
 d=\frac{q}{2\sqrt h\,(\sqrt h+1-a)}\ge a/16 .
\]
Here \(q=2a-\sum_\mu(1-\cos p_\mu)^2\le2a\), and \(h\le1+a^2\le2\).

For \(p=2\pi m/N\) represented in the fundamental cube, the three spatial \(m\)'s are integers and the temporal one is half-integral. The elementary cosine bound gives \(a\ge8\|m\|_2^2/N^2\). In the max-norm shell \(j\le\|m\|_\infty<j+1\), the \(j=0\) reciprocal sum is \(8\); for integer \(j\ge1\) the count is at most
\[
  (2j+1)^3(2j+2)-(2j-1)^3(2j)
  =64j^3+24j^2+16j+2\le106j^3 .
\]
The finite torus only reduces these counts. Thus \(V^{-1}\sum_p 1/a(p)\le[8+53(N/2)(N/2+1)]/(8N^2)\le9/4\) for even \(N\ge6\). For an injection \(E^\dagger\) from the two changed endpoint spin-color spaces the plane-wave coefficient norm is at most \(\sqrt2\) times the normalized single-site one. Since the free squared donor is scalar spin at each momentum, for real \(s\)
\[
  \|D_0^{-1}\gamma_5(H_0-is)^{-1}E^\dagger\|
  \le\frac{6\sqrt2}{\sqrt{1+s^2}}.
\]

At one changed link the actual hard plaquette collar imposes \(\|I-U\|_{\rm fund}\le1/120\), since each incident plaquette contains just this link or its inverse. The adjoint excursion satisfies \(\delta\le2\|I-U\|_{\rm fund}\le1/60\). The true finite-rank Wilson difference is \(E^\dagger L E\) with norm \(\le\delta\), because both oriented terms are between opposite endpoints and use norm-one spin projectors. In particular the candidate donor has gap \(g\ge1-\delta\). The exact imaginary-axis resolvent-difference formula for the sign yields
\[
 \|D_0^{-1}(D_U-D_0)\|
 \le \frac{6\sqrt2\delta}{2\pi}\int_{\mathbb R}
       \frac{ds}{\sqrt{1+s^2}\sqrt{g^2+s^2}}
 \le\frac{3\sqrt2\delta}{g}
 <0.073 .
\]
Therefore the single-link original conditional admits **no overlap zero at any admitted angle** on the true flat spectator exterior and \(\|(I+D_0^{-1}(D_U-D_0))^{-1}\|\le(1-0.073)^{-1}\). This is a relative inverse bound, not a claimed uniform gap in \(D_U\) itself; the inherited AP gap is \(O(1/N)\). It can supply the one-mark Lippmann–Schwinger diagonal inverse after verifying the compatible endpoint operator factorization. It does not alone prove the off-diagonal attenuation for many marks, pressure at their genuine conditional normalization, or typical exterior coverage.
