# Exact SU(2) kernel normalization and its complete nonlinear remainder

**24 November 2026. Wilson–Majorana, auxiliary averaged block; C11 input.**

Use the normalized compact kernel and the path transports already defined in
[averaged_compact_block.md](../gauge/averaged_compact_block.md). Each step has
block side three. A root-to-offset connector has length at most eight, so
every complete root-to-root path has length at most nineteen. All such paths,
including their multiplicities and orientations, are retained.

The following scalar calculations concern only the new kernel. They neither
replace the Wilson action nor integrate out an unrecorded source sector.

## 1. The full denominator

For this proof, denote the arithmetic matrix average of the 81 exact path
transports by

\[
 M=\frac1{81}\sum_{r\in\{0,1,2\}^4}P(X,\mu,r;U).
 \tag{1}
\]

It is a matrix used to evaluate the scalar denominator, not a new gauge link.
On real compact fields it is a real quaternion matrix. Therefore
\(M^\dagger M=(\det M)\mathbf1_2\), and \(0\le\det M\le1\).
Set \(t=4\kappa/g^2\). The normalized Haar integral in the kernel is exactly

\[
 \int_{SU(2)}dV\,e^{\,t\operatorname{Tr}(V^{-1}M)/2}
 =\frac2\pi\int_{-1}^{1}e^{\,t\sqrt{\det M}\,v}
                                      \sqrt{1-v^2}\,dv.
 \tag{2}
\]

The equality follows from rotation invariance of the unit three-sphere
realization of normalized SU(2) Haar measure. The one-coordinate density on
that sphere is \(2\sqrt{1-v^2}/\pi\), whose integral is one.
The right-hand side is an even entire function of its displayed square-root
argument, so (2) is independent of a square-root sign and remains one when
\(\det M=0\).

For later complex estimates define the entire scalar function

\[
 Z(z)=\frac2\pi\int_{-1}^{1}e^{zv}\sqrt{1-v^2}\,dv.
 \tag{3}
\]

Expanding the exponential and evaluating the beta integral gives its complete
series, including its value at zero:

\[
 Z(z)=\sum_{n=0}^{\infty}\frac{(z^2/4)^n}{n!(n+1)!},
 \qquad Z(0)=1.
 \tag{4}
\]

Thus (2) is \(Z(t\sqrt{\det M})\). Equations (2)–(4) are the exact
denominator on the entire compact fiber. No choice of a preferred group
element enters them.

## 2. An explicit zero-free complex domain

For \(\operatorname{Re}z>0\), use the branch of \(z^{3/2}\) that is positive
on the positive real axis and define the analytic relative remainder by

\[
 1+\varepsilon(z)=
 \sqrt{\frac\pi2}\,e^{-z}z^{3/2}Z(z).
 \tag{5}
\]

Substitute \(v=1-s\) into (3). The gamma integral
\(\int_0^\infty e^{-zs}s^{1/2}ds=\sqrt\pi/(2z^{3/2})\) then gives

\[
 |\varepsilon(z)|
 \le\frac34\,
       \frac{|z|^{3/2}}{(\operatorname{Re}z)^{5/2}}.
 \tag{6}
\]

Here is a direct error estimate. On \(0\le s\le2\),
\(1-\sqrt{1-s/2}\le s/2\). On \(s\ge2\),
\(s^{1/2}\le s^{3/2}/2\). Applying these to the difference between the
integral over \([0,2]\) and the full gamma integral bounds that difference
by
\[
 \frac12\int_0^\infty
       e^{-(\operatorname{Re}z)s}s^{3/2}ds
 =\frac{3\sqrt\pi}{8(\operatorname{Re}z)^{5/2}}.
\]
The prefactor in (5) is \(2|z|^{3/2}/\sqrt\pi\), proving (6).

If \(|a-1|\le1/4\), \(t\ge64\), and \(z=ta\), (6) implies

\[
 |\varepsilon(ta)|
 \le\frac{(5/3)^{3/2}}{t}<\frac3t\le\frac3{64}.
 \tag{7}
\]

In this disk \(Z(ta)\) is nonzero and its logarithm continuous from the
positive real axis has the exact expression

\[
 \log Z(ta)
 =ta-\frac32\log t-\frac32\log a
      +\frac12\log\frac2\pi+\log(1+\varepsilon(ta)).
 \tag{8}
\]

The last logarithm is analytic throughout the disk, and

\[
 \sup_{|a-1|\le1/4}|\log(1+\varepsilon(ta))|
 \le \frac{3/t}{1-3/t}<\frac4t.
 \tag{9}
\]

This proves an explicit domain; positivity on the real contour is not
being used as a substitute for complex nonvanishing.

## 3. Bounds on the full link-coordinate series

Use the already fixed Pauli logarithms of each fine link and of the coarse
link. Let each of their three complex coordinates have radius \(s\).
For an analytic matrix or scalar series, its absolute coefficient norm means
the sum of the operator norms or absolute values of its coefficients,
multiplied by \(s\) to their total degree. This norm is submultiplicative.
The spinor and color spaces of the fermion problem do not enter this
auxiliary scalar estimate.

Set \(x=30s\) and require

\[
 s\le\frac1{480},\qquad x\le\frac1{16}.
 \tag{10}
\]

A Pauli exponent has coefficient norm at most \(3s/2\). Nineteen path
factors, or twenty factors including the inverse coarse link, consequently
have majorant \(e^x\). Averaging the 81 paths does not enlarge it.
Every first-degree scalar trace is zero.

Write \(M=\mathbf1_2+E\) solely to estimate its series. Its first-degree
part has norm at most \(x\), and its terms of degree at least two have norm
at most \(8x^2/15\), since
\(e^x-1-x\le x^2/[2(1-x)]\).
The identity
\(\det(\mathbf1_2+E)-1=\operatorname{Tr}E+\det E\), with the bilinear
determinant estimate \(|\det(A,B)|\le\|A\|\|B\|\), gives

\[
 \begin{aligned}
 \|\det M-1\|_s&\le3x^2,\\
 \|(\det M-1)_{\text{degree }2}\|_s&\le2x^2,\\
 \|(\det M-1)_{\text{degrees }\ge3}\|_s&\le2x^3.
 \end{aligned}
 \tag{11}
\]

For clarity, the third line uses
\[
 2\frac{x^3}{6(1-x)}
 +2x\frac{8x^2}{15}+\left(\frac{8x^2}{15}\right)^2
 \le\frac{36}{25}x^3<2x^3.
 \]
The determinant's bilinear form is the symmetric polarization of the
ordinary two-by-two determinant. Its operator-norm bound follows from
the adjugate trace formula and the two singular values, so it applies
coefficientwise to noncommuting matrix coefficients.

The square root \(a=\sqrt{\det M}\) with \(a(0)=1\) is analytic here.
The binomial series and (11) imply

\[
 \|a-1\|_s\le2x^2\le\frac1{128},
 \qquad
 \|(a-1)_{\text{degrees }\ge3}\|_s\le2x^3,
 \qquad \|\log a\|_s\le3x^2.
 \tag{12}
\]

For the middle inequality, subtract half the quadratic part of
\(\det M-1\). The remaining binomial powers cost at most
\(9x^4/[2(1-3x^2)]\); together with \(x^3\) this is below \(2x^3\)
under (10). The first inequality follows directly from
\(\sum_{n\ge1}|\binom{1/2}{n}|w^n=1-\sqrt{1-w}\), at \(w=3x^2\).

Put \(f=\operatorname{Tr}(\bar U^{-1}M)/2\), the exact scalar appearing
in the kernel numerator. Its first-degree part vanishes and

\[
 \|f_{\text{degrees }\ge3}\|_s
 \le\frac{x^3}{6(1-x)}<\frac{x^3}{5}.
 \tag{13}
\]

Finally apply Cauchy's estimate to the analytic function in (9) on its
radius \(1/4\) disk. Substituting the full series \(a-1\) in (12) gives

\[
 \big\|\log(1+\varepsilon(ta))
              -\log(1+\varepsilon(t))\big\|_s
 \le\frac{16}{t}
       \frac{\|a-1\|_s}{1-4\|a-1\|_s}
 \le\frac{34x^2}{t}.
 \tag{14}
\]

This is an all-degree coefficient bound. It does not stop at any fixed
Taylor order.

## 4. The actual quadratic term and a uniform nonlinear estimate

Let \(B_3u\) be the exact first variation of the averaged path in the
gauge packet, including the two connector terms. Expansion of the
ordered products, without commuting their Lie algebra factors, gives

\[
 (f-a)_{\text{degree }2}
   =-\frac18|\bar u-B_3u|^2.
 \tag{15}
\]

To verify (15), the quadratic trace of an ordered product is one half
of the trace of the square of the sum of its first variations: the
commutators have zero trace. The quadratic determinant of its arithmetic
average subtracts the variance of those first variations. Consequently
the average of the squared path differences in \(f\) loses exactly
that variance, leaving the displayed square of the full average.
This is the quadratic term in the exact scalar identity (8), not a
replacement of the non-Abelian paths.

The kernel value at the all-identity field is \(e^t/Z(t)\).
Combine (8), (12)–(15), and \(t=4\kappa/g^2\). If
\[
 0<g,\qquad g^2\le\frac{\kappa}{16},\qquad s\le\frac1{480},
 \tag{16}
\]
then

\[
 \boxed{\;
 \left\|
 \log K_{3,\kappa,g}
 -\log\frac{e^{4\kappa/g^2}}{Z(4\kappa/g^2)}
 +\frac{\kappa}{2g^2}|\bar u-B_3u|^2
 \right\|_s
 \le324000\,\kappa\,\frac{s^3}{g^2}+5400s^2 .
 \;}
 \tag{17}
\]

Indeed the degree-at-least-three part of \(f-a\) costs less than
\(3x^3\), and multiplication by \(t\) costs \(12\kappa x^3/g^2\).
The remaining terms in (8) cost at most
\((9/2)x^2+34x^2/t<6x^2\) under (16).
Substitute \(x=30s\) to obtain (17).

For \(\kappa=1\) and the canonical radius \(s=g^{7/8}\), this becomes

\[
 \boxed{\;
 \|\text{complete normalized-kernel remainder}\|_{g^{7/8}}
 \le324000\,g^{5/8}+5400\,g^{7/4},
 \quad
 g^{7/8}\le1/480,\quad g\le1/4.
 \;}
 \tag{18}
\]

Every kernel uses the same 81 paths of length at most nineteen in the
current lattice units. Thus the constants are independent of total
lattice volume and of the step label. A network-weighted norm adds the
finite support factor of this one local kernel; no support grows with
the initial cutoff.

## 5. Scope of the new input

Equations (2)–(4) retain the complete compact denominator, including
points where the arithmetic path average vanishes. Equations
(7)–(18) supply a zero-free complex domain and the full nonlinear
analytic remainder in a local neighborhood of identity paths.
The compact complement remains in the exact original integral.

This proves the normalization part of the proposed averaged block's
nonlinear input. It does not establish the conditional gauge covariance
in nonlinear backgrounds, the background-dependent repeated fermion
operator, the connected all-source integral, or its compatibility with
the full C10 norm. Those remain distinct C11 obligations.
