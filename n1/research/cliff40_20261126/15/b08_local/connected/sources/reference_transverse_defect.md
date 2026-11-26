# An explicit complete-reference bound on the transverse Ward defect

26 November 2026, UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.
Issue149 / PR166, original Wilson–Majorana B08.
Main inspected: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
Published parent: `49e9dd7a2ae46c0b26485fc66c6e12b85be8a299`.

**Result.** On every bounded interval of the original scaled mass,
the full compact reference mixing coefficient has an explicit
\(N^{-2}\) bound, including its first two scaled real mass derivatives.
A stated period threshold gives a relative Ward-defect bound \(1/99\)
and a strict reference Wronskian margin. The proof keeps the exact
zero-spatial mass factor, both thermal images, the compact harmonic
term, all original spinors and colors, every spatial momentum and
every mass-convolution contact.

This is a quantitative supplier for an interacting comparison, not
that comparison itself. The numerical period threshold is deliberately
conservative. Original B08 remains open and the accepted Wilson score
remains 40.

## 1. Original quantities and explicit statements

Use the original full probe \(\chi\), currents \(T_0,S_0\), defect
\(B_0\), two original traces and centered time difference at \(t=N/3\).
The complete compact reference amplitudes are the fixed-period limits

\[
(c_{i,0},\tau_{i,0},s_{i,0})
=\lim_{g\downarrow0}g^{-2}(c_i,\tau_i,s_i).
\]

The full Ward identity also gives the limit of the complete defect,
including its original cubic term:

\[
b_{i,0}=\lim_{g\downarrow0}g^{-2}b_i
=-s_{i,0}-mc_{i,0}.
\tag{1}
\]

These \(b_{i,0}\) are the original \(B_0\) readouts, not folded spectral
coefficients. The original reference determinant and mixing coefficient
are

\[
\delta_{N,0}=c_{1,0}\tau_{2,0}-c_{2,0}\tau_{1,0}>0,
\qquad
A_{\rm ref}
=\frac{s_{1,0}c_{2,0}-s_{2,0}c_{1,0}}{\delta_{N,0}}.
\tag{2}
\]

The positivity in (2) is the
[prior all-period reference theorem](sources/all_period_reference_determinant.md).
It is not assumed from generic current positivity.
The [full compact reference identification](sources/compact_ward_root.md)
integrates the flat holonomies and retains their harmonic curvature.
Every limit here is at fixed \(N\).

Let \(M\ge0\) specify the scaled-mass interval. For

\[
3\mid N,\qquad N\ge10^6,\qquad
|m|\le1/2592,\qquad N|m|\le M,
\tag{3}
\]

the new explicit bounds are

\[
\boxed{
|A_{\rm ref}(m)|
\le \frac{2\cdot10^{32}(1+M)^3e^M}{N^2},
}
\tag{4}
\]

\[
\boxed{
\frac{|\partial_m A_{\rm ref}(m)|}{N}
\le
\frac{8\cdot10^{32}(1+M)^3e^M}{N^2}
\left[1+2\cdot10^{29}(1+M)e^M\right],
}
\tag{5}
\]

\[
\boxed{
\frac{|\partial_m^2 A_{\rm ref}(m)|}{N^2}
\le
\frac{64\cdot10^{32}(1+M)^3e^M}{N^2}
\left[1+2\cdot10^{29}(1+M)e^M\right]^2.
}
\tag{6}
\]

In particular, the completely explicit condition

\[
\boxed{\quad
3\mid N,\qquad
N\ge10^{17}(1+M)^2e^{M/2},\qquad |m|\le M/N
\quad}
\tag{7}
\]

implies the signed mass cap and

\[
|A_{\rm ref}|\le\frac1{50(1+M)}\le\frac1{50}.
\tag{8}
\]

Indeed \(M/(1+M)^2\le1/4\), so (7) gives
\(|m|\le1/(4\cdot10^{17})<1/2592\).

The original current identity
\(S_0=\gamma_0\chi-2T_0\), with (1), gives

\[
\begin{aligned}
c_{1,0}b_{2,0}-c_{2,0}b_{1,0}
&=A_{\rm ref}\delta_{N,0},\\
c_{1,0}\partial_0^c c_{1,0}
-c_{2,0}\partial_0^c c_{2,0}
&=(2-A_{\rm ref})\delta_{N,0}.
\end{aligned}
\tag{9}
\]

Consequently (7) proves the strict margin and the relative defect bound

\[
\boxed{
N^9\left(c_{1,0}\partial_0^c c_{1,0}
-c_{2,0}\partial_0^c c_{2,0}\right)
\ge
\frac{99}{1250000}
e^{-(2592/2591)M}>0,
}
\tag{10}
\]

\[
\boxed{
\frac{|c_{1,0}b_{2,0}-c_{2,0}b_{1,0}|}
{c_{1,0}\partial_0^c c_{1,0}
-c_{2,0}\partial_0^c c_{2,0}}
\le\frac1{99}.
}
\tag{11}
\]

The same identities also give the quantitative comparison

\[
\frac{50}{101}
\left(c_{1,0}\partial_0^c c_{1,0}
-c_{2,0}\partial_0^c c_{2,0}\right)
\le\delta_{N,0}\le
\frac{50}{99}
\left(c_{1,0}\partial_0^c c_{1,0}
-c_{2,0}\partial_0^c c_{2,0}\right).
\tag{12}
\]

No independently controlled interacting mixing coefficient is assumed
in these reference statements. The existing strictly positive reference
determinant permits the exact definition (2).

## 2. Exact mass subtraction and complete spatial identities

Use the existing reference dispersion variables and clover strengths:

\[
w=\sum_{j=1}^3(1-\cos k_j),\quad
S^2=\sum_{j=1}^3\sin^2k_j,\quad b=1+m+w,
\quad
\cosh\omega_b=1+w,
\quad
\cosh\omega_f=\frac{b^2+1+S^2}{2b}.
\tag{13}
\]

The exact separated fermion entries \(U,H\), periodic boson entries
\(G_+,G_-\), and electric and magnetic scalar contractions \(E,B\)
have their original meaning in the preceding determinant proof.
They are scalar evaluations of the complete clover contraction.
The complete nonzero-spatial summands before multiplication by \(N^{-3}\)
are

\[
\begin{array}{c|cc}
\text{sink}&\text{first trace}&\text{second trace}\\ \hline
\chi&
12(B-E)(b-\cosh\omega_f)G_+H&
12[(E+B)G_+U+2B\sinh\omega_b G_-H]\\
S_0&
12(B-E)G_+U&
12(E+B)(b-\cosh\omega_f)G_+H.
\end{array}
\tag{14}
\]

These are the full four-spinor, three-color traces of all 36 clover
plane pairs. The electric–magnetic terms remain.

The mass factor used in the subtraction is exactly

\[
\frac{(1+m)-(1+m)^{-1}}2.
\]

It is not replaced by \(m\). Direct rational algebra gives

\[
\boxed{
\begin{aligned}
(b-\cosh\omega_f)
-\frac{(1+m)-(1+m)^{-1}}2
={}&
\frac{w^2+\sum_j(1-\cos k_j)^2}{2b}\\
&+\frac{m^2w}{2(1+m)b}.
\end{aligned}}
\tag{15}
\]

For the entire centered spatial cube,

\[
\boxed{
0\le E-B\le\sinh^4\omega_b,\qquad
0\le E+B\le4\sinh^2\omega_b.
}
\tag{16}
\]

Indeed the exact preceding identity is

\[
E-B=
\sum_{i\ne j}(1-\cos k_i)
[w+1-\cos k_i]\cos^2(k_j/2).
\]

Using \(0\le1-\cos k_i\le2\) and
\(\cos^2(k_j/2)\le1\) bounds it by
\(2w^2+2\sum_i(1-\cos k_i)^2\le4w^2\le\sinh^4\omega_b\).
Also \(E\le2w(w+2)\) and \(B\le2S^2\le4w\), which imply the
second bound in (16). No high momentum is removed.

At spatial zero, including the full harmonic covariance, the two
undifferentiated scalar entries are exactly

\[
U(t)=
\frac{(1+m)^{N-t-1}+(1+m)^{t-1}}
 {2((1+m)^N+1)},
\quad
(b-\cosh\omega_f)H(t)=
\frac{(1+m)^{N-t-1}-(1+m)^{t-1}}
 {2((1+m)^N+1)}.
\tag{17}
\]

Both thermal images obey

\[
\partial_0^c U
=-\frac{(1+m)-(1+m)^{-1}}2
 (b-\cosh\omega_f)H,
\]
\[
\partial_0^c[(b-\cosh\omega_f)H]
=-\frac{(1+m)-(1+m)^{-1}}2\,U.
\tag{18}
\]

The complete zero-spatial covariance has electric entries \(-2/N\)
and magnetic entries \(1/N\). Its two current residuals are therefore
identically zero:

\[
\boxed{
\left.
\left[s_{i,0}+
\frac{(1+m)-(1+m)^{-1}}2\,c_{i,0}\right]
\right|_{\boldsymbol k=0}=0
\quad(i=1,2).
}
\tag{19}
\]

This is an exact equality of finite rational functions, so all of its
mass derivatives vanish as well. The compact harmonic contribution
is retained in the cancellation. Replacing the displayed mass factor
by \(m\) would instead leave
\(m^2c_{i,0}/[2(1+m)]\) in this mode.

## 3. Complete mass series for the scalar temporal Green function

The [published complete mass-derivative theorem](sources/reference_mass_jets.md)
proves, at coefficient radius \(1/(4N)\),

\[
\sum_{n\ge0}\frac{\|\partial_m^nY(u)\|}{n!(4N)^n}
\le4e^{-\omega_f\min(u,N-u)/2},
\tag{20}
\]

and, at separated times,

\[
\sum_{n\ge0}
\frac{\|\partial_m^n\partial_0^cY(u)\|}{n!(4N)^n}
\le\left(4\sinh\omega_f+\frac{10}{N}\right)
 e^{-\omega_f\min(u,N-u)/2}.
\tag{21}
\]

The complete antiperiodic convolution behind (20)–(21) retains the
three temporal contact sites \(0,1,N-1\).
The weighted time sum in (20) is at most \(4N\).
The scalar and temporal Clifford coefficients of \(Y\) each obey
the same bound (20), by taking their complete normalized spin traces.

A further bound on \(H\) follows without dividing by a possibly small
spinor coefficient. Reverse the signs of all four gamma terms in the
original Fourier Wilson matrix. Multiplying the two full matrices gives

\[
\left[(b-\cos k_0)I+i\gamma_0\sin k_0
-i\sum_j\gamma_j\sin k_j\right]
\left[(b-\cos k_0)I-i\gamma_0\sin k_0
+i\sum_j\gamma_j\sin k_j\right]
=2b(\cosh\omega_f-\cos k_0)I.
\tag{22}
\]

Thus \(H(u)I\) is exactly the finite temporal convolution of their two
complete inverses. The second inverse has the same mass-series bounds
as (20), including its contact. Weighted convolution, using supremum
4 for one factor and sum \(4N\) for the other, gives

\[
\boxed{
\sum_{n\ge0}\frac{|\partial_m^nH(u)|}{n!(4N)^n}
\le16N e^{-\omega_f\min(u,N-u)/2}.
}
\tag{23}
\]

The original temporal inverse denominator, its boundary sign and all
four spinor coordinates are retained in (22)–(23). This is not an
interacting inverse estimate.

For \(N\ge9\) and the signed cap, the complete scalar mass-series
bounds needed below are

\[
\sum_{n\ge0}\frac{
\left|\partial_m^n\frac{(1+m)-(1+m)^{-1}}2\right|}
 {n!(4N)^n}
\le2|m|+\frac1N,
\tag{24}
\]

\[
\sum_{n\ge0}\frac{
\left|\partial_m^n\left[(b-\cosh\omega_f)
-\frac{(1+m)-(1+m)^{-1}}2\right]\right|}
 {n!(4N)^n}
\le2w^2+2\left(|m|+\frac1N\right)^2w,
\tag{25}
\]

\[
\sum_{n\ge0}\frac{
|\partial_m^n(b-\cosh\omega_f)|}{n!(4N)^n}
\le4\left(|m|+\frac1N\right)+2w^2,
\tag{26}
\]

\[
\sum_{n\ge0}\frac{
|\partial_m^n(\cosh\omega_f-1)|}{n!(4N)^n}
\le2\left(|m|+\frac1N\right)^2+14w.
\tag{27}
\]

To verify these estimates, the complete series of \(1/(1+m)\) and
\(1/b\) are at most 2, since their real denominators minus \(1/(4N)\)
exceed \(1/2\). The positive-order part of the series in (24) is exactly

\[
\frac1{8N}
+\frac{1/(4N)}
 {2(1+m)(1+m-1/(4N))}
\le\frac1N.
\]

Its zeroth coefficient is at most \(2|m|\). Equation (15) then proves
(25). Since \(|m|+1/N\le1/8\) and \(w\le6\), (26) follows by adding
(24) and (25). Finally

\[
\cosh\omega_f-1=\frac{(m+w)^2+S^2}{2b},
\]

together with \(S^2\le2w\), proves (27).
All products here use the full coefficient convolution.

## 4. The two full Ward residuals have two extra powers of \(N^{-1}\)

For the nonzero spatial modes and \(t=N/3\),

\[
|G_+|,\ |G_-|
\le\frac{2}{\sinh\omega_b}e^{-t\omega_b},
\qquad
|\partial_0^cG_+|\le2e^{-t\omega_b}.
\tag{28}
\]

The adjacent average of \(G_+\) is \(\cosh\omega_bG_+\), with
\(\cosh\omega_b\le7\). The adjacent average of the complete
mass series of \(U\) is at most \(16e^{-t\omega_f/2}\).
The centered discrete product rule and (20)–(21), (24), (28)
give the first residual the nonzero-spatial mass-series bound

\[
\begin{aligned}
\frac{12}{N^3}\sum_{\boldsymbol k\ne0}(E-B)
\left[
1544+\frac{3040|m|}{\sinh\omega_b}
+\frac{148}{N\sinh\omega_b}
\right]
e^{-t(\omega_b+\omega_f/2)}.
\end{aligned}
\tag{29}
\]

For clarity, before the final energy bound its bracket is

\[
32+\frac{56\sinh\omega_f}{\sinh\omega_b}
+\frac{16|m|}{\sinh\omega_b}
+\frac{148}{N\sinh\omega_b}.
\]

The prior full-grid estimate
\(\sinh\omega_f\le27[|\log(1+m)|+\sinh\omega_b]\)
and \(|\log(1+m)|\le2|m|\) give (29).
The \(148/N\) term contains every propagated temporal contact.
Using (16), (29) is bounded by

\[
\frac1{N^3}\sum_{\boldsymbol k\ne0}
\left[
18528\sinh^4\omega_b+
\left(36480|m|+\frac{1776}{N}\right)\sinh^3\omega_b
\right]e^{-t(\omega_b+\omega_f/2)}.
\tag{30}
\]

For the second residual, the exact time differences of (14) yield
the full summand

\[
\begin{aligned}
12(E+B)
\left[
\frac{(1+m)-(1+m)^{-1}}2
-\cosh\omega_b(b-\cosh\omega_f)
\right]G_+U
\quad\qquad\\
+12\sinh\omega_b
\left[
B((1+m)-(1+m)^{-1})
-\cosh\omega_f(b-\cosh\omega_f)(E+B)
\right]G_-H .
\end{aligned}
\tag{31}
\]

Equations (24)–(27) bound the complete series of the first square
bracket by

\[
4\left(|m|+\frac1N\right)w+14w^2.
\tag{32}
\]

The series of the second square bracket is bounded by

\[
32\left(|m|+\frac1N\right)^3\sinh^2\omega_b
+116\left(|m|+\frac1N\right)\sinh^4\omega_b
+171\sinh^6\omega_b.
\tag{33}
\]

Here is the full scalar pricing in (33).
Write its bracket exactly as minus

\[
\begin{aligned}
&(E-B)\frac{(1+m)-(1+m)^{-1}}2\\
&\quad +(E+B)
\left[
(b-\cosh\omega_f)-\frac{(1+m)-(1+m)^{-1}}2
+(b-\cosh\omega_f)(\cosh\omega_f-1)
\right].
\end{aligned}
\]

Using (25)–(27), the series inside the second square bracket is at
most

\[
\begin{aligned}
2w^2+2\left(|m|+\frac1N\right)^2w
+\left[4\left(|m|+\frac1N\right)+2w^2\right]
 \left[2\left(|m|+\frac1N\right)^2+14w\right]\\
\le
8\left(|m|+\frac1N\right)^3+
57\left(|m|+\frac1N\right)w+171w^2.
\end{aligned}
\]

The last inequality uses only \(w\le6\) and
\(|m|+1/N\le1/8\).
Inserting (16) and \(w\le\sinh^2\omega_b/2\) gives (33).
Combining (20), (23), (28), and (32)–(33), the second residual
is bounded by

\[
\begin{aligned}
\frac1{N^3}\sum_{\boldsymbol k\ne0}
\Bigg[
&768\left(|m|+\frac1N\right)\sinh^3\omega_b
+1344\sinh^5\omega_b\\
&+384N\left(
32\left(|m|+\frac1N\right)^3\sinh^2\omega_b
+116\left(|m|+\frac1N\right)\sinh^4\omega_b
+171\sinh^6\omega_b\right)
\Bigg]e^{-t(\omega_b+\omega_f/2)}.
\end{aligned}
\tag{34}
\]

Every spatial-zero contribution is zero by (19), rather than omitted.

## 5. Complete spatial shells and the explicit residual constant

The prior full-grid inequalities

\[
\sinh\omega_b\le2|\boldsymbol k|,
\qquad \omega_b\ge|\boldsymbol k|/\pi,
\qquad \omega_f\ge|\log(1+m)|
\]

apply to every centered spatial momentum. Enlarging the resulting
positive sum to all integer vectors and using all max-norm shells
gives, for each integer \(r=1,\ldots,6\),

\[
\sum_{\boldsymbol k\ne0}
\sinh^r\omega_b\,e^{-N\omega_b/3}
\le
\frac{16^r\,2^r}{N^r}
\left[
24\sum_{j\ge1}j^{r+2}(2/3)^j
+2\sum_{j\ge1}j^r(2/3)^j
\right].
\tag{35}
\]

The right-hand numerator in (35) is exactly bounded by the following
integers; the use of \(4\pi<16\) is the only rounding in this table.

| \(r\) | Numerator in (35) |
|---|---:|
| 1 | 170880 |
| 2 | 53882880 |
| 3 | 21252931584 |
| 4 | 10061611008000 |
| 5 | 5557831965081600 |
| 6 | 3508782788121722880 |

The shell cardinality is \(24j^2+2\), and
\(j\le|\boldsymbol n|<2j\) on that shell. The geometric moments in
(35) are obtained by repeated application of
\(x\,d/dx\) to \(x/(1-x)\) at \(x=2/3\).
All high-momentum Wilson modes remain before this positive bound.

After multiplication by \(N^7e^{N|\log(1+m)|/6}\), (30) is bounded by

\[
186459273962717184+
775306944184320\,N|m|.
\tag{36}
\]

The analogous bound from (34) is

\[
\begin{aligned}
&448200722991808512\,(1+N|m|)
+662112829440\,(1+N|m|)^3\\
&\hspace{15mm}
+\frac{230408182725385880862720}{N}.
\end{aligned}
\tag{37}
\]

At \(N\ge10^6\), (36) and (37) are each at most
\(10^{18}(1+N|m|)^3\). For the larger one, the exact constant check is

\[
448200722991808512+662112829440
+\frac{230408182725385880862720}{10^6}
=
\frac{2120654899468824477696}{3125}
<10^{18}.
\]

Thus both original traces obey the complete residual-series theorem

\[
\boxed{
\begin{aligned}
N^7\sum_{n=0}^{\infty}
\frac1{n!(4N)^n}
\left|
\partial_m^n
\left[
s_{i,0}
+\frac{(1+m)-(1+m)^{-1}}2c_{i,0}
\right]
\right|\\
\le10^{18}(1+N|m|)^3
e^{-N|\log(1+m)|/6},
\qquad i=1,2.
\end{aligned}}
\tag{38}
\]

This summable \(N^{-7}\) bound is the new quantitative input.
Its derivatives act on the exact mass factor and every original
reference coefficient. Its coefficient radius is \(1/(4N)\);
no fixed positive mass radius independent of \(N\) is asserted.

## 6. Reference mixing and its first two real mass derivatives

The prior explicit positive margin admits the useful numerical
consequence

\[
\boxed{
\delta_{N,0}(m)\ge
\frac{e^{-N|\log(1+m)|}}{25000\,N^9}.
}
\tag{39}
\]

Here is a fully explicit rounding of that prior theorem.
Use \(\pi<22/7\), \(e<3\), and

\[
1+\frac1{2592}+\frac{2\pi^2}{81}<\frac54,\qquad
(1-1/2592)^{-1}<(1001/1000),
\]

\[
\frac{2\pi}{\sqrt{1-1/2592}}
+\frac{2\pi^2}{9(1-1/2592)}
<
\left(\frac{44}{7}+\frac{968}{441}\right)\frac{1001}{1000}
=\frac{26741}{3150}<9.
\]

Together with \(\sinh(2/3)\ge2/3\) and
\(\sinh^2\pi<e^{2\pi}/4<3^7/4\), its constant is greater than

\[
\frac{49152}{25\cdot3^{16}}
=\frac{16384}{358722675}
>\frac1{25000}.
\]

The mass factor in (38) cancels exactly from the mixing numerator.
The full coefficient product rule, (38), and the published bound
\(4\cdot10^9N^{-4}e^{-N|\log(1+m)|/6}\) for each complete current
series give

\[
\begin{aligned}
\sum_{n\ge0}\frac{
|\partial_m^n(s_{1,0}c_{2,0}-s_{2,0}c_{1,0})|}
 {n!(4N)^n}
\le
8\cdot10^{27}N^{-11}(1+N|m|)^3
e^{-N|\log(1+m)|/3}.
\end{aligned}
\tag{40}
\]

There are two current products; both complete mass convolutions are
included. Dividing (40) at order zero by (39), and using

\[
N|\log(1+m)|\le\frac{2592}{2591}M,\qquad
\frac23\frac{2592}{2591}<1,
\]

proves (4).

For the denominator series the published bound gives, after division
by (39),

\[
\frac{
\sum_{n\ge0}|\partial_m^n\delta_{N,0}|/[n!(4N)^n]}
{\delta_{N,0}}
\le
2\cdot10^{29}(1+M)e^M.
\tag{41}
\]

Indeed the unrounded coefficient is
\(75000\cdot10^{24}(1+N|\log(1+m)|)
e^{2N|\log(1+m)|/3}\), and
\(1+N|\log(1+m)|<2(1+M)\).

The first derivative of a quotient contains the numerator derivative
and the denominator derivative. Each first coefficient of a series
bounded at radius \(1/(4N)\) costs at most \(4N\).
The second derivative contains, with their complete multiplicities,

\[
\begin{aligned}
\partial_m^2 A_{\rm ref}
={}&
\frac{\partial_m^2(s_{1,0}c_{2,0}-s_{2,0}c_{1,0})}{\delta_{N,0}}\\
&-\frac{2\partial_m(s_{1,0}c_{2,0}-s_{2,0}c_{1,0})
             \partial_m\delta_{N,0}}{\delta_{N,0}^2}\\
&-\frac{(s_{1,0}c_{2,0}-s_{2,0}c_{1,0})
             \partial_m^2\delta_{N,0}}{\delta_{N,0}^2}\\
&+\frac{2(s_{1,0}c_{2,0}-s_{2,0}c_{1,0})
              (\partial_m\delta_{N,0})^2}{\delta_{N,0}^3}.
\end{aligned}
\tag{42}
\]

Each second coefficient costs \(2!(4N)^2=32N^2\).
Combining (40)–(42) yields respectively the factors
\(4(1+2\cdot10^{29}(1+M)e^M)\) and
\(32(1+2\cdot10^{29}(1+M)e^M)^2\) multiplying the bound in (4).
This proves (5) and (6). No uniform third derivative of the complete
retained-Gaussian integration operator is used.

Under (7), differentiating the relative defect in (11) is also
controlled. It is exactly \(A_{\rm ref}/(2-A_{\rm ref})\), so

\[
\frac1N
\left|\partial_m
\frac{c_{1,0}b_{2,0}-c_{2,0}b_{1,0}}
{c_{1,0}\partial_0^c c_{1,0}
-c_{2,0}\partial_0^c c_{2,0}}\right|
\le\frac{5000}{9801}
\frac{|\partial_m A_{\rm ref}|}{N},
\tag{43}
\]

\[
\begin{aligned}
\frac1{N^2}
\left|\partial_m^2
\frac{c_{1,0}b_{2,0}-c_{2,0}b_{1,0}}
{c_{1,0}\partial_0^c c_{1,0}
-c_{2,0}\partial_0^c c_{2,0}}\right|
\le{}&
\frac{5000}{9801}\frac{|\partial_m^2 A_{\rm ref}|}{N^2}\\
&+\frac{500000}{970299}
 \left(\frac{|\partial_m A_{\rm ref}|}{N}\right)^2.
\end{aligned}
\tag{44}
\]

Equations (5)–(6) give fully explicit right-hand sides.

## 7. Novelty, verification and B08 boundary

The prior PR81 continuum current formulas already imply qualitative
\(A_{\rm ref}\to0\) on bounded scaled-mass intervals. Its ordered \(C^1\)
Ward-mass theorem and the later fixed-period root proofs are not new
results here. This note proves the explicit complete residual series
(38), the \(N^{-2}\) mixing and first-two-derivative prices (4)–(6),
the explicit period condition (7), and the strict quantitative
reference defect/Wronskian comparison (10)–(12), (43)–(44).

The verifier checks the exact original full-spinor clover traces,
the scalar convolution identity with all temporal contacts, both
zero-spatial thermal images, the exact mass subtraction and its
negative control, every positive spatial majorant, the exact shell
moments and integer constants, and all quotient/product derivative
multiplicities. Its source registry pins the imported bytes and
immutable revisions. Finite checks support the written all-period
argument; they do not replace it.

The actual interacting \(B_0\) self-correlation or its transverse
physical bracket is not bounded here. A comparison must still retain
the full source functional, the fine complement, both independent
coarse integrations, the physical signal scale and the original
mass/coupling response. No common physical-partition lower bound is
added. Reference strictness is not asserted to persist along
\(g_N^2=K_0/\log N\) without that comparison. Original RC and its
fixed-output variant RC' remain distinct. B08 is open; Wilson40
is unchanged.

