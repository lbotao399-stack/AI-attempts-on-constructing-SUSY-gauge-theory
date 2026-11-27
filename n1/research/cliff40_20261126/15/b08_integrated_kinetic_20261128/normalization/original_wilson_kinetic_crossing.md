# Exact negative-mass kinetic crossings in the original Wilson theory

28 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/normalization`.
Task `cliff40-15`, Issue 149; Wilson–Majorana B08/C14 continuation.
Input: `c8445b5a2f305f4a6599b312748db00fc878ce47`, PR 166,
`lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory`.
The coordinating agent read the live Issue and its eight comments before
delegating this bounded calculation. The existing owner remains Li Botao.

This is an exact original-regulator obstruction to a pointwise bound.
It makes no claim against a gauge-integrated normalized estimate and
completes no previously open milestone. All original fields, thermal
signs, gauge links and source coefficients are retained.

## 1. Result and unchanged normalization

Use the original complete Wilson matrix `D_W(m)`, its Hermitian kinetic
part `K`, the charge matrix `C`, and the complete source polynomial
`P_m(U)` from the input's
[`b08_kinetic_source_control/signed_source/full_kinetic_comparison.md`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c8445b5a2f305f4a6599b312748db00fc878ce47/n1/research/cliff40_20261126/15/b08_kinetic_source_control/signed_source/full_kinetic_comparison.md).
The vacuum coefficient is `w_m(U)=Pf(C D_W(m))/Pf C`.
The existing kinetic comparison at zero source is

\[
\frac{\operatorname{Pf}\!\left(C[D_W(m)+|K+m|-(K+m)]\right)}
     {\operatorname{Pf}C}.
\tag{1}
\]

For every odd admitted period `3|N`, `N>=39`, and every fixed mass

\[
-\frac1{36864N^2}\le m<0,
\tag{2}
\]

the ratio of (1) to the original **positive** background vacuum has
infinite essential supremum over compact gauge fields on which that
vacuum is positive. Here essential supremum uses the original product
probability Haar measure; the statement is stronger than divergence
on a measure-zero family of constant fields. It remains a pointwise
statement: the signed physical denominator after gauge integration
is a different object.

The proof gives all original links explicitly, factors the full
`12N^4`-coordinate operator by an invertible complete Fourier transform,
and keeps every Fourier factor. The comparison and original matrix
coincide on all but one factor; that equality is proved, not imposed.

## 2. A compact background at every odd period

Take a real angle `0<alpha<pi` and write `k=1-cos(alpha)` solely to
state the following exact one-parameter family. Require

\[
0<k\le\frac1{32N^2}.
\tag{3}
\]

Every link at every lattice site is specified by

\[
U_{x,0}=i\sigma_3,\qquad
U_{x,1}=\cos(\alpha/2)I_2-i\sin(\alpha/2)\sigma_2,
\qquad U_{x,2}=U_{x,3}=I_2.
\tag{4}
\]

These are periodic `SU(2)` gauge links, with the **original** antiperiodic
gluino time sign. Their full adjoint rotations are

\[
\operatorname{Ad}U_{x,0}=\operatorname{diag}(-1,-1,1),\qquad
\operatorname{Ad}U_{x,1}=
\begin{pmatrix}
1-k&0&\sin\alpha\\
0&1&0\\
-\sin\alpha&0&1-k
\end{pmatrix},\qquad
\sin^2\alpha=2k-k^2.
\tag{5}
\]

No field is approximated by a logarithmic coordinate. For example the
arbitrarily small rational family

\[
\cos(\alpha/2)=\frac{1-r^2}{1+r^2},\quad
\sin(\alpha/2)=\frac{2r}{1+r^2},\quad
k=\frac{8r^2}{(1+r^2)^2},\quad
\sin\alpha=\frac{4r(1-r^2)}{(1+r^2)^2},\qquad 0<r<1,
\tag{6}
\]

also specifies exact compact links. The auxiliary parameter `r` is used
only for rational finite checks.

The complete Fourier labels obey

\[
p_0=\frac{(2j_0+1)\pi}{N},\qquad
p_i=\frac{2j_i\pi}{N},\qquad 0\le j_\mu<N.
\tag{7}
\]

Because `N` is odd, the label `(pi,0,0,0)` occurs. Its position-space
time factor is the real field `(-1)^{x_0}`, which respects the thermal
seam. Every other label in (7) is kept.

## 3. The complete exceptional Fourier factor

In the label `(pi,0,0,0)`, the full color kinetic matrix is
`diag(k,0,k+2)`, repeated on all four spinors. The entire matrix is

\[
D_W(m)\big|_{(\pi,0,0,0)}
=I_4\otimes\operatorname{diag}(m+k,m,m+k+2)
+\sin\alpha\,\gamma_1\otimes
\begin{pmatrix}0&0&1\\0&0&0\\-1&0&0\end{pmatrix}.
\tag{8}
\]

The vertical evaluation label in (8) refers to this block in the complete
invertible Fourier basis, not to a changed field theory.
Using `gamma_1^2=I_4`, its full determinant is

\[
\begin{aligned}
\det D_W(m)\big|_{(\pi,0,0,0)}
&=m^4\left[(m+k)(m+k+2)+2k-k^2\right]^4\\
&=m^4(m+2k)^4(m+2)^4.
\end{aligned}
\tag{9}
\]

Its charge-oriented Pfaffian, normalized by the charge Pfaffian on
all twelve entries, is exactly

\[
m^2(m+2k)^2(m+2)^2.
\tag{10}
\]

One can obtain (10) either by direct Pfaffian recursion or by its square
(9) and its monic leading coefficient. The finite verifier checks it
directly. In particular the original matrix has an exact four-dimensional
kernel at `m=-2k`, while the entire kinetic matrix at that mass has
Hermitian entries `(-k,-2k,2-k)` on each spinor.

For `-3k<=m<-k`, the complete kinetic comparison's Pfaffian on the same
twelve entries is

\[
m^2\left[|m+k|(m+k+2)+2k-k^2\right]^2.
\tag{11}
\]

All its Hermitian diagonal entries are strictly positive on a neighborhood
of `m=-2k`. It is consequently invertible and has positive orientation
there, including at the original crossing.

## 4. Every remaining Fourier factor is unchanged

The inequality `1-cos(alpha)>=2 alpha^2/pi^2` on `[0,pi]`, combined with
(3), gives `alpha<=pi/(8N)`. All distances in the next argument are
distances to an integer multiple of `2pi`, chosen in `[0,pi]`.

For `p_0!=pi`, the temporal kinetic matrix has eigenvalues
`1+cos p_0` on the first two colors and `1-cos p_0` on the third.
The thermal grid gives distances at least `2pi/N` from `pi` and at
least `pi/N` from zero, respectively. Hence all three temporal
kinetic eigenvalues are at least `2/N^2`.

For `p_0=pi`, if `p_2` or `p_3` is nonzero, its scalar spatial kinetic
term is at least `1-cos(2pi/N)>=8/N^2`.

The remaining labels have `p_0=pi`, `p_2=p_3=0`, `p_1!=0`.
The full first-direction kinetic matrix has the eigenvalues

\[
1-\cos p_1,\qquad 1-\cos(p_1+\alpha),\qquad
1-\cos(p_1-\alpha).
\tag{12}
\]

The relevant angular distances are at least `2pi/N-alpha>=15pi/(8N)`
for the last two, and at least `2pi/N` for the first. Each is therefore
at least `2/N^2`. The other direction kinetic matrices are nonnegative;
no commutativity of these color matrices is needed to add that bound.

Thus, on **every** Fourier label except `(pi,0,0,0)`,

\[
K\ge\frac2{N^2}I_{12},\qquad
K+m\ge\left(\frac2{N^2}-3k\right)I_{12}>0
\quad (|m|\le3k).
\tag{13}
\]

Consequently the exact kinetic correction `|K+m|-(K+m)` vanishes on
each of these factors. The original and comparison matrices coincide
there and are invertible. This proves that all `12N^4-12` entries in
these remaining factors are accounted for exactly.

To keep the Pfaffian orientation explicit, the Fourier labels pair with
their opposites under the original transpose bilinear form. The one
exceptional label is self-opposite. Its real Fourier basis column has
unit bilinear norm. All other paired factors, including any other
self-opposite labels, occur identically in the two full Pfaffians and
have no zero on `|m|<=3k`. Their common orientation is positive at
positive `m`; the exceptional factor (10) has only even-order zeros
in this interval, so the full original vacuum is strictly positive
away from `m=0,-2k`.

## 5. Exact full-field ratio and parity boundary

Dividing the **complete** original and comparison Pfaffians and using
(10)--(13) gives, for `-3k<m<-k`, `m!=-2k`,

\[
\boxed{
\frac{\operatorname{Pf}(C[D_W(m)+|K+m|-(K+m)])}
     {\operatorname{Pf}(CD_W(m))}
=\left[
\frac{|m+k|(m+k+2)+2k-k^2}
     {(m+2k)(m+2)}\right]^2.}
\tag{14}
\]

Use `epsilon=m+2k` solely as the signed distance to this exact mass
crossing. Equation (14) becomes

\[
\left[
\frac{2k(2-k)-2(1-k)\epsilon-\epsilon^2}
     {\epsilon(2-2k+\epsilon)}\right]^2,
\qquad
\lim_{\epsilon\to0}\epsilon^2
\frac{\operatorname{Pf}(C[D_W(m)+|K+m|-(K+m)])}
     {\operatorname{Pf}(CD_W(m))}
=\left[\frac{k(2-k)}{1-k}\right]^2>0.
\tag{15}
\]

At the crossing the full kinetic correction has rank eight and trace

\[
\operatorname{Tr}(|K-2k|-(K-2k))=24k.
\tag{16}
\]

It can therefore be arbitrarily small while the comparison fails to be
relatively bounded. The exact Wilson relation between the original
covariant derivatives and `K` remains valid; it cannot prevent this
example.

The full polynomial in the input's kinetic parameter `z`, restricted
only for calculation to the displayed complete twelve-entry factor at
the crossing, is

\[
\frac{\operatorname{Pf}\!\left(
C\left[D_W(-2k)+\frac{1+z}{2}(|K-2k|-(K-2k))\right]\right)}
{\operatorname{Pf}C}
=4k^4(2-k)^2z^2(z+1)^2.
\tag{17}
\]

In the **whole** operator (17) is multiplied by the common strictly
positive product from (13). Hence its degree is four, its integrated
coefficient interpretation is not being invoked, and its pointwise
even and odd coefficient sums are equal at the crossing. In nearby
positive-vacuum backgrounds their ratio tends to one. The exact physical
Wilson family therefore realizes the same parity boundary that the
prior packet established only in an auxiliary example.

For any fixed mass (2), set `k=-m/2`, which lies strictly inside (3).
Then vary `k` through nearby unequal values while keeping that original
mass fixed. Formula (14) diverges; the original vacuum is positive at
each unequal value. Since it and the kinetic comparison are continuous
in all compact links, each arbitrarily large ratio also holds on a
nonempty open neighborhood with positive original vacuum. Every such
neighborhood has positive product Haar measure. This proves the
essential-supremum statement of section 1, even inside the input's
degree-four tube.

## 6. Scope and verification

The exact finite verifier calculates the complete twelve-entry
Pfaffians, the correction and coefficient polynomial, the full Clifford
and charge relations, and every Fourier label of the original `N=3`
thermal lattice. That smaller period is a finite control, not an admitted
B08 period. The all-period proof is (3)--(15). A rational admitted-period
fixture at `N=39` separately checks the exact parameter and mass-domain
inequalities and ratios. No floating-point eigenvalue calculation is
used as proof. The checker uses exactly the inherited original Wilson
current verifier's four Clifford matrices and `C=gamma_2 gamma_0`; no
spinor convention change is introduced.

This obstruction does not bound the measure of neighborhoods of the
crossing and does not invalidate gauge integration. In particular,
the complete original normalization must still be estimated by its
signed gauge integral, with source saturation retained. A proof using
uniformly controlled absolute-minor laws and rare-field estimates can
remain valid even though the pointwise relative bound is impossible.
The result changes no milestone, score, regulator, source family, or
physical mass prescription.

Internal contribution disclosure: `/root/scope_review` suggested an
alternative all-mode perturbation norm proof and checked the angular
lower-bound route used here during discussion. That suggestion is
distinct from an independently frozen review. The explicit compact
background, full kinetic cancellation, Pfaffian calculation and exact
coefficient boundary were derived by `/root/normalization`.
During review that agent requested using the original current verifier's
Clifford frame in the checker; the change was made and the entire exact
checker was rerun before final review.
