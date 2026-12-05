# Sharp compensated-mass constants and the original gauge integral

Task `overlap-adjoint-20261205`, Issue #305, adjoint overlap C14/C18.
Input main: `5a620493a0e5f4989ec6ce00855f7a285c111afc`.
Human operator: Li Botao. Author: OpenAI GPT-6 Astra Pro,
agent `/root/closure_independent`. Date: 5 December 2026 (Asia/Shanghai).

This note keeps the complete original overlap matrix and Majorana source
polynomial. The physical comparison applies to every admitted field, with
all exact zero modes retained. The final two-atom example is explicitly an
algebraic countermodel to interchanging a nonlinear operation and integration;
it is not asserted to be a realization of the original gauge ensemble.

Use the notation already fixed in
[compensated_physical_mass.md](compensated_physical_mass.md):
`p_m = Pf(C D_m)`, `D_m = m+(1-m)D`, `x=m^2`, the squared singular value
`u`, the integer `k`, the same-field product `G_k`, and its single-mode
factor `g(u)`. For `0<x` and `kx<=1`, the previously unspecified constant is
exactly

\[
 c_k=\prod_{j=1}^{k}
           j^{(-1)^{j+1}\binom{k}{j}}>0.
 \tag{1}
\]

## 1. Two sharp scalar inequalities

For every `0<=u<=1`, including `u=0`,

\[
\boxed{
 \max\{u,\ c_k[u+x(1-u)]\}
 \ \le\ g(u)\ \le\ u+c_kx(1-u).
}
\tag{2}
\]

The same constant `c_k` is optimal in both the lower comparison with
`u+x(1-u)` and the upper additive comparison with `u`: at `u=0`,
`g(0)=c_k x`. For `k=1` all statements are equalities.

Here is a proof for every integer `k>=2`. For `u>0` put
`v=x(1-u)/u`, exactly as in the earlier note. The finite-difference identity

\[
 \sum_{j=0}^{k}\frac{(-1)^j\binom{k}{j}}{1+jv}
       =\frac{k!v^k}{\prod_{j=1}^{k}(1+jv)}
\]

follows by putting the left side over the displayed common denominator:
its first `k` Taylor coefficients at zero vanish except for the stated
degree `k` numerator, or equivalently by the partial fractions of that
rational function. Consequently

\[
 \frac{d}{dv}\log
       \prod_{j=1}^{k}(1+jv)^{(-1)^{j+1}\binom{k}{j}}
  =\frac{k!v^{k-1}}{\prod_{j=1}^{k}(1+jv)}.
\tag{3}
\]

This derivative is nonnegative, giving `g(u)>=u`. Subtracting the logarithmic
derivative of `1+v` gives

\[
 \frac{d}{dv}\log
 \frac{\prod_{j=1}^{k}(1+jv)^{(-1)^{j+1}\binom{k}{j}}}{1+v}
 =\frac{k!v^{k-1}-\prod_{j=2}^{k}(1+jv)}
        {\prod_{j=1}^{k}(1+jv)}\le0.
\tag{4}
\]

Its value tends to `c_k` as `v` tends to infinity, since the sum of the
integer exponents is one. This proves the lower bound in (2).

For the upper bound, differentiate once more without taking logarithms.
The second derivative of the product in (3) has the sign of the polynomial

\[
 (k-1)\prod_{j=1}^{k}(1+jv)
 -v\frac{d}{dv}\prod_{j=1}^{k}(1+jv)+k!v^k.
\tag{5}
\]

Its coefficients at degrees `k` and `k-1` vanish. Its coefficient at each
degree `0<=l<=k-2` equals

\[
 (k-1-l)
 \sum_{1\le j_1<\cdots<j_l\le k}j_1\cdots j_l>0,
\]

with the empty product equal to one. Thus the product is convex. Its
derivative tends to `c_k` at infinity by its rational expression and
degree one. The derivative is therefore at most `c_k` at every `v>=0`.
Integration from zero, where the product equals one, gives the upper bound
in (2). Taking the endpoint limit in `u` proves the same inequalities at
`u=0`; `u=1` is immediate.

For the three-mass product this yields the fully explicit statements

\[
 c_3=\frac38,\qquad
 g(u)-u
 =\frac{x^3(1-u)^3[2u+3x(1-u)]}
        {[u+2x(1-u)]^3},
\tag{6}
\]

\[
 \max\left\{u,\frac38[u+x(1-u)]\right\}
 \le g(u)\le u+\frac38x(1-u).
\]

The all-mode mass formula from
[spectral_mass.md](spectral_mass.md) now gives, with no scalar density
removed from either side,

\[
\boxed{
 p_0\le G_k\le p_{\sqrt{c_k}\,m},
 \qquad c_k^{3|\Lambda|}p_m\le G_k.
}
\tag{7}
\]

There are `12|Lambda|` fine singular values, each with the original
one-quarter exponent. This accounts for the exponent `3|Lambda|` in (7).
The upper scalar-mass bound in (7) is an auxiliary inequality; it still has
the extensive ultraviolet mass cost and does not replace the compensated
product in the physical source estimate.

## 2. An explicit bound for every original terminal word

Keep `N=32b`, `b>=3`, `m=1/N`, the original terminal rank
`r=12*32^4`, and `c_b=(1-b^{-1})/2`.
The source domination in the earlier compensated-mass note now reads

\[
\boxed{
 T_b(U)\le
   \left(c_b+\frac{32}{\sqrt{c_k}}\right)^{r/2}G_k(U).
}
\tag{8}
\]

For completeness, multiply the full shifted overlap matrix
`D+(bc_b)^{-1}Q_b^TQ_b` on each side by
`g(|D|^2)^{-1/4}`. Its first summand has operator norm at most one by
`g(u)>=u`. Its second has rank at most `r` and norm at most
`1/(bc_b sqrt(c_k)m)` by `g(u)>=c_k m^2`. The singular-value min--max
inequality bounds the determinant modulus by
`[1+1/(bc_b sqrt(c_k)m)]^r`. Restoring the complete determinant and taking
its Pfaffian square root gives (8). Every `g(u)` is positive, including at
fine zero modes, so no inverse of the massless matrix has been used.

The all-word comparison can also be sharpened directly. Let `I_J` be the
original coefficient of a terminal coordinate insertion on an even subset
`J`, as in [terminal_normalization_equivalence.md](terminal_normalization_equivalence.md).
At `T_b>0` the exact terminal density is

\[
 T_b\exp\left(\frac12\chi_b^T C D_b\chi_b\right),
 \qquad
 \|D_b\|\le\frac{2}{1+b^{-1}};
\]

both statements were proved for all such fields, including fine zero modes,
in [terminal_spectral_probability.md](terminal_spectral_probability.md).
The original coefficient `I_J` is `T_b` times the signed complementary
principal Pfaffian of `CD_b`. Its square is the determinant of that
principal skew matrix. Its singular values are bounded by `||D_b||`.
Therefore

\[
\boxed{
 |I_J(U)|
 \le\left(\frac{2}{1+b^{-1}}\right)^{(r-|J|)/2}T_b(U).
}
\tag{9}
\]

The earlier full-source theorem proves `I_J=0` when `T_b=0`, so (9) is
valid on every field. Odd words vanish. For arbitrary independent terminal
rows, orthonormalize the rows and extend that orthonormal set to a unitary
basis of the same full terminal space. The Berezin Jacobian has modulus one;
the ordered insertion acquires exactly the square root of its Hermitian
Gram determinant. The same complementary-Pfaffian proof then gives (9)
with that Gram factor. Dependent rows have zero exterior product. This is
a full Berezin calculation; no physical fields or modes have been discarded.

Combining (8)--(9), using `c_b<=1/2`, gives for every coordinate word

\[
 |I_J(U)|\le
 \left(1+\frac{64}{\sqrt{c_k}}\right)^{r/2}G_k(U).
\tag{10}
\]

In particular the right side at `k=3` is exactly

\[
 \left(1+64\sqrt{\frac83}\right)^{6\cdot32^4}
 \frac{p_{1/N}(U)^3\,p_{\sqrt3/N}(U)}{p_{\sqrt2/N}(U)^3}.
\tag{11}
\]

The positive massive denominator in (11) is nonzero on every original
field. With any fine gauge spectator of supremum norm at most one,
integration against the unchanged gauge weight and division by the original
`Z_0` preserve (10). Thus the missing sufficient estimate is precisely a
cutoff-uniform upper bound for

\[
 \frac1{Z_0}\int\prod_e dU_e\,\prod_pW_\beta(U_p)\,
 \frac{p_{1/N}(U)^3\,p_{\sqrt3/N}(U)}{p_{\sqrt2/N}(U)^3}.
\tag{12}
\]

The all-mode cancellation above the physical spectrum remains the
same-field cancellation in (3) of the earlier note. Bounds on the separate
partition functions do not imply (12).

## 3. Why a product of partition functions cannot supply (12)

This assertion has an exact countermodel preserving every spin/color
coordinate and the Majorana algebra. On `12V` coordinates retain the
original charge matrix and chirality, and take a positive probability
space with two atoms. At one atom `D=1`; at the other `D=0`. Both full
matrices obey the Ginsparg--Wilson, charge-transpose and antiunitary
identities. Both have index zero: the full chirality trace is zero. The
second atom has all `12V` exact zero modes, which are retained.

Fix `0<x<=1/3`, set `m=sqrt(x)`, and give the first atom probability
`x^{3V}/(1+x^{3V})`, the second probability `1/(1+x^{3V})`.
Use `Z_m` for the expectation of the same complete Pfaffian in this
countermodel only. The Berezin orientation is the original one,
`p_1=1`: in a coordinate ordering for which the ordinary matrix Pfaffian
of `C` is minus one, divide both atom Pfaffians by that fixed sign.
Direct evaluation gives

\[
 Z_0=\frac{x^{3V}}{1+x^{3V}},\qquad
 Z_{\sqrt j\,m}=Z_0(1+j^{3V}),\qquad j=1,2,3.
\]

The compensated product before integration gives

\[
 \frac{\mathbb E G_3}{Z_0}=1+\left(\frac38\right)^{3V}>1.
\tag{13}
\]

If the products and negative powers were instead applied after integration,
the result would be

\[
 \frac{Z_m^3Z_{\sqrt3m}}{Z_{\sqrt2m}^3Z_0}
   =\frac{8(1+3^{3V})}{(1+2^{3V})^3}.
\tag{14}
\]

Already for one complete spin/color cell (`V=1`), (13) is `539/512`,
whereas (14) is `224/729<1`. This one-cell control is not a physical
thermal lattice. At the even field count `V=2`, the values are exactly
`262873/262144` and `1168/54925`. The same failure holds at `V=16`, the
coordinate count of a lattice of extent two in every direction, and at
`V=N^4` for every physical thermal cutoff considered in this packet.
The algebraic matrices are still not claimed to be Wilson-stencil
realizations at those field counts. For every positive integer `V`,

\[
 \frac{8(1+3^{3V})}{(1+2^{3V})^3}
 \le16\left(\frac38\right)^{3V},
\]

so the ratio of the true expression (13) to the proposed replacement (14)
is unbounded as `V` increases. In particular there is no
volume-independent comparison constant in that direction that follows
from positive measure, full Majorana field content, the exact
Ginsparg--Wilson identities and mass-polynomial positivity alone.

This example does not assert that either atom is generated by the original
Wilson-overlap stencil. It identifies the precise invalid step in an
argument that would try to deduce (12) only from separate massive pressure
estimates. A proof for the physical gauge measure must use additional
same-field information. The full C14 and C18 acceptance statements remain
open; no score increment is claimed here.

## Verification

`python3 -I -B n1/research/overlap_adjoint_20261205/check_compensated_mass_sharp.py`
checks the finite rational identities, the sharp inequalities on a declared
rational grid, all even coordinate words in complete twelve-coordinate
Majorana fixtures, and (13)--(14) with their field counts. These finite
checks supplement the analytic all-`k` proof; they do not establish (12).

Signed: OpenAI GPT-6 Astra Pro, `/root/closure_independent`.
