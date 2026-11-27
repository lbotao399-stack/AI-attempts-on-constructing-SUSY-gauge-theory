# A coupling-independent lower bound for the full Wilson partition

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, mass agent `/root/mass`.
Task `stage45-curved-20261124`, Issue 99, under Issue 72.
Canonical input: `22fc7463f74da9aeb68d1882bbc27232365b4a8d`.
This is an analytic theorem for the original thermal Wilson–Majorana
integral. A separately attributed AI mathematical review is required.

## 1. Exact normalization relative to the same pure-gauge integral

Use the action, normalized Berezin orientation, four spinor components,
three colors and temporal seam of
[the thermal mass endpoint](../../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md).
There are `V = V_s N_t` sites and `12V` Majorana generators. Let
`Z_gauge` denote precisely the integral of the original Wilson gauge
weight over all its original links, with no fermion factor. Its coupling,
boundary conditions and normalized Haar measures are unchanged. The
canonical mass is `m`, and the positive one-slice matrix is

\[
B_m=(1+m)I+W_s,\qquad
W_s=\frac12\sum_{i=1}^3(T_i-1)^\dagger(T_i-1)\ge0.
\tag{1}
\]

The exact full local density is equation (2) of
[the signed-mass transfer comparison](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md):

\[
F_m^{\rm can}
=E\det B_m\,\Gamma(B_m^{-1})E^\dagger,
\qquad E=\exp(-c^TA_{\rm can}c/2).
\tag{2}
\]

All occupation degrees in `Gamma` remain. The pairing operator `E` is
independent of mass. For `-1<m<m'`, each nonnegative eigenvalue of `W_s`
satisfies

\[
\frac{1+m}{1+m'}
\le\frac{1+m+w}{1+m'+w}\le1.
\tag{3}
\]

There are `6V_s` one-particle modes. On every occupation vector the
middle factor of (2) is the product of the eigenvalues of `B_m` on
the unoccupied modes. Therefore, on the complete Fock space,

\[
\left(\frac{1+m}{1+m'}\right)^{6V_s}F_{m'}^{\rm can}
\le F_m^{\rm can}\le F_{m'}^{\rm can}.
\tag{4}
\]

The fixed positive gauge-convolution congruence preserves (4). The
exact transfer identity of the cited input is on the same physical
gauge-invariant Hilbert space at both masses. The min–max inequality
for the full compact positive transfers, followed by summation of
their eigenvalues to the power `N_t`, gives

\[
\left(\frac{1+m}{1+m'}\right)^{6V}Z_{m'}
\le Z_m\le Z_{m'}.
\tag{5}
\]

This does not use an operator-order assertion for noncommuting integer
powers. No fermionic state is removed from either trace.

The complete normalized Pfaffian polynomial has leading mass coefficient
one on every gauge configuration. Consequently its **gauge integral** has
leading coefficient `Z_gauge`, and compactness gives

\[
\lim_{m'\to+\infty}\frac{Z_{m'}}{(1+m')^{6V}}
=Z_{\rm gauge}.
\tag{6}
\]

For clarity, the polynomial `Z_m` is not monic unless the pure-gauge
partition has separately been divided out. Equation (6) keeps that factor.
Taking this limit in the lower bound in (5) proves

\[
\boxed{Z_m\ge(1+m)^{6V}Z_{\rm gauge}>0,
\qquad m>-1.}
\tag{7}
\]

The result holds for every positive coupling and every finite spatial
volume and temporal period to which the exact positive thermal transfer
applies. It includes negative bare mass. It assumes neither pointwise
positivity nor invertibility of the physical background Pfaffian.
The compact gauge cycle and all physical kernel strata remain.

Taking the derivative limit of (5), without using any source-free
convexity assertion, also proves

\[
\boxed{0\le\partial_m\log Z_m\le\frac{6V}{1+m}.}
\tag{8}
\]

Equations (7)–(8) concern the original unfluxed thermal theory. A
parity-weighted temporal trace or a changed center background is not
covered by this transfer argument.

## 2. Complete source minors with no combinatorial loss

Let `F_1,...,F_(2k)` be any original, possibly gauge-dependent,
mass-independent row functionals, with `0 <= k <= 6V`. Let `O(U)`
be any bounded mass-independent gauge function with arbitrary joint
dependence on all spacetime links. These are the same source hypotheses
as section 3 of the thermal mass endpoint; no time-slice factorization
is imposed here.

For its complete unnormalized Majorana coefficient `P_(m,F)(U)`,
the complementary-minor bound can be sharpened to

\[
|P_{m,F}(U)|
\le \|D_W(m)\|^{6V-k}
                  \prod_{j=1}^{2k}\|F_j(U)\|_2.
\tag{9}
\]

To prove (9), if the rows are dependent their exterior product is zero.
Otherwise complete an orthonormal basis of their span to a unitary basis
of the **entire** `12V`-dimensional Majorana space. Exact Berezin change
of variables gives the Gram determinant of the inserted rows times one
complementary Pfaffian. The unitary Jacobian has modulus one. The full
skew matrix still has norm `||D_W(m)||`; its complementary minor has
modulus at most that norm to the power `6V-k`. Finally
`det(F F^dagger)^(1/2) <= product_j ||F_j||_2`.
This is the complete insertion integral, including full saturation.
It is not a modified integration over fewer physical fields. The same
argument is the comass bound used in the canonical terminal-source
theorem, now applied at the original Wilson cutoff.

For real `m>-1`, the four directed spin-shift pairs in `D_W` are
unitary and commute with their spin factors. Hence

\[
\|D_W(m)\|\le m+8.
\tag{10}
\]

Combining (7), (9), and the **same** pure-gauge integral gives

\[
\boxed{
\left|\left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m\right|
\le
\frac{(m+8)^{6V-k}}{(1+m)^{6V}}
\sup_U\left[|O(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2\right].}
\tag{11}
\]

Odd total degree is exactly zero. Every even degree through `12V`
is covered. Finite sums of such terms cover the original polynomial
composites and their contacts with their actual coefficients retained.
In particular the signed normalization admits the finite bound

\[
\boxed{\frac{Z_{\rm abs}(m)}{Z_m}
\le\left(\frac{m+8}{1+m}\right)^{6V},\qquad m>-1.}
\tag{12}
\]

This has explicit exponential volume dependence; it is not the
uniform average-sign theorem missing from C14.

## 3. Coupling-independent continuity in the original bare mass

Keep the existing interval `|m| <= epsilon = 1/2592`. On the complex
circle of radius `1/2` about any such real mass, `|z|<1` and
`||D_W(z)|| <= 9`. Cauchy's formula applied to the entire complementary
Pfaffian polynomial and (9) gives, pointwise on every compact background,

\[
|P_{m,F}(U)|\le9^{6V-k}\prod_j\|F_j(U)\|_2,
\qquad
|\partial_mP_{m,F}(U)|\le2\,9^{6V-k}\prod_j\|F_j(U)\|_2.
\tag{13}
\]

Integrating either bound retains the factor `Z_gauge`. Differentiate
the actual normalized expectation, and use (7) and (8). The result is

\[
\boxed{
\begin{aligned}
\left|\partial_m
\left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m\right|
&\le
\left(2+\frac{6V}{1-\varepsilon}\right)
\frac{9^{6V-k}}{(1-\varepsilon)^{6V}}\\
&\quad\times
\sup_U\left[|O(U)|\prod_j\|F_j(U)\|_2\right].
\end{aligned}}
\tag{14}
\]

The right side times `|m-m'|` bounds the difference at any two masses
in the interval. The same inequality holds after taking the supremum
over `|O|<=1`, so it is a total-variation statement for the complete
source measures. The sources may contain arbitrary nested temporal
transport; their actual full row norms remain in (14).

Compared with equation (10) of the thermal mass endpoint, (14) removes
the factor `exp(24 beta V)`, reduces the Pfaffian exponent from `12V-k`
to `6V-k`, and removes `binom(12V,2k)^(1/2)`. None of these improvements
assumes a physical inverse or a sign for a background source minor.

For example, on `V=N^4`, suppose a fixed source family has at most
`C_F N^p` terms, scalar coefficients bounded by `C_F N^p`, at most
`2k` rows per term, and each row norm bounded by `C_F N^p`, where
`C_F>=1` and `p>=0`. Its derivative is bounded by

\[
\left(2+\frac6{1-\varepsilon}\right)
C_F^{2k+2}N^{4+(2k+2)p}
\left(\frac9{1-\varepsilon}\right)^{6N^4}.
\tag{15}
\]

The logarithm of (15) is bounded by

\[
N^4\left[
6\log\frac9{1-\varepsilon}
+4+(2k+2)p
+\log\left(2+\frac6{1-\varepsilon}\right)
+(2k+2)\log C_F\right],\qquad N\ge1.
\tag{16}
\]

Thus the common mass perturbation `exp(-N^5)` has error at most
`exp(-N^5/2)` once `N` is at least twice the bracket in (16) and both
masses remain in the original interval. This statement is uniform in
the positive coupling, including any chosen running-coupling sequence.
It is a same-cutoff continuity theorem around an arbitrary admitted
center; it does not identify that center as a critical mass.

## 4. What this proves and what remains

The scalar lower bound (7), all-background coefficient estimate (11),
and coupling-independent mass response (14) are new exact consequences
of the original transfer and complete source normalization. They
sharpen the canonical mass-continuity input. Their constants still grow
exponentially with the number of original sites.

They supply no lower bound for the separated Ward determinant and no
relative smallness of its complete residual mass insertion. They do
not prove the interacting soft-mass trajectory, renormalized physical
composite bounds, or next-input membership. B08, C14, C15 and the
Wilson score remain unchanged.

**Immutable inputs:** signed transfer comparison and thermal mass
endpoint at canonical commit `22fc7463f74da9aeb68d1882bbc27232365b4a8d`;
complete terminal-source comass argument at that same commit,
`n1/research/stage45_20261124/sources/complete_terminal_source_interface.md`,
section 1. The analytic proof uses their full exact formulas; no finite
numerical simulation is used to infer uniformity.
