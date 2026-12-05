# Full Haar translations from the original logarithmic kinetic moment

5 December 2026. Human operator: Li Botao. Author: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/overlap_audit`. Existing Issue150, task
`cliff40-16`, PR292. Scientific input
`d43738025b4c6b7a4e8691e8e89e557bfacc2a07`; instruction main
`e845c9e2142ea5f679c229685ccc703efa0a819e`.

The new unconditional result is (5), and its actual complete-current
application (6). Every SU(2) representation, original Fock occupation,
spinor output and signed physical normalization is retained. Section4
gives a conditional full-clover lower bound: its two hypotheses must
hold in the same kinetic-centered presentation. It does not import a
potential-centered plaquette estimate as a kinetic-centered one.

The root suggested the finite-shift uncertainty identity after the
bounded-translation estimate was proposed. The author supplied the
one-leaf variation of the complete original clover and the constant576.
This contribution is disclosed separately from independent review.

## 1. The entire one-link spectrum

The original one-link Wilson convolution has kernel
`exp[-beta+beta tr(U^{-1}V)/2]`, with normalized SU(2) Haar measure.
Its scalar eigenvalue on spin `j`, including every nonnegative
half-integer `j`, is

\[
\lambda_j=\frac{2e^{-\beta}}\beta I_{2j+1}(\beta),
\qquad \frac{\lambda_j}{\lambda_0}
=\frac{I_{2j+1}(\beta)}{I_1(\beta)}.
\tag{1}
\]

Here `I_n` is the positive modified Bessel function. Formula(1) follows
by inserting the full character `sin((2j+1)theta)/sin(theta)` in Haar's
class integral and integrating the factor `sin(theta)` by parts.
The dimension `2j+1` cancels exactly. This uses the complete original
convolution; it makes no finite-representation replacement.

For positive integer `nu`, the positive Neumann product integral is

\[
I_\nu(\beta)^2-I_{\nu-1}(\beta)I_{\nu+1}(\beta)
=\frac4\pi\int_0^{\pi/2}
 I_{2\nu}(2\beta\cos\theta)\sin^2\theta\,d\theta>0.
\tag{2}
\]

It follows from the standard [Neumann product][neumann] and
[imaginary-argument connection][connection] formulas. The original
integer-order Bessel series also proves positivity directly. Combine
(2) with the [exact recurrence][recurrence]
`I_(nu-1)-I_(nu+1)=2nu I_nu/beta`. Then

\[
\frac{I_\nu}{I_{\nu+1}}-\frac{I_{\nu+1}}{I_\nu}
>\frac{2\nu}{\beta},
\qquad
\frac{I_{\nu+1}}{I_\nu}
<\exp[-\operatorname{arsinh}(\nu/\beta)].
\]

Since `arsinh(x)>=x/(1+x)` for `x>=0`, summing every factor of(1)
gives, including `j=0`,

\[
\boxed{\begin{aligned}
-\log\frac{\lambda_j}{\lambda_0}
&\ge\sum_{\nu=1}^{2j}\frac{\nu}{\beta+\nu}
\ge\frac{j(2j+1)}{\beta+2j}\\
&\ge\frac23\min\left\{\frac{j^2}{\beta},j\right\}.
\end{aligned}}
\tag{3}
\]

The first scalar inequality follows by differentiating
`arsinh(x)-x/(1+x)` from zero. For the last line, on `j<=beta`
subtracting `2j^2/(3beta)` gives the nonnegative numerator
`j[4j(beta-j)+3beta]`. On `j>=beta`, subtracting `2j/3` gives the
nonnegative numerator `j[2(j-beta)+3]`. These are bounds for the
whole spectrum, including its arbitrarily high representations.

## 2. A bounded derivative without a Casimir moment

The original Haar generator has normalization `T_a=-i sigma_a/2`.
Thus `L_e^a` has generator eigenvalues between `-ij` and `ij` on
spin `j`. For `beta>=1`,

\[
\|e^{L_e^a/\beta}-I\|_{j}^{\,2}
\le\min\{4,j^2/\beta^2\}
\le\frac3\beta\left[-\log(\lambda_j/\lambda_0)\right].
\tag{4}
\]

For `j<=beta`, the ratio to the last line of(3) is at most
`3/(2beta)`. For `beta<=j<=2beta` it is at most `3j/(2beta^2)`,
and for `j>=2beta` it is at most `6/j`. Both latter bounds are at
most `3/beta`.

The spectral theorem for the complete central convolution now gives

\[
\boxed{
\|(e^{L_e^a/\beta}-I)\psi\|^2
\le\frac3\beta
\langle\psi,-\log(K_e/\lambda_0)\psi\rangle.}
\tag{5}
\]

This is an operator-form inequality on the full kinematic Hilbert
space, tensored with every remaining gauge and Fock coordinate.
It applies to physical columns even though a colored daughter need
not itself be physical. Right Haar translations obey the same bound.
The same proof permits any unit generator whose color direction
depends on the other links but is independent of the varied link:
that coefficient commutes with this `K_e`, and its spin-j generator
still has norm at most `j`.

The original two-incident derivative is the sum of commuting outgoing
and incoming generators on different bonds. Its finite translation
has squared error at most `6/beta` times the sum of their two
logarithmic kinetic forms, by the full product identity and Cauchy.
No quadratic Casimir upper bound is asserted. Such an upper bound
does not follow from a logarithmic moment at arbitrarily high spin.

## 3. Actual current-plane consequence on the prescribed family

The [complete source-plane theorem][plane], equation(28), bounds the
one-link logarithmic moment of every nonzero complete original source
`Phi=v_1 chi^E+v_2 chi^B` by

\[
\log\frac{54\pi\sqrt e}{25}
+\frac{6\pi}{1+m}+\frac32\log(1+4\beta)
+\frac{16}{15}(2640+80\log\beta).
\]

Here the entire transfer and the entire current column are in exactly
that theorem's kinetic-centered presentation. Applying(5) to every
original output row gives the actual same-presentation bound

\[
\boxed{\begin{aligned}
&\frac{\sum_a\|(e^{L_e^b/\beta}-I)
 T^{(t-2)/2}T_{\Phi_a}T^{(N-t-2)/2}\|_2^2}
 {N^3Z_N\langle\Phi,\Phi\rangle_t}\\
&\quad\le\frac3\beta\left[
\log\frac{54\pi\sqrt e}{25}
+\frac{6\pi}{1+m}+\frac32\log(1+4\beta)
+\frac{16}{15}(2640+80\log\beta)\right].
\end{aligned}}
\tag{6}
\]

The index `a` is the full output spinor; `b` is the original Haar
color. The actual domain includes `m=-1/2`, `beta=4 log N`, `t=N/3`,
every `3|N`, `N>=36`. On this family(6) is exactly

\[
\frac3{4\log N}\left[
\log\frac{54\pi\sqrt e}{25}+12\pi
+\frac32\log(1+16\log N)
+\frac{16}{15}(2640+80\log(4\log N))\right]
\longrightarrow0.
\tag{7}
\]

Every representation remains in(6); the conclusion is not derived
by dropping a high-spin tail. It retains the original complete Gram
as denominator and adds no volume conversion or absolute source floor.

## 4. Conditional uncertainty for the complete original clover

The following form argument concerns normalized positive physical
columns in one and the same kinetic-centered gauge-coordinate
presentation. Angular brackets in this section mean their normalized
quadratic-form sum. Suppose, for the plaquette and one link below,

\[
\left\langle1-\frac12\operatorname{tr}U_p\right\rangle
\le\varepsilon<1,
\qquad
\frac9\beta\left\langle-\log(K_e/\lambda_0)\right\rangle
\le\frac{(1-\varepsilon)^2}{4}.
\tag{8}
\]

No hypothesis in(8) is moved from another polar presentation.

Use the complete four-leaf `F_ij(x)` of the original source. Its
positive `(i,j)` leaf is
`U_i(x)U_j(x+i)U_i(x+j)^{-1}U_j(x)^{-1}`. The link
`e=(x+j,i)` occurs in this leaf and in none of the other three.
Vary that link on the left by the generator transported from `x`
using `U_j(x)^{-1}`. This coefficient is independent of the varied
link, so(5) applies. The positive leaf is right-multiplied by
`exp(-T_a/beta)`; the other three complete leaves remain untouched.

For this leaf the real trace `tr(T_a U_p)` changes exactly to

\[
\cos(1/(2\beta))\operatorname{tr}(T_aU_p)
+\sin(1/(2\beta))\frac12\operatorname{tr}U_p.
\tag{9}
\]

The original coefficient `1/8` in the four-leaf skew clover means
`F_ij^a=-1/2` times the sum of the four leaf traces in(9).
Thus its change is `-1/2` times the change in(9), with all remaining
leaves still present. Gauge invariance makes the expectation of each
uncontracted `tr(T_a U_p)` zero. Summing the three colors, the main
term in the expected translation commutator is consequently

\[
-\frac32\sin(1/(2\beta))
 \left\langle\frac12\operatorname{tr}U_p\right\rangle.
\tag{10}
\]

The three translation errors have total squared norm at most
`(9/beta)<-log(K_e/lambda_0)>` by(5). The difference of each
complete clover coefficient has supremum at most `sin(1/(4beta))`,
because only one original leaf varied. Cauchy therefore bounds the
error in replacing the translated column in(10) by the original
column by

\[
\sqrt3\sin(1/(4\beta))
\left[\frac9\beta\left\langle-\log(K_e/\lambda_0)\right\rangle\right]^{1/2}.
\tag{11}
\]

For any unitary translation and any real clover coefficient, the
root's exact commutator estimate is

\[
|\langle[\text{translation},F_{ij}^a]\rangle|
\le2\| (\text{translation}-I)\,\text{column}\|
        \|F_{ij}^a\,\text{column}\|,
\tag{12}
\]

with the same normalized direct-sum norms for a column family.
Indeed subtract the identity in both commutator terms; the norms of
the unitary and inverse-unitary differences on the column are equal.
Sum(12) over all three colors before applying Cauchy.

For `beta>=1`, `sin(1/(2beta))>=1/(3beta)` and
`sqrt3 sin(1/(4beta))<=1/(2beta)`. Equations(8)--(11) give a
commutator magnitude at least `(1-epsilon)/(4beta)`. Equation(12)
then proves the explicit full-clover lower bound

\[
\boxed{
\sum_a\langle(F_{ij}^a(x))^2\rangle
\ge\frac{(1-\varepsilon)^2}
 {576\beta\,\langle-\log(K_e/\lambda_0)\rangle}.}
\tag{13}
\]

If the logarithmic moment were zero, (5) would make all three
translations fix the columns; (10)--(11) would contradict(8).
Thus the denominator of(13) is positive under its stated hypotheses.
This argument keeps the complete four-leaf curvature, uses no
unbounded derivative upper estimate, and retains all field and
occupation components. The actual magnetic CAR identity can be
composed with(13) only after placing its entire original source and
state in this same presentation.

## 5. Remaining physical comparison

Equation(6) is unconditional on the proved actual source-plane domain.
Equation(13) requires the first hypothesis of(8) for the literal
kinetic-centered plaquette multiplier. The already accepted spatial
plaquette estimate is potential-centered. Its full polar conjugate
is not automatically the literal multiplier in(8). A same-frame
comparison remains necessary before(13) becomes an actual current
curvature lower bound.

Even a proved equal-cut magnetic lower bound would still need local
transfer-energy control to yield a sufficient original separated-current
lower bound. Neither(6) nor the conditional(13) proves the negative
Ward determinant, its same-family mass root, or a score increment.

The adjacent exact verifier checks the positive Neumann coefficients,
all rational estimate constants, and the complete noncommuting
four-leaf link variation underlying(9)--(11). Its finite tests do not
replace the full-spectrum proof(1)--(5) or evaluate an interacting
compact gauge integral.

[plane]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d43738025b4c6b7a4e8691e8e89e557bfacc2a07/n1/research/november_b08_ward_sign_20261202/negative_mass_source_plane_coercivity.md
[neumann]: https://dlmf.nist.gov/10.9.E26
[connection]: https://dlmf.nist.gov/10.27.E6
[recurrence]: https://dlmf.nist.gov/10.29.E1
