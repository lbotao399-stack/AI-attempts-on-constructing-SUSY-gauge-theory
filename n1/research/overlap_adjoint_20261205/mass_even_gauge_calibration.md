# Critical mass response at a fixed gauge-only calibration

Issue #305; adjoint overlap; B08.5/C16 supplier. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`, internal AI derivation.
Input main: `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`.

Use the original zero-center thermal measure, `D_m=m+(1-m)D`, the fixed
Majorana orientation, all source coordinates, and the original `Z_m`.
The signed mass is used only for analytic continuation around the physical
endpoint `m=0`. No conditional massless Pfaffian is divided out. The source
and current conventions are those of [the original Ward response](ward_mass_response.md).
The external input is the already accepted all-field index statement in
[nonabelian_center_index.md](nonabelian_center_index.md); this note does
not supply a separate proof of that theorem.

## 1. A quadratic complex-mass estimate in the original vacuum units

The [spectral mass polynomial](spectral_mass.md), together with the
untwisted index divisible by four, gives at every original admitted field

\[
\operatorname{Pf}(CD_{-m})=\operatorname{Pf}(CD_m),\qquad
[m^{2j}]\operatorname{Pf}(CD_m)\ge0,\qquad
\sum_{j\ge0}[m^{2j}]\operatorname{Pf}(CD_m)=1.
\tag{1}
\]

The sum is finite. For a complex mass with `|m|<=1`, every nonconstant
monomial has modulus at most `|m|^2`. Therefore

\[
\left|\operatorname{Pf}(CD_m)-\operatorname{Pf}(CD)\right|
\le |m|^2\left[1-\operatorname{Pf}(CD)\right].
\tag{2}
\]

On a field where the physical massless vacuum vanishes, the right side
is still `|m|^2`. Such fields remain in the original integral. Integrating
(2) against its unchanged nonnegative gauge weight gives

\[
|Z_m-Z_0|\le |m|^2(Z_1-Z_0),\qquad
|Z_m|\ge Z_0\left[1-|m|^2\left(\frac{Z_1}{Z_0}-1\right)\right].
\tag{3}
\]

Thus the original normalized functional has a vacuum denominator which
does not vanish whenever

\[
|m|\le1,\qquad
|m|^2\left(\frac{Z_1}{Z_0}-1\right)<1.
\tag{4}
\]

This is a finite-cutoff domain expressed in actual integrated quantities;
`Z_1` appears only in its bound, and never replaces `Z_0` as normalization.
The explicit smaller disc

\[
|m|<\left[2\left(1+\frac{Z_1}{Z_0}\right)\right]^{-1/2}
\tag{5}
\]

has `|Z_m|>Z_0/2`. Its radius is positive by the existing massless anchor.

For any fixed bounded gauge-only insertion `O`, use `J_m(O)` for the
original undivided insertion already defined in the Ward note, with its
mass argument displayed. Equation (2) proves

\[
|J_m(O)-J_0(O)|
\le \|O\|_\infty |m|^2(Z_1-Z_0).
\tag{6}
\]

Because `|J_0(O)|<=||O||_infty Z_0`, the exact normalized difference obeys

\[
\boxed{
|\langle O\rangle_m-\langle O\rangle_0|
\le
\frac{2\|O\|_\infty |m|^2(Z_1/Z_0-1)}
 {1-|m|^2(Z_1/Z_0-1)}.}
\tag{7}
\]

No positivity of `O` is used. The numerator and denominator in this
estimate are at the same bare coupling and same cutoff. The finite
constant `Z_1/Z_0` has not been proved uniform on the running family.

## 2. Gauge-only calibration is even; the Ward mass is odd

Let `beta_0(beta,m)` be the gauge-only output coordinate from the original
Ward-response formula, defined by a fixed finite list of gauge-only
insertions and an analytic function of their normalized readings. Freeze
the defining loops and their physical normalization before differentiating.
Assume its defining denominators are nonzero on the neighborhood in use.
Equation (1) gives the exact identity

\[
\beta_0(\beta,-m)=\beta_0(\beta,m).
\tag{8}
\]

For example, the existing [rectangle calibration](rectangle_coupling_calibration.md)
has the signed-mass continuation

\[
\beta_0(\beta,m)=\frac{R\log N}{T}
\log\frac{\langle W_{R,T}\rangle_{m,\beta}}
               {\langle W_{2R,T}\rangle_{m,\beta}}.
\tag{9}
\]

Its two original vacuum denominators cancel in the ratio; no different
measure is introduced. At a massless point with both Wilson means
strictly positive, (6) supplies a complex neighborhood in which their
undivided numerators are nonzero. The logarithm in (9) is the analytic
branch extending the real logarithm there. This is a finite gauge
coordinate: the shrinking physical rectangles in the cited proof are
not a fixed-positive-distance renormalization condition.

On the original regular Ward domain the separately proved parity is

\[
\mathfrak m(\beta,-m)=-\mathfrak m(\beta,m),\qquad
\mathfrak m(\beta,0)=0.
\tag{10}
\]

Consequently the joint derivative at the actual massless point is exactly

\[
\boxed{
\left.
\begin{pmatrix}
\partial_\beta\beta_0&\partial_m\beta_0\\
\partial_\beta\mathfrak m&\partial_m\mathfrak m
\end{pmatrix}\right|_{m=0}
=
\left.
\begin{pmatrix}
\partial_\beta\beta_0&0\\
0&\partial_m\mathfrak m
\end{pmatrix}\right|_{m=0}.}
\tag{11}
\]

In particular, any nonzero mass response must still be proved; it does
not follow from parity. The two output coordinates are locally
invertible precisely when both diagonal entries in (11) are nonzero.

## 3. The exact branch holding the gauge reading fixed

Suppose `partial_beta beta_0!=0` and the original Ward determinant is
nonzero at the massless point. The analytic implicit function theorem
gives a unique local bare-coupling branch `beta(m)` with the same value
of `beta_0`. Evenness and uniqueness imply `beta(-m)=beta(m)`.
All quantities on the right below are evaluated at that same massless
point:

\[
\beta'(0)=0,\qquad
\beta''(0)=-\frac{\partial_m^2\beta_0}{\partial_\beta\beta_0},\qquad
\beta'''(0)=0.
\tag{12}
\]

The original Ward mass along this branch is odd. Its first and third
derivatives are exactly

\[
\boxed{
\left.\partial_m\mathfrak m\right|_{\beta_0,m=0}
=\left.\partial_m\mathfrak m\right|_{\beta,m=0},}
\tag{13}
\]

\[
\left.\frac{d^3}{dm^3}\mathfrak m(\beta(m),m)\right|_{m=0}
=\partial_m^3\mathfrak m
-3\frac{\partial_m^2\beta_0}{\partial_\beta\beta_0}
       \partial_\beta\partial_m\mathfrak m.
\tag{14}
\]

The original fixed-gauge-coordinate correction to the *linear* mass
response vanishes exactly. Equation (14) shows where coupling feedback
first re-enters; it is not omitted at nonlinear order. If the mass slope
is nonzero, the inverse conversion to the original physical mass
`mathfrak m/a` is

\[
\left.\frac{\partial m}{\partial(\mathfrak m/a)}\right|_{\beta_0,m=0}
=\frac{a}{\partial_m\mathfrak m(\beta,0)}.
\tag{15}
\]

The factor is the original `a=ell/N`. Nothing here proves a uniform
nonzero denominator in (15).

## 4. Complete source response and all zero-mode contacts

Use the existing even mass insertion from the Ward-response note,
`L=lambda^T C(1-D)lambda/2`, corresponding to unit bare mass derivative
and zero bare coupling derivative. The full polynomial identity gives

\[
\partial_m Z_m|_{m=0}=0,\qquad
\langle L\rangle_0=0.
\tag{16}
\]

For every original ordered source word, including additional gauge or
current dependence, differentiation along (12) therefore yields

\[
\boxed{
\left.\frac{d}{dm}\langle O\rangle_{m,\beta(m)}\right|_{m=0}
=\langle\partial_m O+O L\rangle_0.}
\tag{17}
\]

The explicit derivative of the word stays in (17); in particular a Ward
defect containing the bare mass is differentiated as a complete word.
The insertion is even, so no new permutation sign appears when it passes
an ordered word. Equation (17) follows by differentiating the original
finite source exponential before either integration. It thus holds
coefficientwise for the complete source polynomial, including every
original contact and saturated sector. It also passes through the exact
mass-independent physical block and its original contact kernel.

The first mass derivative of a two-row current now contains four gluino
coordinates. Fields with a four-dimensional kernel can contribute even
though their undifferentiated two-row cofactors vanish. They are kept in
(17), and may not be removed by using a covariance on invertible fields.

The original six current readings obey `s_2=tau_2=c_1=0` at zero mass,
`P=s_2 tau_1-s_1 tau_2`, and `delta=-c_2 tau_1`. Therefore (13) is
the full unrestricted expression

\[
\boxed{
\left.\partial_m\mathfrak m\right|_{\beta_0,m=0}
=\frac{\partial_m s_2\,\tau_1-s_1\,\partial_m\tau_2}
       {-c_2\tau_1}.}
\tag{18}
\]

Both differentiated readings in (18) mean their complete four-gluino
integrals from (17); products retain their original independent gauge
integrations. A sign or nonzero margin for this expression is still a
separate estimate.

For a mass-independent gauge word, the first derivative vanishes by
(8), and the second derivative is

\[
\partial_m^2\langle O\rangle|_{m=0}
=\langle O L^2\rangle_0-\langle O\rangle_0\langle L^2\rangle_0.
\tag{19}
\]

In the concrete rectangle coordinate, the common vacuum subtraction
cancels between the two logarithms and gives

\[
\partial_m^2\beta_0
=\frac{R\log N}{T}
\left[
\frac{\langle W_{R,T}L^2\rangle_0}{\langle W_{R,T}\rangle_0}
-\frac{\langle W_{2R,T}L^2\rangle_0}{\langle W_{2R,T}\rangle_0}
\right].
\tag{20}
\]

This determines the numerator in (12) without dropping the complete
four-gluino mass mark.

## 5. Scope of the new supplier

Equations (2)--(7) give a quadratic original-normalized gauge-response
bound and an explicit complex mass disc. Equations (11)--(20) show that
at exact critical mass the gauge-coordinate and soft-mass linear
responses decouple, for the complete original source problem. They also
calculate the first nonlinear coupling correction and its contact marks.

No estimate here bounds `Z_1/Z_0` uniformly, controls the critical source
hierarchy at fixed physical resolution, establishes the nonzero physical
mass slope in (18), or matches it to the scalar coefficient of the full
local interacting output. Thus B08.5, C14 and C16 remain open; this note
requests no score change.

The companion [exact checker](check_mass_even_gauge_calibration.py)
tests the coefficient simplex and all 2,048 even Grassmann slots in each
complete twelve-coordinate algebraic Ginsparg--Wilson fixture, retaining
all four spinor and three adjoint-color rows, including an exact
four-coordinate kernel. The spectator color spinor and the explicit
`Pf(C)` orientation factor remain in every coefficient. It also
independently differentiates an
exactly solvable two-configuration gauge-coordinate branch. These are
finite algebra checks, not replacements for the analytic all-gauge
proof above or a bound on the unrestricted physical mass slope.

Signed: ChatGPT GPT-6 Astra Pro `/root/overlap_audit`.
