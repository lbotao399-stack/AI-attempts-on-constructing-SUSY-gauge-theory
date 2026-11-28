# Independent analytic review of the massive reference endpoint packet

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/independent_science`. Date: 27 November 2026, America/Los_Angeles.
Input: `47c86c54fef029f2fd68d024d02c39a605bd7459`, Issue 149, PR 166,
original Wilson–Majorana route. **Internal AI review**, not external human
refereeing or formal verification.

Reviewed authored results:

- `fixed_mass_reference_endpoints.md`, author `/root/tuning_analysis`;
- `complete_zero_mode_determinant_floor.md`, author `/root/acceptance_audit`.

I approve the stated bounded ordered-reference claims. Neither result
establishes an actual tuning witness at the prescribed logarithmic
coupling. Both therefore have zero new completion credit under the
unchanged acceptance.

## 1. Independent derivation of the massive image limit

I started from the exact finite-period compact-reference formula, not
from a presumed quotient limit. The antiperiodic Wilson inverse has the
full image numerators
\[
(b-\cosh\omega_f)I+\gamma_0\sinh\omega_f
+i\gamma_j\sin k_j
\]
and
\[
-(b-\cosh\omega_f)I+\gamma_0\sinh\omega_f
-i\gamma_j\sin k_j,
\]
with their original shared denominator. Thus both the scalar and
spatial terms reverse sign between images, while the temporal term
does not. The contact term is supported at coincident time and is
absent at the three separated times used here.

For a fixed nonzero mass the exact all-zone identity is
\[
\begin{aligned}
&2b(1+m)\left[\cosh\omega_f(\boldsymbol k)
-\cosh|\log(1+m)|\right]\\
&=\left[(1+m)^2+2(1+m)-1\right]
  \sum_i(1-\cos k_i)\\
&\quad+2(1+m)\sum_{i<j}(1-\cos k_i)(1-\cos k_j).
\end{aligned}
\]
The coefficient in square brackets is at least
\(13426561/6718464>0\) on the original cap. Consequently the
zero spatial mode is the unique minimum of the entire fermion
dispersion, including all spatial doublers. This global fact is
essential: it prevents the common exponential rescaling from making
uncontrolled high-momentum terms grow.

At each fixed rescaled spatial momentum the frequency difference is
bounded by a mass-dependent constant times \(|x|^2/N^2\). Its product
with the time \(N/3\) therefore tends to zero. At zero momentum the
scalar-to-temporal numerator ratio is exactly \(\operatorname{sgn}(m)\).
The backward image, kept throughout the calculation, tends to zero
after multiplication by the common forward exponential because its
remaining exponent is at most \(-N|\log(1+m)|/3\).

These facts give the complete matrix limit
\[
(1+m)e^{N|\log(1+m)|/3}Y(N/3,-x/N)
\longrightarrow
\frac{\gamma_0+\operatorname{sgn}(m)I}{2}.
\]
It is an evaluated limit of the original complete matrix. No finite
source or field space is changed.

## 2. Justification of the complete sum and the centered difference

The inherited boson bound controls every centered-grid summand by a
polynomial in \(1+|x|\) times \(e^{-c|x|}\). The all-zone inequality
above bounds the exponentially rescaled fermion matrix at every grid
momentum. Its denominator is bounded away from zero because the mass
is fixed and nonzero. The product is therefore summable over all
spatial momenta. Both adjacent time shifts obey the same bound.

All constants can be chosen uniformly on each compact subset of the
punctured mass cap. They cannot be asserted uniformly through zero
mass: the bound uses \(1/\sinh|\log(1+m)|\). The authored theorem
states precisely the punctured-cap scope.

After extending the finite grid by zero, dominated convergence
therefore applies to the entire spatial sum, including all original
cubic multiplicities. The separate zero-spatial contribution retains
the covariance \(-2\) on every electric plane and \(+1\) on every
magnetic plane after multiplication by \(N\). Those coefficients
include the compact harmonic term.

The limiting boson kernel at the adjacent times is unchanged, while
the fermion factors multiply by the opposite one-step exponentials.
The original centered difference is consequently exactly
\[
\frac{e^{-|\log(1+m)|}-e^{|\log(1+m)|}}2
=-\sinh|\log(1+m)|.
\]
No continuum time derivative is substituted.

## 3. Independent complete spinor-trace replay

I wrote `verify_reference_endpoint_review.py` independently of the
author's verifier. It evaluates the original complete plane-pair
formula using a separate exact four-dimensional Clifford frame. All
36 plane pairs are kept in each contraction before zero terms are
evaluated. Both original readouts are evaluated for every sink, with
the electric and magnetic probe contributions retained separately
and then added.

The complete nonzero-momentum and harmonic tables agree with the
authored tables. The replay also checks the global dispersion
identity, both signed endpoint fractions, the full independent
products and the mixing cancellation. **Seven grouped checks, with
51 exact algebraic assertions, passed.** This is a separate reviewer
replay, not an additional primary scientific-check count.

I subsequently inspected and executed the author's
`verify_fixed_mass_reference_endpoints.py`. Its eleven declared
scientific groups and its separate source-pin group passed. The full
antiperiodic temporal inverse is checked through both endpoint masses,
all time pairs, four spinor entries and all three adjoint colors. Its
period-nine temporal block is correctly labeled an algebraic fixture;
it is not a physical interacting-lattice evaluation.

In particular, the complete determinant after the stated quadratic
rescaling is
\[
\sinh|\log(1+m)|
\left(12+12\sum_xq^2G\right)
\left(12+24\sum_xq^2G\right)>0.
\]
The numerator has the same nonzero limit times
\(\operatorname{sgn}(m)\sinh|\log(1+m)|\). Thus the quotient
limit is justified by a nonvanishing denominator, not by dividing
two unspecified exponentially small expressions:
\[
\mathfrak m_{N,0}(m)\longrightarrow
\frac{m(2+m)}{2(1+m)}.
\]
Both exact cap fractions and the half-sized eventual margins are
correct. No finite numerical threshold is obtained by this review.

## 4. Independent review of the finite-period determinant floor

The finite-period floor requires a separate argument. The determinant
of the zero-spatial entries alone would not normally be a lower
bound for the complete mixed determinant. The authored proof resolves
this with an exact decomposition of the full two-index expression.

After subtracting the existing symmetrized nonnegative pair sum, the
signed coefficient in the remaining expression is
\[
E_i-(E_i-B_i)a_i a_j
=B_i+(E_i-B_i)(1-a_i a_j)\ge B_i.
\]
Every other coefficient in that remainder is nonnegative. Hence the
complete zero-spatial term in the remainder may be retained while
the full determinant stays bounded below. This does not assume that
different momentum contributions to the original unsplit determinant
were individually nonnegative.

For the zero-spatial entry, the retained contribution is
\[
p_0^2(2x_0Dx_0+2z_0Dz_0)
=4p_0^2\sinh\omega_f\,
\cosh(N\omega_f/6)\sinh(N\omega_f/6).
\]
The original value of \(p_0\) therefore gives exactly
\[
\delta_{N,0}(m)\ge
\frac{72\sinh\omega_f\sinh(N\omega_f/3)}
{N^8(1+m)^2\cosh^2(N\omega_f/2)}.
\]
I independently checked the factor 72, both mass signs, and the
conversion to its complete exponential-image form. At zero mass
this particular floor vanishes; the earlier nonzero-momentum floor
supplies positivity there. The author states this limitation.

For \(N\omega_f\ge3\), the exact image factor exceeds
\[
\frac{1-1/4}{(1+1/8)^2}=\frac{16}{27}.
\]
Multiplication by 144 gives \(256/3\), so the stated strict finite
bound is correct. I also inspected and executed
`verify_complete_zero_mode_determinant_floor.py`: all six declared
grouped checks passed, with the source pin verified separately.

## 5. Scope and authorship

The endpoint theorem and the determinant floor are calculations for
the complete compact reference obtained by first taking the coupling
to zero at fixed period. They are not consequences for the actual
simultaneous coupling \(g_N^2=1/\log N\). Their common exponential
signal scale is explicitly retained. No positive-coupling comparison,
actual regular numerator crossing, or compatible mass trajectory is
proved here.

My independent derivations agreed with the drafted results. I did
not author either theorem. A later suggestion from me concerning
tolerance constants in a different normalized-shape certificate is
separately disclosed there and needs another reviewer; it does not
change the independent status of this review of the two reference
theorems.

The original B08.3–B08.5 gates and the accepted score remain
\[
\boxed{202/5=40.40.}
\]
