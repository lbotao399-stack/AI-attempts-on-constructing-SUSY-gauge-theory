# Complete Wilson link commutators and the exact thermal time-loss price

28 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/ward_mass`. Task: Issue 149, `cliff40-15`, original Wilson–Majorana
B08.3. Scientific input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`.
This note supplies actual kinetic operator inequalities. It does not prove
an integrated Ward numerator sign, a mass root, or new completion credit.

The source is the complete Wilson kinetic convolution and complete source
placement in [the pinned physical response theorem](sources/polynomial_full_current_response.md),
equations (4), (5), and (14)–(15). Its original normalization is

\[
K(U,V)=\prod_{e\ {
\rm spatial}}\exp\left[\beta\left(\frac12\operatorname{tr}_2(U_e^{-1}V_e)-1\right)\right],
\qquad
\lambda_l(\beta)=\frac{2e^{-\beta}I_{l+1}(\beta)}{\beta},
\quad l=0,1,2,\ldots .                                      \tag{1}
\]

The eigenvalue \(\lambda_l\) occurs on all \((l+1)^2\) matrix coefficients
of the representation of dimension \(l+1\). The symbol \(I_n\) denotes
the modified Bessel function defined here by its complete positive series

\[
I_n(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{n+2k}}{k!(n+k)!},\qquad n\ge0.             \tag{2}
\]

The operator \(U_e\) is multiplication by the entire fundamental link
matrix, on the full gauge space tensored with its two auxiliary color
positions. It acts as the identity on the complete canonical fermion
space. All its matrix entries, both directions of its representation
changes, and every other link remain. The complete physical current is
obtained by the original color and spinor contractions; a link multiplier
alone need not preserve the physical gauge constraint.

## 1. All Wilson coefficients, with strict signs

Termwise subtraction in (2) gives

\[
I_n-I_{n+2}=\frac{2(n+1)}\beta I_{n+1}.                    \tag{3}
\]

The elementary integral of the same series is

\[
I_n(\beta)=\frac{(\beta/2)^n}{\sqrt\pi\,\Gamma(n+1/2)}
\int_{-1}^{1}e^{\beta u}(1-u^2)^{n-1/2}\,\mathrm du.
                                                                    \tag{4}
\]

Integrating the derivative of
\(e^{\beta u}(1-u^2)^{n+1/2}\) gives the exact ratio

\[
\frac{I_{n+1}}{I_n}
=\frac{\int_{-1}^{1}u e^{\beta u}(1-u^2)^{n-1/2}\,\mathrm du}
       {\int_{-1}^{1}e^{\beta u}(1-u^2)^{n-1/2}\,\mathrm du}
\in(0,1),\qquad \beta>0.                                 \tag{5}
\]

The ratio is strictly decreasing in \(n\). Indeed, pass in (5) to
\(y=|u|\) with its positive normalized weight
\(2\cosh(\beta y)(1-y^2)^{n-1/2}\,\mathrm dy\) on \((0,1)\).
The numerator is the mean of the strictly increasing function
\(y\tanh(\beta y)\). Increasing \(n\) by one multiplies that weight by
the strictly decreasing positive function \(1-y^2\). The change of its
mean is their strictly negative covariance divided by the positive mean
of \(1-y^2\). The covariance sign follows by averaging

\[
\frac12
\bigl[y\tanh(\beta y)-z\tanh(\beta z)\bigr]
\bigl[(1-y^2)-(1-z^2)\bigr]<0\quad (y\ne z) .             \tag{6}
\]

Thus every adjacent pair of the original kinetic eigenvalues obeys

\[
\lambda_l>\lambda_{l+1}>0.                                \tag{7}
\]

Combining (3) with the decreasing ratios gives, without deleting any
term of (2),

\[
\frac{I_{n+1}}{I_n}>
\sqrt{1+\left(\frac{n+1}\beta\right)^2}-\frac{n+1}\beta,
\]

\[
\frac{I_{n+1}}{I_n}
<\frac1{n/\beta+\sqrt{1+((n+2)/\beta)^2}}
\le\frac\beta{\beta+n}.                                  \tag{8}
\]

For the first inequality, (3) reads
\(1=(I_{n+1}/I_n)[2(n+1)/\beta+I_{n+2}/I_{n+1}]\);
replace the last ratio by its strictly larger predecessor and solve the
resulting quadratic inequality. Substitute the same lower bound with
\(n+1\) in that recurrence to obtain the second line.
Multiplying the second line of (8) over the entire finite chain from
\(1\) to \(l\) yields

\[
\boxed{\quad
\frac{\lambda_l}{\lambda_0}
\le\prod_{n=1}^{l}\frac\beta{\beta+n}
\le\exp\left[-\frac{l(l+1)}{2(\beta+l)}\right].\quad}     \tag{9}
\]

The last inequality uses
\(\log(1+x)\ge x/(1+x)\) and
\(\sum_{n=1}^{l}n/(\beta+n)\ge l(l+1)/(2(\beta+l))\).
The formula includes \(l=0\), where both finite products are one.

## 2. Complete fundamental multiplication and the Dirichlet bound

The full multiplication rule is the unitary Clebsch–Gordan change of
basis of

\[
\mathbf2\otimes\mathbf{(l+1)}
=\mathbf{(l+2)}\mathbin\oplus\mathbf l,                   \tag{10}
\]

with the second summand absent only when \(l=0\). Every magnetic
coefficient in both summands is kept. In the normalized Haar matrix
basis, the complete coefficient for output representation \(l\pm1\)
is the product of the two Clebsch–Gordan coefficients times
\(\sqrt{(l+1)/(l\pm1+1)}\). This accounts for the normalization of both
matrix indices, rather than only the character product.

Each complete upward coefficient map, and each complete downward
coefficient map, is a contraction: multiplication by the full link matrix
is unitary, and the outputs belonging to different input representations
within either of these maps are orthogonal. The two maps are always added.
No finite representation cutoff enters the operator estimate.

On input representation \(l\), the relative commutator multiplies those
complete coefficients by

\[
\frac{\lambda_l-\lambda_{l\pm1}}
     {\sqrt{\lambda_l\lambda_{l\pm1}}}.                   \tag{11}
\]

Their signs are strictly opposite whenever both summands are present.
For the upward summand, (3), (5), and
\((1-r)/\sqrt r\le(1-r)/r\) for \(0<r<1\) give

\[
0<\frac{\lambda_l-\lambda_{l+1}}
        {\sqrt{\lambda_l\lambda_{l+1}}}
\le\frac{\lambda_l}{\lambda_{l+1}}-1
=\frac{2(l+2)}\beta+\frac{I_{l+3}}{I_{l+2}}-1
<\frac{2(l+2)}\beta.                                    \tag{12}
\]

The downward summand has the same absolute bound with \(l+1\) in place
of \(l+2\). The source's positive link Casimir has eigenvalue
\(l(l+2)/4\), so its \(\sqrt{1+4\,\mathrm{Casimir}_e}+1\) has
eigenvalue \(l+2\). Adding both complete coefficient maps gives

\[
\boxed{
\left\|K^{-1/2}[U_e,K]K^{-1/2}\psi\right\|
\le\frac4\beta
\left\|\bigl(\sqrt{1+4\,\mathrm{Casimir}_e}+1\bigr)\psi\right\| .
}                                                               \tag{13}
\]

Initially (13) is an identity and inequality on the full polynomial
core, containing arbitrary finite link polynomials with every fermionic
state and both auxiliary color positions. Closure gives the displayed
graph-domain inequality. All other link factors cancel from its left
side. The same inequality holds with \(U_e^{-1}\) in place of \(U_e\).
It does not replace the Casimir moment in a current-bearing thermal word
by its vacuum moment.

## 3. A bounded quarter-power sandwich

For \(\beta\ge4\), equation (9) implies

\[
\sup_{l\ge0}(l+2)\sqrt{\frac{\lambda_l}{\lambda_0}}
\le3\sqrt\beta.                                          \tag{14}
\]

Here are the constants. If \(l\le\beta\), the left side for that label
is at most

\[
(l+2)e^{-l^2/(8\beta)}
\le2\sqrt\beta+2\le3\sqrt\beta.
\]

The maximum of \(x e^{-x^2/(8\beta)}\) for \(x\ge0\) is
\(2\sqrt\beta e^{-1/2}\), which is no larger than the first term used
above. If \(l\ge\beta\), it is at most

\[
(l+2)e^{-(l+1)/8}\le8e^{-7/8}<4\le2\sqrt\beta.
\]

For the strict numeric inequality,
\(e^{7/8}\ge1+7/8+(7/8)^2/2=289/128>2\).

The coefficient of the quarter-power sandwich on adjacent labels is
the coefficient (11) multiplied by
\((\lambda_l\lambda_{l\pm1})^{1/4}\). Using the smaller adjacent
label in (12) and (14) bounds its absolute value by
\(6\sqrt{\lambda_0}/\sqrt\beta\). Both complete maps in (10) therefore
give, for one link, \(12\sqrt{\lambda_0}/\sqrt\beta\). The remaining
kinetic link factors occur to power \(1/2\). Consequently the original
entire convolution satisfies

\[
\boxed{
\left\|K^{-1/4}[U_e,K]K^{-1/4}\right\|
\le\frac{12}{\sqrt\beta}\,\|K\|^{1/2},\qquad\beta\ge4 .
}                                                               \tag{15}
\]

This is a bounded extension of the full polynomial-core expression.
It also holds for \(U_e^{-1}\). The factor \(\|K\|^{1/2}\) keeps the
original kinetic normalization; it has not been replaced by one.
Equation (15) concerns powers of the entire kinetic convolution K.
Powers of \(M_gKM_g\) do not commute with \(M_g\), so the statement
does not silently replace them by powers of K inside a physical trace.

## 4. Why the same sandwich with half powers is not bounded

This paragraph evaluates vectors of the full one-link operator and does
not change the physical model. Write a fundamental link as
\(\left(\begin{smallmatrix}a&b\\-\overline b&\overline a\end{smallmatrix}\right)\).
The full Haar identity \(\int|a|^{2l}=1/(l+1)\) normalizes the vector
\(\sqrt{l+1}\,a^l\) in the first auxiliary color position.
After multiplication by \(U^{-1}\), the total squared weight in output
representation \(l-1\) is \(l/(l+1)\), and the total weight in
representation \(l+1\) is \(1/(l+1)\). For the first, the only possible
lower matrix coefficient has overlap

\[
\sqrt{l(l+1)}\int|a|^{2l}=\sqrt{\frac l{l+1}}.
\]

The second auxiliary color entry cannot have a lower representation
because one of its magnetic weights has absolute value \((l+1)/2\).
Unitarity gives the remaining upper weight. Thus the exact relative
quadratic-form value of \(UKU^{-1}-K\) on this vector is

\[
\frac{l\lambda_{l-1}+\lambda_{l+1}}{(l+1)\lambda_l}-1
=\frac{2l}\beta+\frac{I_{l+2}}{I_{l+1}}-1.                \tag{16}
\]

At \(l=0\) it is strictly negative; as \(l\) tends to infinity it is
unbounded above. For the commutator in (13) itself, multiplying the same
vector by U has its entire output in representation \(l+1\): its common
right magnetic weight is \((l+1)/2\). Its norm remains one. The squared
norm after applying the half-power commutator is therefore exactly

\[
\frac{\lambda_l}{\lambda_{l+1}}
+\frac{\lambda_{l+1}}{\lambda_l}-2
>\frac{2(l+2)}\beta-2,
\]

which is unbounded. Thus (13) cannot be replaced by a uniformly bounded
operator estimate. This defeats the proposed
uniform kinetic relative bound, while leaving the actual current-weighted
physical estimate as a separate question. Gauss-invariant source
contractions are not replaced by these kinematic test vectors.

## 5. Exact time-loss control by the original complete readout

Use the original positive four-spinor readout \(c_2(t)\) from
[the strict physical Wronskian theorem](sources/strict_physical_wronskian.md),
section 1, with both
thermal images, spatial sink sum, and original point probe. Its complete
physical spectral expansion has nonnegative coefficients multiplying
\(\cosh[(N/2-t)E]\), for all transition energies \(E\ge0\); zero
energies are included. The original centered difference is
\(\partial_0^c c_2(t)=[c_2(t+1)-c_2(t-1)]/2\le0\).

For \(t=N/3\), \(N\ge36\), and \(0\le\varepsilon\le1\),

\[
\boxed{
c_2(t+\varepsilon)\le c_2(t),\qquad
c_2(t-\varepsilon)\le c_2(t)-2\varepsilon\partial_0^c c_2(t).
}                                                               \tag{17}
\]

Fractional time here means the exact positive transfer functional
calculus; integer-time source data are unchanged. To verify the outward
shift for one term, set \(h=N/2-t\). The identity

\[
\cosh[(h+1)E]-\cosh(hE)
=(\cosh E-1)\cosh(hE)+\sinh E\sinh(hE)
\le2\sinh E\sinh(hE)                                    \tag{18}
\]

uses only \(h\ge1/2\) and
\((\cosh E-1)/\sinh E=\tanh(E/2)\le\tanh(hE)\);
the \(E=0\) case is equality. Convexity between shifts zero and one
then gives the factor \(\varepsilon\) in (17). Summing every nonnegative
original coefficient proves it. The inward shift decreases each complete
cosh pair because the stated physical time has \(h\ge6\).

Thus a half-step loss has the exact price
\(c_2(t-1/2)\le c_2(t)-\partial_0^c c_2(t)\), with no independent
lower bound for the signal. Positivity or log-convexity alone does not
bound this by a constant times \(c_2(t)\): the ratio of a complete cosh
pair at an outward shift \(\varepsilon>0\) is at least
\(e^{\varepsilon E}/2\), which is unbounded over positive energies.
This last observation limits that abstract inference; it is not a
counterexample to an additional estimate for the original current.

## 6. Remaining original physical inequality

The canonical electric-link calculation retains a quadratic link
commutator remainder. Since every full normalized source row commutes
entrywise with the auxiliary link matrix, its exact product rule is

\[
\begin{aligned}
&[U,T]U^{-1}\widehat\lambda T
 +T\widehat\lambda[U,T]U^{-1}\\
&\qquad=[U,T\widehat\lambda T]U^{-1}
       +[U,T]\widehat\lambda[U^{-1},T].                    \tag{19}
\end{aligned}
\]

Here \(\widehat\lambda=F_\kappa^{-1/2}F_\kappa[\lambda]F_\kappa^{-1/2}\)
is the complete original source operator, with its open spinor index;
no separately mapped coincident product replaces it. Equation (19) is
credited to the parallel parent/acceptance calculation. This note proves
(13), (15), and (17) as potential suppliers for its remainder.
The original four-leaf source placement is
[the full physical current theorem](sources/full_physical_chi_faithfulness.md),
section 2, equations (3)–(4).

To orient the actual numerator one still needs the resulting contracted
remainder in the same complete physical thermal/current form as

\[
\frac P{Z_N^2}
=(\partial_0^c c_1)\tau_1-(\partial_0^c c_2)\tau_2.
\]

Neither (13) nor (15) supplies that relative mixed-source estimate by
itself. The full Casimir moments and the noncommuting density padding
must be retained. Equation (17) prices time displacement using actual
source data; it does not bound a remainder by the strict Wronskian or
the original mass determinant. All three original B08.3 leaves remain
unproved by this packet.
