# Complete adjoint bilinear transport and centered Wilson score

28 November 2026 UTC. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, /root/ward_mass. Original Wilson–Majorana B08.3,
Issue 149, task cliff40-15, PR 166. Immutable upstream input:
a539cdbd386742764ec36ba1e963eb8bededdca7.

This additive calculation preserves the earlier frozen proof. The
coordinator proposed controlling the absolute adjoint difference as a
bilinear form and centering the one-bond kinetic score. This note
derives those complete bounds and the exact centering of the entire
previous electric remainder. The new quantitative source theorem is
authored separately by /root/integrated_tuning; the complete inverse-form
interpolation is jointly authored by /root and /root/acceptance_audit.
Their explicit bounds are used, rather than an open source-energy premise.

All gauge links, canonical occupations, original spinor outputs,
coherent orders and thermal images remain. No field, source or
representation projection is introduced. The resulting transport and
score forms vanish on the actual current along the original running
family. The full electric mixed-source comparison remains distinct.

## 1. A now unconditional current-bearing kinetic logarithm

Use the original kinetic-centered transfer and its completely transformed
current. The exact complete two-step columns are

\[
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2},\qquad
T=K^{1/2}vF_m^{\rm can}K^{1/2},
\qquad t=N/3.
\tag{1}
\]

The index \(a\) is the original four-output spinor index. The original
domain here is \(3\mid N\), \(N\ge36\), \(\beta\ge1\) and
\(|m|\le1/2592\). All norms and physical traces retain their original
normalization, including

\[
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2
=N^3Z_Nc_2(t).
\tag{2}
\]

The separately authored quantitative physical source theorem and the
complete inverse-form interpolation give, with every mark retained,

\[
\begin{aligned}
\sum_a\|T_{\chi_a}\|_2^2
&\ge e^{-2000N^3}\beta^{-64N^3},\\
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2
&\le e^{200N^3},\qquad
\|T\|_{\rm kin}\le e^{40N^3},\\
\frac{\displaystyle\sum_a\left\|
\left[-\log\frac{T}{\|T\|_{\rm kin}}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}
&\le\frac{16}{5}N^3(2240+64\log\beta).
\end{aligned}
\tag{3}
\]

The last bound actually holds for the sum of the left and right energy
moments. Its displayed left moment is sufficient. The inverse form is
the complete closed Hilbert–Schmidt extension established by that
source theorem. The norm in (3) is the full kinematic operator norm.
Its invariance under the complete polar unitary does not assert its
equality to the physical top eigenvalue.

The already frozen local Haar theorem, applied to the identical columns
in (1), now yields

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left[-\log\frac{K_e}{\lambda_0}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\quad\le
\log\frac{54\pi\sqrt e}{25}
+\frac{6\pi}{1+m}
+\frac32\log(1+4\beta)
+\frac{16}{15}(2240+64\log\beta)\\
&\quad\le
\boxed{2414+\frac{2093}{30}\log\beta}.
\end{aligned}
\tag{4}
\]

Here \(e\) in \(K_e\) is an original spatial bond; the exponential
constant in \(\sqrt e\) retains its ordinary meaning. The eigenvalue
\(\lambda_0=2e^{-\beta}I_1(\beta)/\beta\) is the original constant-mode
one-link Wilson eigenvalue. The factor \(1/(3N^3)\) in obtaining (4)
comes from the spatial translation and proper cubic invariance of
the full four-row current density, as proved in the frozen theorem.

For clarity, every numerical weakening in (4) is explicit:

\[
\begin{aligned}
\frac{6\pi}{1+m}
&\le\frac{15552\pi}{2591}<19,\\
\log\frac{54\pi\sqrt e}{25}
+\frac32\log(1+4\beta)
&\le\log\frac{54\pi\sqrt e\,5^{3/2}}{25}
+\frac32\log\beta
<5+\frac32\log\beta,\\
5+19+\frac{16}{15}\,2240&=\frac{7240}{3}<2414,\\
\frac32+\frac{16}{15}\,64&=\frac{2093}{30}.
\end{aligned}
\tag{5}
\]

One elementary certificate for the constants is
\(22/7-\pi=\int_0^1 x^4(1-x)^4/(1+x^2)\,dx>0\),
\(8/3<e<3\), \(\sqrt3<7/4\), and \(\sqrt5<9/4\).
These imply
\[
\frac{54\pi\sqrt e\,5^{3/2}}{25}
<\frac{2673}{20}
<\left(\frac83\right)^5<e^5.
\]

Equation (4) closes the former open energy condition for this complete
current. In particular the earlier fundamental squared-error bound is
now the explicit unconditional inequality

\[
\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|\left(K^{-1/2}U_eK^{1/2}-U_e\right)
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_2\right]\right\|_2^2}
{2N^3Z_Nc_2(t)}\\
&\qquad\le
\frac{12070+\frac{2093}{6}\log\beta}{\beta}
+\frac4{\beta^2}.
\end{aligned}
\tag{6}
\]

The opposite orientation and both half-conjugation directions have
the same right side by the four complete products in the frozen proof.

## 2. The complete adjoint absolute form needs only one logarithm

For the coefficient calculation only, use the inherited representation
label \(n\ge0\) and write
\(h_n=-\log(\lambda_n/\lambda_0)\). This is the eigenvalue of the
existing nonnegative operator \(-\log(K_e/\lambda_0)\), not a new
physical observable. The full Wilson tail gives

\[
h_n\ge\frac{n(n+1)}{2(\beta+n)}
\ge\frac{n^2}{2(\beta+n)},\qquad
n\le h_n+\sqrt{h_n^2+2\beta h_n}
\le2h_n+\sqrt{2\beta h_n}.
\tag{7}
\]

Multiplication by the complete adjoint link has all the allowed
coupling labels \(n+2,n,n-2\). At \(n=0\) only the allowed label \(2\)
occurs; at \(n=1\) both \(3\) and \(1\) occur; at every \(n\ge2\) all
three occur. Their full dimensions, including the untouched magnetic
label, add to \(3(n+1)^2\). No magnetic quantum number is removed.

For the outward branch the exact recurrence implies

\[
\begin{aligned}
\frac{\lambda_n}{\lambda_{n+2}}
&\le
\left[1+\frac{2(n+2)}{\beta}\right]
\left[1+\frac{2(n+3)}{\beta}\right]
\le\left[1+\frac{2(n+3)}{\beta}\right]^2,\\
\left|\sqrt{\frac{\lambda_n}{\lambda_{n+2}}}-1\right|
&\le\frac{2(n+3)}{\beta}
\le
2\sqrt{\frac{2h_n}{\beta}}+\frac{4h_n}{\beta}+\frac6\beta.
\end{aligned}
\tag{8}
\]

The inward branch uses smaller recurrence indices. The middle branch
has zero difference. Replacing a positive ratio by its reciprocal
cannot enlarge the larger of the two absolute square-root differences.
Thus (8) bounds every allowed branch and both half-conjugation
directions.

Centrality of the convolution gives the exact commutation
\([K,\operatorname{Ad}(U_e)^\dagger K\operatorname{Ad}(U_e)]=0\).
On the complete finite-polynomial core, the positive square of the
entire error is consequently

\[
\begin{aligned}
&\left(K^{-1/2}\operatorname{Ad}(U_e)K^{1/2}
-\operatorname{Ad}(U_e)\right)^\dagger
\left(K^{-1/2}\operatorname{Ad}(U_e)K^{1/2}
-\operatorname{Ad}(U_e)\right)\\
&\quad=
\left[
\left(K\bigl(\operatorname{Ad}(U_e)^\dagger
K\operatorname{Ad}(U_e)\bigr)^{-1}\right)^{1/2}-I
\right]^2 .
\end{aligned}
\tag{9}
\]

This is the complete joint spectral product, so no triangle factor
from adding its channels is present. Each absolute value in the next
display means the positive square root of that entire adjoint product.
Functional calculus in all channels and (8) give

\[
\boxed{\begin{aligned}
&\left|K^{-1/2}\operatorname{Ad}(U_e)K^{1/2}
-\operatorname{Ad}(U_e)\right|\\
&\quad\le
2\sqrt{\frac2\beta}
\left[-\log\frac{K_e}{\lambda_0}\right]^{1/2}\otimes I_3
+\frac4\beta
\left[-\log\frac{K_e}{\lambda_0}\right]\otimes I_3
+\frac6\beta I.
\end{aligned}}
\tag{10}
\]

The same bound holds for the absolute value of its full adjoint,
for the inverse link orientation, and for the reversed half powers.
The adjoint of any one of these four errors is another member of
this same family. Closure extends all inequalities to the entire
logarithmic form domain. Squaring (10) would require an additional
moment; no squared-error estimate is inferred from (10).

Apply (10) to every complete column (1) tensored with \(I_3\).
Its squared norm is exactly three times the original squared norm.
Cauchy for the square root of the logarithm and then (4) prove

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a
\left\|
\left|K^{-1/2}\operatorname{Ad}(U_e)K^{1/2}
-\operatorname{Ad}(U_e)\right|^{1/2}
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_3\right]
\right\|_2^2}
{3N^3Z_Nc_2(t)}\\
&\quad\le
2\sqrt{\frac2\beta
\left(2414+\frac{2093}{30}\log\beta\right)}
+\frac4\beta\left(2414+\frac{2093}{30}\log\beta\right)
+\frac6\beta.
\end{aligned}}
\tag{11}
\]

The identical estimate holds with the absolute value of the full
adjoint error. It retains the whole positive original source density;
it is not an expectation in a vacuum state or a chosen representation.

Polar decomposition and Hilbert–Schmidt Cauchy bound a bilinear error
between two complete columns by the geometric mean of the corresponding
absolute-adjoint form on the left column and absolute form on the right
column. Thus (11) also bounds its normalized bilinear pairing between
the complete current and any fixed full-spinor unitary transform of
that current. In particular both original full-spinor readout matrices,
\(I\) and \(\gamma_0\), are covered. No spinor eigenspace is selected.
More general ordered source terms require the two actual columns in
that placement; they are not automatically the columns (1).

## 3. Original unitary link multiplications retain the energy control

The same exact complete coupling calculation proves

\[
\begin{aligned}
U_e^\dagger\left[-\log\frac{K_e}{\lambda_0}\right]U_e
&\le
\left(1+\frac4\beta\right)
\left[-\log\frac{K_e}{\lambda_0}\right]\otimes I_2\\
&\quad+
2\sqrt{\frac2\beta}
\left[-\log\frac{K_e}{\lambda_0}\right]^{1/2}\otimes I_2
+\frac4\beta I,\\
\operatorname{Ad}(U_e)^\dagger
\left[-\log\frac{K_e}{\lambda_0}\right]\operatorname{Ad}(U_e)
&\le
\left(1+\frac8\beta\right)
\left[-\log\frac{K_e}{\lambda_0}\right]\otimes I_3\\
&\quad+
4\sqrt{\frac2\beta}
\left[-\log\frac{K_e}{\lambda_0}\right]^{1/2}\otimes I_3
+\frac{12}\beta I .
\end{aligned}
\tag{12}
\]

For the fundamental outward branch, subtract \(h_n\) and use
\(\log(\lambda_n/\lambda_{n+1})
\le2(n+2)/\beta\), followed by (7).
For the adjoint outward branch, use the sum of the two recurrence
logarithms, at most \(4(n+3)/\beta\). Inward branches have a smaller
logarithm; the same bounds hold for inverse orientations.

Consequently a unitary link multiplying either entire current column
does not introduce an uncontrolled shifted kinetic-energy expectation.
Taking its expectation in (12), and using (4), gives respectively
the explicit upper bounds

\[
\begin{aligned}
&\left(1+\frac4\beta\right)
\left(2414+\frac{2093}{30}\log\beta\right)
+2\sqrt{\frac2\beta
\left(2414+\frac{2093}{30}\log\beta\right)}+\frac4\beta,\\
&\left(1+\frac8\beta\right)
\left(2414+\frac{2093}{30}\log\beta\right)
+4\sqrt{\frac2\beta
\left(2414+\frac{2093}{30}\log\beta\right)}+\frac{12}\beta.
\end{aligned}
\tag{13}
\]

An original spatial clover leaf has four distinct links. For its
ordinary un-conjugated unitary multiplication, every other link factor
commutes with the one-link logarithm. The first bound in (12) therefore
controls the energy at any of its four affected links, with the same
constant, by unitary conjugation of that operator inequality.
The complete clover's eight oriented coefficients have absolute sum
one; the triangle inequality in the positive energy form gives the
same first bound in (13) for multiplication by that full clover.
The denominator remains the original \(N^3Z_Nc_2(t)\) throughout
that estimate. The ordinary source norm is not increased, and can
decrease; no bound for an expectation normalized by the new,
clover-multiplied source norm is inferred.

These statements concern the indicated bare multipliers in the
kinetic presentation. They do not identify them with the polar-unitary
transforms of arbitrary original composite insertions. In particular,
the half-conjugation of a whole four-link product is not bounded here
by treating its separate half-conjugated factors as unitary.

## 4. Complete centered one-bond Wilson score

The original one-link logarithmic kernel derivative is diagonal on
every complete representation. Its centered eigenvalue is exactly

\[
\begin{aligned}
\partial_\beta\log\frac{\lambda_n}{\lambda_0}
&=\frac n\beta+\frac{I_{n+2}(\beta)}{I_{n+1}(\beta)}
-\frac{I_2(\beta)}{I_1(\beta)},\\
\partial_\beta\log\lambda_0
&=\frac{I_2(\beta)}{I_1(\beta)}-1.
\end{aligned}
\tag{14}
\]

Each adjacent ratio \(I_{j+1}/I_j\) is the expectation of the integration
variable in the full positive Bessel integral. Its beta derivative is
the strictly positive variance. The product
\(I_{n+1}/I_1=\prod_{j=1}^n I_{j+1}/I_j\) therefore proves that the
first line of (14) is nonnegative, and it is zero at \(n=0\).

The complete recurrence and monotonicity in the representation label
also give

\[
\begin{aligned}
\frac{I_2}{I_1}
&\ge\sqrt{1+\frac4{\beta^2}}-\frac2\beta
\ge1-\frac2\beta,\\
\frac{I_{n+2}}{I_{n+1}}
&\le\sqrt{1+\frac{(n+1)^2}{\beta^2}}-\frac{n+1}{\beta}.
\end{aligned}
\tag{15}
\]

For \(n\ge1\), substitution into (14) and (7) yields

\[
\begin{aligned}
0\le\partial_\beta\log\frac{\lambda_n}{\lambda_0}
&\le
\sqrt{1+\frac{(n+1)^2}{\beta^2}}-1+\frac1\beta\\
&\le\frac{(n+1)^2}{\beta(\beta+n+1)}+\frac1\beta\\
&\le\frac{2n(n+1)}{\beta(\beta+n)}+\frac1\beta
\le\frac{4h_n+1}{\beta}.
\end{aligned}
\tag{16}
\]

The third inequality has positive numerator
\((n-1)\beta+n(n+1)\) after the common positive factors are cancelled.
The separate \(n=0\) equality proves the same final bound there.
Thus the complete positive form inequality is

\[
\boxed{
0\le
K^{-1}\partial_\beta^{(e)}K
-(\partial_\beta\log\lambda_0)I
\le\frac4\beta\left[-\log\frac{K_e}{\lambda_0}\right]
+\frac1\beta I .
}
\tag{17}
\]

Here \(\partial_\beta^{(e)}\) differentiates only the original factor
\(K_e\) at fixed source and fixed other factors, exactly as in the
frozen full-color calculation. The inverse expression in (17) is
its commuting spectral form on the entire polynomial core and its
closed positive extension. It is not an inverse physical transfer.
No derivative of a moving polar unitary is taken.

Equations (4) and (17) give the actual normalized score form

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left[K^{-1}\partial_\beta^{(e)}K
-(\partial_\beta\log\lambda_0)I\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}
{N^3Z_Nc_2(t)}\\
&\qquad\le
\frac{9657+\frac{4186}{15}\log\beta}{\beta}.
\end{aligned}}
\tag{18}
\]

Since \(0<I_2/I_1<1\), equation (15) additionally proves

\[
-\frac2\beta\le\partial_\beta\log\lambda_0<0,
\qquad
\left|\frac1\beta+\partial_\beta\log\lambda_0\right|
\le\frac1\beta.
\tag{19}
\]

The uncentered score has the absolute form bound
\[
\left|K^{-1}\partial_\beta^{(e)}K\right|
\le\frac4\beta\left[-\log\frac{K_e}{\lambda_0}\right]
+\frac2\beta I,
\]
because the absolute value of a nonnegative number plus a nonpositive
number is at most their larger absolute value. Its corresponding
actual current expectation is at most
\([9658+(4186/15)\log\beta]/\beta\).

## 5. Exact centering of the entire previous electric remainder

This identity is written in the original potential-centered hopping
presentation, as in the separately frozen full-color theorem:
\[
M_g=(vF_\kappa)^{1/2},\qquad
T=(2\kappa)^{-6N^3}M_gKM_g.
\]
The bare score expectations in (17)–(18) use the kinetic presentation.
They cannot be inserted unchanged into the potential-centered expression
below. Doing so requires the full polar-unitary transformation of the
coefficient operator, every source and every adjacent factor, as well
as the complete source comparison and operator ordering described in
section 6.
Every source is the original complete coherent source. For each site
and direction the outgoing bond is \(e=(x,i)\) and the incoming bond
is \(b=(x-e_i,i)\). Inserting
\[
\partial_\beta^{(e)}K
=(\partial_\beta\log\lambda_0)K+
\left[\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)K\right]
\]
into all four score terms of that complete theorem gives the exact
value of its original quadratic remainder:

\[
\begin{aligned}
{}-&\left(\frac1\beta+\partial_\beta\log\lambda_0\right)T_{\chi^E}\\
{}+&\frac{(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j}\gamma_0\gamma_i
[L_e^j+R_b^j,vF_\kappa[\lambda^j(x)]]KM_g\\
{}-&\frac{(2\kappa)^{-12N^3}}{\beta}M_g
\sum_{x,i,j}\gamma_0\gamma_i\Bigl[
\left(\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)K\right)
vF_\kappa[\lambda^j(x)]L_e^jK\\
&\hspace{23mm}
+L_e^jK vF_\kappa[\lambda^j(x)]
\left(\partial_\beta^{(e)}K-(\partial_\beta\log\lambda_0)K\right)\\
&\hspace{23mm}
+\left(\partial_\beta^{(b)}K-(\partial_\beta\log\lambda_0)K\right)
vF_\kappa[\lambda^j(x)]R_b^jK\\
&\hspace{23mm}
+R_b^jK vF_\kappa[\lambda^j(x)]
\left(\partial_\beta^{(b)}K-(\partial_\beta\log\lambda_0)K\right)
\Bigr]M_g\\
{}+&\frac{2(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j,k,\ell}\gamma_0\gamma_i\epsilon_{k\ell j}
\Bigl(
[L_e^k,vF_\kappa[\lambda^j(x)]]L_e^\ell
-[R_b^k,vF_\kappa[\lambda^j(x)]]R_b^\ell
\Bigr)KM_g .
\end{aligned}
\tag{20}
\]

The four removed constant-score terms add to
\(-(\partial_\beta\log\lambda_0)T_{\chi^E}\) exactly, because their
full sum is the original anticommutator
\(\{L_e^j+R_b^j,vF_\kappa[\lambda^j(x)]\}\) between the two original
convolutions. Equation (19) bounds the total first coefficient in
(20) by \(1/\beta\); it does not discard the other lines.

The score and Haar derivative commute, but neither commutes with the
full source coefficient. For example, after removing only the two
commuting surrounding convolutions, the outgoing centered pair obeys
the exact product identity

\[
\begin{aligned}
&\left(K^{-1}\partial_\beta^{(e)}K-\partial_\beta\log\lambda_0\right)
vF_\kappa[\lambda^j(x)]L_e^j\\
&\quad+L_e^jvF_\kappa[\lambda^j(x)]
\left(K^{-1}\partial_\beta^{(e)}K-\partial_\beta\log\lambda_0\right)\\
&=\frac12\left\{
K^{-1}\partial_\beta^{(e)}K-\partial_\beta\log\lambda_0,\,
\{L_e^j,vF_\kappa[\lambda^j(x)]\}
\right\}\\
&\quad-\frac12\left[
K^{-1}\partial_\beta^{(e)}K-\partial_\beta\log\lambda_0,\,
[L_e^j,vF_\kappa[\lambda^j(x)]]
\right].
\end{aligned}
\tag{21}
\]

The incoming pair has the identical identity with its original
right derivative and incoming bond. This is an equality of the
whole ordered operators. The complete differentiated coefficient
retains the spatial gauge force, canonical density derivative, every
creation/annihilation order and all its cubic terms.

## 6. The controlled forms and the remaining complete-source comparison

The right sides of (6), (11), and (18) tend to zero after the exact
substitution \(\beta=4\log N/K_0\), for every fixed positive \(K_0\),
once \(\beta\ge1\). They are uniform on the entire original signed
mass cap. These are proved actual-current bounds, with no unproved
source-energy condition remaining in them.

The full mixed electric comparison is still needed. Even the first
term in (20), though its coefficient is at most \(1/\beta\), involves
\[
\frac{\displaystyle\sum_a
\left\|T^{(t-2)/2}T_{\chi^E_a}T^{(N-t-2)/2}\right\|_2^2}
{N^3Z_Nc_2(t)}.
\]
The denominator contains \(\chi=\chi^E+\chi^B\); a small operator
coefficient does not bound this ratio when the two complete current
contributions can cancel. The new theorem does not infer such a
comparison from separate absolute source norms.

Equation (21) displays the other exact obstruction: its first term
contains a weighted local electric source column, and its second
contains the differentiated full density/source column. The final
line of (20) retains the antisymmetric density derivatives with
their remaining original Haar derivative. The current-bearing
energy bounds (4), (11), and (18) apply directly only after the
entire ordered physical term has actually been reduced to the
current columns with the controlled coefficient forms. That reduction
has not been established for these surviving terms. Replacing their
source vectors by the original current, by a vacuum moment, or by
selected fermion rows would change the problem.

The half-conjugation of a complete four-link clover is also distinct
from the adjoint one-link form in (10): simultaneous large labels
on several links can produce products of adjacent ratios. The
argument does not treat those other half-conjugated factors as
bounded unitaries. An actual ordered factorization or an additional
source estimate is required there.

Thus this note supplies unconditional fundamental and adjoint
transport constituents, an unconditional centered kinetic-score
form, and the exact complete centered electric identity. It does
not prove an original integrated endpoint numerator sign, a
nonzero original determinant at a tuned mass, or the original
scaled Ward residual. Score and acceptance remain unchanged.

## Sources and verification scope

The additive source registry pins the new complete-source theorem,
the complete inverse-form interpolation, the frozen local Haar proof,
and the frozen complete-color identity separately. Their substantive
authorship is preserved. The original Bessel, transfer, canonical
source and current conventions remain the exact upstream sources
already pinned in source_registry.json.

The companion checker verifies all adjacent adjoint branches and
their complete multiplicities, both reciprocal half directions,
the centered-score inequalities by rigorous Bessel intervals,
the constant arithmetic and the noncommutative identity (21).
Its finite values supplement the displayed all-label proof; they
do not establish an integrated Ward sign or evaluate an original
physical gauge integral. No formal-proof-assistant or external
human-review claim is made.

**Signed:** ChatGPT, GPT-6 Astra Pro, /root/ward_mass.
