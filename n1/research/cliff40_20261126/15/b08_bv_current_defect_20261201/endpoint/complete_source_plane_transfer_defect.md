# Complete source-plane transfer defect and both independent histories

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Calculation: ChatGPT, GPT-6 Astra Pro, `/root/endpoint_structure`.
Issue 149, cliff40-15, original Wilson–Majorana B08.3, PR239.
Input: `38a2fa6955acf2749efdc01bd12a8e0d4ea0123f`.
The physical frequency input is separately pinned to PR207 at
`375d6163f41b28920b69e719b300b5aaa38eb3a5`.

The result is a uniform complete-source relative transfer-defect theorem,
including arbitrary cutoff-dependent electric/magnetic coefficients and
nonfactorized coefficients across the two original independent histories.
Its two-history comparison constant is exact and sharp. It also supplies
finite centered-response error bounds with the original current divisor.
It does not identify the internal clover-weighted Wilson energy with this
transfer defect, and it does not establish an actual endpoint sign.

## 1. Full original amplitudes and the exact finite identity

Keep

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad m=1/2592,
\qquad g_N^2=1/\log N,\quad\beta_N=4\log N.
\tag{1}
\]

The transfer operator, complete source marks, coherent adjunction and
normalization are the original ones in the [response theorem][response].
For two original source columns the ordinary complex thermal form is

\[
\langle\Phi,\Psi\rangle_t
=\frac1{N^3Z_N}\sum_a\operatorname{Tr}
 \left[T^{N-t-2}T_{\Phi_a}^{\dagger}T^{t-2}T_{\Psi_a}\right].
\tag{2}
\]

All four spinor outputs are summed. A complex source combination below
means its actual linear combination of the complete marked columns;
the adjoint is the operator adjoint in (2). No additional coherent
adjunction identity for a complex coefficient is presumed.
The Hilbert–Schmidt norm is the square root of the full trace of the
operator adjoint times that operator. Positive real powers of the
original positive transfer operator use its complete spectral calculus.
Every exponent below is positive at the original separations.

For every complex coefficient vector \(v=(v_1,v_2)\), the exact identity is

\[
\begin{aligned}
&\frac1{N^3Z_N}\sum_a\left\|
\sqrt{\frac{2593}{2592}}\,
T^{(t-1)/2}(v_1T_{\chi^E_a}+v_2T_{\chi^B_a})T^{(N-t-3)/2}
\right.\\[-1mm]
&\hspace{48mm}\left.
-\sqrt{\frac{2592}{2593}}\,
T^{(t-3)/2}(v_1T_{\chi^E_a}+v_2T_{\chi^B_a})T^{(N-t-1)/2}
\right\|_2^2\\
&=\frac{2593}{2592}
 \langle v_1\chi^E+v_2\chi^B,v_1\chi^E+v_2\chi^B\rangle_{t+1}
 +\frac{2592}{2593}
 \langle v_1\chi^E+v_2\chi^B,v_1\chi^E+v_2\chi^B\rangle_{t-1}\\
&\hspace{12mm}-2\langle v_1\chi^E+v_2\chi^B,
                         v_1\chi^E+v_2\chi^B\rangle_t\ge0.
\end{aligned}
\tag{3}
\]

Expanding the full square proves (3). The inner product of its two
complete temporal amplitudes is exactly
\(N^3Z_N\langle v_1\chi^E+v_2\chi^B,
v_1\chi^E+v_2\chi^B\rangle_t\): cyclicity joins the two temporal
powers on each side of the marked column. Their scalar prefactors
multiply to one. The same calculation holds for distinct coefficient
vectors and therefore for every entry of the complete two-source Gram.
Both thermal arcs, their original seam, and every equal-energy entry
remain in this identity.

The corresponding arithmetic-average identity is also exact: the
squared norm of half the sum of the two displayed amplitudes equals
their unshifted squared norm plus one quarter of the squared norm in
(3). This follows from their same exact cross inner product; it is not
an estimate using a selected transition band.

## 2. Uniform physical limit on the entire source plane

The pinned [frequency theorem][frequency], equation (1), is uniform
over the two complex source coefficients for both original signs of
the full gamma-zero readout. Add those two inequalities. Their sum is
the unweighted complete four-spinor form (2), with every term retained.
Consequently, for every fixed integer \(j\),

\[
\sup_{v\ne0}\left|
\frac{\langle v_1\chi^E+v_2\chi^B,
                 v_1\chi^E+v_2\chi^B\rangle_{t+j}}
     {\langle v_1\chi^E+v_2\chi^B,
                 v_1\chi^E+v_2\chi^B\rangle_t}
-\left(\frac{2592}{2593}\right)^j
\right|\longrightarrow0.
\tag{4}
\]

The complete source-plane Gram is positive definite eventually by the
same input. Every denominator in (4) is then positive. Homogeneity
allows all nonzero coefficient vectors, with no coefficient norm
restriction and no lower bound on the Gram's smallest eigenvalue.

Equations (3) and (4) imply the uniform relative defect limit

\[
\sup_{v\ne0}
\frac{
\frac{2593}{2592}\langle v_1\chi^E+v_2\chi^B,v_1\chi^E+v_2\chi^B\rangle_{t+1}
+\frac{2592}{2593}\langle v_1\chi^E+v_2\chi^B,v_1\chi^E+v_2\chi^B\rangle_{t-1}
-2\langle v_1\chi^E+v_2\chi^B,v_1\chi^E+v_2\chi^B\rangle_t}
{\langle v_1\chi^E+v_2\chi^B,v_1\chi^E+v_2\chi^B\rangle_t}
\longrightarrow0.
\tag{5}
\]

In particular the coefficients may depend arbitrarily on \(N\), even
when their combination has a small norm relative to the separate
electric and magnetic sources. This uniformity is stronger than a
statement about one fixed source or the full-current coefficient
vector \((1,1)\). It imports no quantitative convergence rate.

## 3. Sharp finite comparison for both independent histories

Let \(\varepsilon\ge0\) be any number bounding the quotient in (5)
at one admitted cutoff where the complete source-plane Gram is positive
definite. The imported theorem ensures this for every sufficiently large
original cutoff. This is an error bound for a displayed finite
quadratic form, not a new coupling, mass or physical normalization.
All assertions in this section are exact at that cutoff.

Use arbitrary complex coefficients \(v_{ij}\), with
\(i,j\in\{E,B\}\); they need not factor as a product of one-history
coefficients. The tensor product below is the original product of two
independent complete transfer histories. The output indices \(a,b\)
each range over all four spinor outputs. Then

\[
\begin{aligned}
&\frac1{N^6Z_N^2}\sum_{a,b}\left\|
\frac{2593}{2592}\sum_{i,j\in\{E,B\}}v_{ij}
 \left[T^{(t-1)/2}T_{\chi^i_a}T^{(N-t-3)/2}\right]
 \otimes\left[T^{(t-1)/2}T_{\chi^j_b}T^{(N-t-3)/2}\right]
\right.\\
&\hspace{11mm}\left.
-\frac{2592}{2593}\sum_{i,j\in\{E,B\}}v_{ij}
 \left[T^{(t-3)/2}T_{\chi^i_a}T^{(N-t-1)/2}\right]
 \otimes\left[T^{(t-3)/2}T_{\chi^j_b}T^{(N-t-1)/2}\right]
\right\|_2^2\\
&\le\frac{\varepsilon(4+\varepsilon)}{N^6Z_N^2}
\sum_{a,b}\left\|
\sum_{i,j\in\{E,B\}}v_{ij}
 \left[T^{(t-2)/2}T_{\chi^i_a}T^{(N-t-2)/2}\right]
 \otimes\left[T^{(t-2)/2}T_{\chi^j_b}T^{(N-t-2)/2}\right]
\right\|_2^2.
\end{aligned}
\tag{6}
\]

Here is a proof that includes the nonfactorized coefficients. Give the
two-dimensional coefficient space its positive inner product (2).
The map from a coefficient vector to its complete unshifted
Hilbert–Schmidt amplitude is then an isometry after the common
\(N^3Z_N\) factor is included. Equation (3) bounds the norm of the
difference map by \(\sqrt\varepsilon\). The exact average identity
after (3) bounds the norm of the arithmetic-average map by
\(\sqrt{1+\varepsilon/4}\).

The difference of the two simultaneous history products in (6)
equals the difference map in the first history times the average map
in the second, plus the average map in the first times the difference
map in the second. This is an exact bilinear expansion. The triangle
inequality and the product rule for tensor-operator norms give

\[
\left(2\sqrt\varepsilon\sqrt{1+\varepsilon/4}\right)^2
=4\varepsilon+\varepsilon^2.
\tag{7}
\]

Operator norms on the tensor coefficient space apply to every
\(v_{ij}\), including nonfactorized and cutoff-dependent choices.
No eigenvector of a physical spin operator is selected in this proof.
Its coefficient-space norm is the original tensor Gram, not an
independent replacement norm.

For clarity, expansion of the left side of (6) gives exactly the
quadratic form in \(\overline v_{ij}v_{k\ell}\) with entries

\[
\begin{aligned}
&\left(\frac{2593}{2592}\right)^2
 \langle\chi^i,\chi^k\rangle_{t+1}
 \langle\chi^j,\chi^\ell\rangle_{t+1}
+\left(\frac{2592}{2593}\right)^2
 \langle\chi^i,\chi^k\rangle_{t-1}
 \langle\chi^j,\chi^\ell\rangle_{t-1}\\
&\hspace{24mm}-2
 \langle\chi^i,\chi^k\rangle_t
 \langle\chi^j,\chi^\ell\rangle_t.
\end{aligned}
\tag{8}
\]

Each history keeps its own common momentum and its own pair of states.
Setting all four coefficients \(v_{ij}=1\) gives the original full
current in both histories. The normalized unshifted square on the
right of (6) is then exactly \(c_2(t)^2\).

The same bound holds for the complete opposite-shift difference

\[
\begin{aligned}
&\sum_{i,j\in\{E,B\}}v_{ij}
 \left[T^{(t-1)/2}T_{\chi^i_a}T^{(N-t-3)/2}\right]
 \otimes\left[T^{(t-3)/2}T_{\chi^j_b}T^{(N-t-1)/2}\right]\\
&\quad-\sum_{i,j\in\{E,B\}}v_{ij}
 \left[T^{(t-3)/2}T_{\chi^i_a}T^{(N-t-1)/2}\right]
 \otimes\left[T^{(t-1)/2}T_{\chi^j_b}T^{(N-t-3)/2}\right].
\end{aligned}
\tag{8a}
\]

Its squared full norm, summed over \(a,b\) and divided by
\(N^6Z_N^2\), has exactly the entries

\[
\begin{aligned}
&\langle\chi^i,\chi^k\rangle_{t+1}
 \langle\chi^j,\chi^\ell\rangle_{t-1}
+\langle\chi^i,\chi^k\rangle_{t-1}
 \langle\chi^j,\chi^\ell\rangle_{t+1}\\
&\hspace{24mm}-2
 \langle\chi^i,\chi^k\rangle_t
 \langle\chi^j,\chi^\ell\rangle_t.
\end{aligned}
\tag{8b}
\]

The two critical scalar multipliers cancel between the independent
histories. The exact difference is now difference-map tensor
average-map **minus** average-map tensor difference-map. The norm
argument in (7) is unchanged. Thus the quadratic form (8b) lies
between zero and \(\varepsilon(4+\varepsilon)\) times the unshifted
tensor Gram for every \(v_{ij}\). This controls the full exchange of
the two temporal shifts; it does not exchange their original
electric/magnetic or gamma-zero source weights.

The coefficient in (7) is optimal for this finite comparison. For a
positive scalar transfer multiplier \(x\), a one-history difference
has square \((x-x^{-1})^2\). The corresponding two-history square is

\[
(x^2-x^{-2})^2
=(x-x^{-1})^2\,[4+(x-x^{-1})^2].
\tag{9}
\]

Thus equality is attained in the abstract scalar norm comparison.
This sharpness calculation assigns no physical transfer eigenvalue.
For (8a), opposite scalar multipliers \(x,x^{-1}\) attain the same
equality, so its coefficient is sharp as well.

Combining (5)–(7), the two-history relative defect tends to zero
uniformly over every nonzero \(v_{ij}\). This includes all four
electric/magnetic products rather than only their separable ones.

## 4. Exact finite mixed centered-response bound

The same finite \(\varepsilon\) controls the original mixed responses.
For two coefficient vectors \(v,w\), form their full marked amplitudes
as in (3). The difference between the centered thermal response and
minus \(5185/13442112\) times the unshifted form is the inner product
of the difference amplitude for \(w\) with

\[
\begin{aligned}
\frac12\left[
\sqrt{\frac{2592}{2593}}\,
T^{(t-1)/2}(v_1T_{\chi^E_a}+v_2T_{\chi^B_a})T^{(N-t-3)/2}
\right.\\
\left.
+\sqrt{\frac{2593}{2592}}\,
T^{(t-3)/2}(v_1T_{\chi^E_a}+v_2T_{\chi^B_a})T^{(N-t-1)/2}
\right].
\end{aligned}
\tag{10}
\]

Indeed expansion of this inner product gives one half of the forward
form minus the backward form, plus
\((2593/2592-2592/2593)/2\) times the unshifted form. The column in
(10) is \(13442113/13442112\) times the arithmetic average from
section 1, minus \(5185/26884224\) times its difference. Therefore
Cauchy–Schwarz gives

\[
\begin{aligned}
&\left|\partial_0^c
 \langle v_1\chi^E+v_2\chi^B,w_1\chi^E+w_2\chi^B\rangle_t
+\frac{5185}{13442112}
 \langle v_1\chi^E+v_2\chi^B,w_1\chi^E+w_2\chi^B\rangle_t
\right|\\
&\le\left[
\frac{13442113}{13442112}\sqrt{\varepsilon+\varepsilon^2/4}
+\frac{5185}{26884224}\varepsilon\right]
\sqrt{
\langle v_1\chi^E+v_2\chi^B,v_1\chi^E+v_2\chi^B\rangle_t
\langle w_1\chi^E+w_2\chi^B,w_1\chi^E+w_2\chi^B\rangle_t}.
\end{aligned}
\tag{11}
\]

The rational constants follow from the exact equalities

\[
\cosh\log\frac{2593}{2592}=\frac{13442113}{13442112},
\qquad
\sinh\log\frac{2593}{2592}=\frac{5185}{13442112}.
\tag{12}
\]

Equation (11) also holds when the complete constant matrix
\(\gamma_0\) is inserted between the two free spinor output indices
in every trace on its left. The same matrix is inserted in the inner
product in (10); it commutes with temporal propagation and has norm
one. The two ordinary source norms on the right remain unchanged.
No spinor output is removed and no new physical source is substituted.

The finite constant in (11) is sharp under its stated defect bound.
For a scalar multiplier with \(x-x^{-1}=-\sqrt\varepsilon\), its
absolute centered-response error is exactly

\[
\frac{13442113}{13442112}
 \sqrt{\varepsilon+\varepsilon^2/4}
+\frac{5185}{26884224}\varepsilon.
\tag{13}
\]

This is a scalar sharpness statement about the comparison, with no
claim that such a multiplier is an actual physical transition.

## 5. Explicit original numerator and determinant errors

The gamma-zero trace below acts on the full transfer-column output.
It is written explicitly to retain the original sign convention:

\[
c_1(t)=\frac1{N^3Z_N}\sum_{a,b}(\gamma_0)_{ab}
\operatorname{Tr}\!\left[
T^{N-t-2}T_{\chi_a}^{\dagger}T^{t-2}T_{\chi_b}\right],
\qquad c_2(t)=\langle\chi,\chi\rangle_t.
\tag{14}
\]

The plus sign before the trace in (14) is required by its displayed
ordering of the temporal powers. Expanding that trace gives weights
\(\lambda_r^{t-2}\lambda_s^{N-t-2}\). The original coherent adjoint
preserves the ordinary norm and reverses the gamma-zero quadratic form
when the two states are exchanged. Folding the complete ordered sum
therefore gives exactly

\[
-\sum_{\substack{r,s:\lambda_r>\lambda_s\\p_r=p_s}}
\frac{2(\lambda_r\lambda_s)^{(N-4)/2}}{N^3Z_N}
\sinh\!\left[\left(\frac N2-t\right)
                    \log\frac{\lambda_r}{\lambda_s}\right]
\langle r|T_\chi|s\rangle^\dagger\gamma_0
\langle r|T_\chi|s\rangle,
\tag{14a}
\]

the inherited negative folded coefficient. At the original separation
\(N/2-t=t/2\); the centered difference nevertheless holds \(N\)
fixed and uses the displayed \(N/2-t\). Its centered derivative
has the positive gamma-zero mixed coefficient in (15). The ordinary
mixed real part is unchanged by exchanging its two complete columns.

The mixed response formulas are precisely those in the
[original response theorem][response], equations (23)–(24), equivalently

\[
\begin{aligned}
\tau_1={}&\partial_0^c\operatorname{Re}\langle\chi,\chi^E\rangle_t,\\
\tau_2={}&\partial_0^c\frac1{N^3Z_N}
\operatorname{Re}\sum_{a,b}(\gamma_0)_{ab}
\operatorname{Tr}\!\left[
T^{N-t-2}T_{\chi_a}^{\dagger}T^{t-2}T_{\chi^E_b}\right].
\end{aligned}
\tag{15}
\]

Applying (11) to the full-current coefficient \((1,1)\) and complete
electric coefficient \((1,0)\), then expanding the two independent
products in the unchanged definitions of \(P,\widehat\delta\), gives

\[
\begin{aligned}
&\left|\frac P{Z_N^2}
-\left(\frac{5185}{13442112}\right)^2
\left\{
c_1\operatorname{Re}\langle\chi,\chi^E\rangle_t
-\frac{c_2}{N^3Z_N}\operatorname{Re}\sum_{a,b}(\gamma_0)_{ab}
\operatorname{Tr}\!\left[
T^{N-t-2}T_{\chi_a}^{\dagger}T^{t-2}T_{\chi^E_b}\right]
\right\}\right|\\
&\le2\left[
\frac{13442113}{13442112}\sqrt{\varepsilon+\varepsilon^2/4}
+\frac{5185}{26884224}\varepsilon\right]
\left[\frac{10370}{13442112}
+\frac{13442113}{13442112}\sqrt{\varepsilon+\varepsilon^2/4}
+\frac{5185}{26884224}\varepsilon\right]
c_2^{3/2}\langle\chi^E,\chi^E\rangle_t^{1/2},
\end{aligned}
\tag{16}
\]

\[
\begin{aligned}
&\left|\frac{\widehat\delta}{Z_N^2}
-\frac{5185}{13442112}
\left\{
c_2\operatorname{Re}\langle\chi,\chi^E\rangle_t
-\frac{c_1}{N^3Z_N}\operatorname{Re}\sum_{a,b}(\gamma_0)_{ab}
\operatorname{Tr}\!\left[
T^{N-t-2}T_{\chi_a}^{\dagger}T^{t-2}T_{\chi^E_b}\right]
\right\}\right|\\
&\le2\left[
\frac{13442113}{13442112}\sqrt{\varepsilon+\varepsilon^2/4}
+\frac{5185}{26884224}\varepsilon\right]
c_2^{3/2}\langle\chi^E,\chi^E\rangle_t^{1/2}.
\end{aligned}
\tag{17}
\]

For (16), each product of two centered responses differs from its
two unshifted forms by the two linear error terms and their product.
Equation (11) bounds the complete-current errors by its displayed
coefficient times \(c_2\), and the mixed errors by that coefficient
times \(\sqrt{c_2\langle\chi^E,\chi^E\rangle_t}\).
The undifferentiated gamma-zero contraction is bounded by \(c_2\),
and both undifferentiated mixed contractions by the same square root.
Adding the two original product errors gives exactly the coefficient
in (16). Equation (17) has only the two linear response errors.

The right sides use the actual integrated current and electric
selfcurrent at the same mass, period, coupling and source law. They
contain no bare-reference denominator. These estimates preserve
the distinct ordinary and gamma-zero contractions and both independent
histories. They do not assign a sign to either static mixed expression
in braces. Their division by the Wronskian also requires the actual
conditioning comparison; no such bound is inferred from (5).

## 6. Physical scope and exact verification

Equations (3), (6), (8), (11), (16) and (17) are finite exact statements.
Their limit uses only the uniform physical frequency input at the fixed
positive endpoint. The complete full-current defect and the complete
electric/magnetic source-plane defect vanish in their respective
actual norms. This is a temporal transfer statement about the complete
composite source. The inside-clover insertion in the
[published recurrence][recurrence] is an internal Wilson source with
transported curvature and all original contacts. No theorem here bounds
that insertion by the transfer defect.

The accompanying checker verifies two primary groups. The first uses
complete rational four-spinor arrays at \(N=36,39,42,45\), all ten
ordered transition rows, both temporal arcs, four common momenta,
equal-gap terms and both independent histories. It verifies every
entry of the two-source Gram and four-source tensor Gram, the full
gamma-zero mixed response, the product identities and finite matrix
inequalities. Nonfactorized complex tensor coefficients are explicitly
included. The complete ordered seeds are inherited from the published
current-recurrence checker, with that reuse credited in the program.
The second group checks the sharp scalar constants algebraically.

The auxiliary transfer entries are finite algebra fixtures. No physical
transfer spectrum or interacting Haar integral is evaluated. No field
or source is omitted from the analytic statements. The original
endpoint sign and regular small-ratio mass sequence remain open;
new completion credit is zero. Distinct mathematical review is separate.

[frequency]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_frequency.md
[response]: ../../b08_electric_response_20261128/physical/original_electric_magnetic_derivative_gram.md
[recurrence]: ../../b08_bv_signed_overlap_20261201/mass/complete_current_recurrence_and_determinant.md
