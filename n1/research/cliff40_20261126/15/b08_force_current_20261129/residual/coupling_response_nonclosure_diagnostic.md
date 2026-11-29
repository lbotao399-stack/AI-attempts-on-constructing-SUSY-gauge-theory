# Diagnostic: coupling differentiation does not close the linked residual

29 November 2026 UTC. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/ward_same_mass_residual`.
Scientific input: PR 221, commit
`673c63e3422c158c5b1def06541a77e08d8e5579`, tree
`d20727d58ed1eeb38ec66d001dd252f1268a8dfb`.

**Working diagnostic, not an estimate or a scored result.**
Differentiating the complete force–magnetic–current residual in
PR 221, equation (10), returns exactly the coupling derivative of
the original linked pairing. The Wilson bilinear and its four-gluino
insertion are required for this calculation. Neither the complete
physical beta response nor a local gauge anisotropy closes an equation
for the full-current signal alone by this argument. This does not
exclude a different signed comparison after physical integration.

## 1. Complete original source, both placements, and normalization

Keep

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le\frac1{2592},\qquad \beta_N=4\log N.
\]

During differentiation only the gauge coupling varies; the original
period, mass, canonical gluino, boundary conditions, and clover
coefficients remain fixed. The original signed action is

\[
S_{\rm total}=
\beta\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC D_W(m)\lambda.
\]

The sum contains all original four-dimensional plaquettes. The
source from PR 221 is reproduced here in full:

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)
 \sum_x\chi_a^B(x)\\
&\quad-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\!\left[T_j\left\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]
\lambda_b^j(x).
\end{aligned}
\tag{1}
\]

The bond labels are the inherited outgoing `e=(x,i)` and incoming
`b=(x-e_i,i)`; a spinor subscript b retains its original independent
meaning. The products have the complete gauge-covariant path meaning
of the input, including the temporal links. All four magnetic leaves,
all four source spinor outputs, and all source colors and sites remain.

Every displayed integral below is first written in the original order
with (1) at time t followed by the transposed full current at time zero.
The identical calculation also applies to the second original order,
with the full current at t followed by the transpose of (1) at zero:

\[
\begin{aligned}
&[\text{the entire source in (1) at time }t]
                       \sum_y\chi(0,y)^T,\\
&\sum_x\chi(t,x)
             [\text{the entire source in (1) at time }0]^T.
\end{aligned}
\tag{2}
\]

Both calculations are averaged with the original factor one half,
after the original real spinor readout
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\).
No two odd sources are exchanged. The supports are disjoint at the
specified cut. All formulas act on both source supports through the
full product rule. Thus (2) retains both arcs, both source orders, and
every electric–magnetic interference term.

The normalization remains exactly

\[
N^3Z_Nc_2(t)=
\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{3}
\]

The signed original integral with both complete spatial sums and
the two full currents is (3), after its readout. No conditional
absolute-source measure or separately normalized magnetic column
is used below.

## 2. The coupling derivative of the entire force insertion

The only explicit beta dependence of (1) is its magnetic coefficient.
Consequently its derivative is

\[
-\partial_\beta\!\left(\frac{I_2(\beta)}{I_1(\beta)}\right)
                                      \sum_x\chi_a^B(x).
\tag{4}
\]

The derivative of the original weight inserts the negative of the
full plaquette sum. The derivative of the complete force inserts
the Haar derivative of that same sum. For the first placement in
(2), the full force response therefore equals

\[
\begin{aligned}
&\partial_\beta\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\sum_{e,k}L_e^k\!\left\{
[\text{the entire source in (1)}]\sum_y\chi(0,y)^T
\right\}\\[-1mm]
&\hspace{24mm}\times
\left\{\beta L_e^k\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda\right\}\\
={}&-\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
\sum_{e,k}L_e^k\!\left\{
[\text{the entire source in (1)}]\sum_y\chi(0,y)^T
\right\}\\[-1mm]
&\hspace{24mm}\times
\left\{\beta L_e^k\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda\right\}\\
&+\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\sum_{e,k}L_e^k\!\left\{
[\text{the entire source in (1)}]\sum_y\chi(0,y)^T
\right\}
 L_e^k\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\\
&-\partial_\beta\!\left(\frac{I_2(\beta)}{I_1(\beta)}\right)
\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\sum_{e,k}L_e^k\!\left\{
\sum_x\chi^B(x)\sum_y\chi(0,y)^T\right\}\\[-1mm]
&\hspace{24mm}\times
\left\{\beta L_e^k\sum_p
 \left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)
+\frac12\lambda^TC(L_e^kD_W(m))\lambda\right\}.
\end{aligned}
\tag{5}
\]

The force in each line contains both original Wilson hopping
orientations. Its bilinear multiplies the two original odd sources
and is the full four-gluino insertion. It has not been removed by
a positivity assumption or by inverting the Dirac matrix.

Apply Haar integration by parts to the product of the plaquette sum
and the differentiated source in (5). Differentiating this product
gives its displayed plaquette-gradient term. Hence the first two
terms on the right of (5) together equal

\[
\begin{aligned}
-\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
\sum_{e,k}(L_e^k)^2
\left\{[\text{the entire source in (1)}]
                                      \sum_y\chi(0,y)^T\right\}.
\end{aligned}
\tag{6}
\]

This equality uses the *entire* derivative of the density in (5),
including its fermionic part. Keeping only the gauge force would
leave an uncanceled four-gluino term.

The source-specific full-Haar relation in PR 221, equations (9)–(10),
is an input, not a new calculation here. Insert that relation into
(6). The magnetic/full-current product has full Haar eigenvalue
minus six, since its two complete four-link sources have disjoint
supports. Thus (5) becomes exactly

\[
\begin{aligned}
&\frac{15}{2}\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
[\text{the entire source in (1)}]\sum_y\chi(0,y)^T\\
&-\frac32\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
\sum_x\chi(x)\sum_y\chi(0,y)^T\\
&+\frac32\frac{I_2(\beta)}{I_1(\beta)}
\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
\sum_x\chi^B(x)\sum_y\chi(0,y)^T\\
&+6\partial_\beta\!\left(\frac{I_2(\beta)}{I_1(\beta)}\right)
\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\sum_x\chi^B(x)\sum_y\chi(0,y)^T.
\end{aligned}
\tag{7}
\]

Every x in these equations lies on the marked time slice. The second
placement in (2) gives the same coefficients with its original source
order. In particular the magnetic source response is present on
either side of the full current before averaging.

## 3. What remains after differentiating the combined residual

Now differentiate the other two terms of PR 221's combined residual:
the magnetic/full-current term multiplied by
\(3I_2(\beta)/(2I_1(\beta))\), and minus three halves of (3).
Their weight responses cancel exactly the second and third lines
of (7). Their coefficient response adds another three halves to
the coefficient six in its last line. After readout and the original
two-placement average, the derivative of the **whole** combined
residual is therefore the same two-placement average of

\[
\begin{aligned}
\frac{15}{2}\operatorname{Re}\ell_2\!\Biggl(
&\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
[\text{the entire source in (1)}]\sum_y\chi(0,y)^T\\
&+\partial_\beta\!\left(\frac{I_2(\beta)}{I_1(\beta)}\right)
\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\sum_x\chi^B(x)\sum_y\chi(0,y)^T
\Biggr).
\end{aligned}
\tag{8}
\]

By direct differentiation of the original integral, (8) is exactly

\[
-\frac{15}{2}\partial_\beta\operatorname{Re}\ell_2\!\left(
\int dU\int d_C\lambda\,e^{-S_{\rm total}}
[\text{the entire source in (1)}]\sum_y\chi(0,y)^T
\right),
\tag{9}
\]

again with the second original placement averaged in. Thus the
coupling derivative reproduces the derivative of PR 221's original
signed equality. It has not produced a new cancellation coefficient
or an equation involving only the complete-current signal (3).

The derivative of that signal itself is

\[
\partial_\beta[N^3Z_Nc_2(t)]
=-\operatorname{Re}\ell_2\!\left(
\int dU\int d_C\lambda\,e^{-S_{\rm total}}
\left[\sum_p\left(1-\frac12\operatorname{tr}_{\mathbf2}U_p\right)\right]
\sum_x\chi(x)\sum_y\chi(0,y)^T
\right).
\tag{10}
\]

Equations (8) and (10) contain different complete sources. Dividing
(9) by (3) and applying the quotient rule leaves the signed difference
of products of their separately integrated amplitudes. No replacement
of the linked source in (8) by the full current in (10) is justified.
The products use independent complete integrations. The positivity
of (3) is not positivity of either source-weighted functional.

For reference, differentiating the two exact Bessel recurrences gives
the scalar coefficient explicitly:

\[
\partial_\beta\!\left(\frac{I_2(\beta)}{I_1(\beta)}\right)
=1-\frac3\beta\frac{I_2(\beta)}{I_1(\beta)}
-\left(\frac{I_2(\beta)}{I_1(\beta)}\right)^2.
\tag{11}
\]

Equation (11) does not control the complete magnetic mixed pairing
that multiplies it.

## 4. Local anisotropy and limits of this diagnostic

Consider instead changing the couplings of any chosen original
plaquettes, with the other gauge couplings and the fermion action
fixed, and evaluate the response where all couplings equal the
physical beta. In (5)–(10), replace the full plaquette insertion by
the sum over the chosen plaquettes. Hold the coefficient of (1) at
its original physical beta for this variation, so its explicit
coefficient derivative is zero. The same weighted Haar product rule
then gives (8) with only its first line, and still with the entire
linked source in that line. This includes choices localized to both
source supports. It also includes disjoint bulk plaquettes.

The anisotropy does not differentiate `D_W(m)`, but the differentiated
force pairing still contains the full four-gluino term through the
original density and its Haar derivative. Dropping that term would
invalidate (6). Concentrating the anisotropy near the two sources
therefore removes unchosen plaquette insertions, not the surviving
linked/full-current correlation.

Further coupling derivatives insert further products of the selected
plaquette sum and the explicit Bessel coefficient derivatives. The
inherited degree-13 selected-bond reduction does not identify those
remaining integrated correlations with (3). This calculation proves
neither that every possible finite differential closure is impossible
nor that every possible integrated cancellation fails. It establishes
only that this product-rule/Haar route has not furnished one.

All equalities are pointwise identities at the fixed physical beta,
including `beta=4 log N`. No coupling-window average is used.
No bound on the whole signed residual, numerator sign, admissible
same-mass tuning, or limit `N mathfrak m_N -> 0` follows.
The score remains 40.44; no scored leaf is claimed. No ledger,
criterion, assessment, independent mass work, or BV/QME work is edited.
The full interacting `N=36` integral was not executed.

## Verification and immutable inputs

The adjacent checker audits one exact coefficient/product-rule group:
the cancellation with arbitrary complete raw integrals, its local
anisotropy and normalized-quotient variants, the two original source
placements, and the Bessel derivative.
The formal integrals are kept independent in the checker. These are
finite algebra checks, not evaluations of a gauge or Berezin integral
and not validation of a physical bound.

1. `../../b08_joint_haar_block_20261129/comparison/physical_orbit_covariance_and_residual.md`,
   equations (1)–(3), (9)–(10): entire source, original denominator,
   complete Haar relation, and force–magnetic–current residual.
2. `../../b08_joint_haar_block_20261129/conditional/joint_conditional_haar_identity.md`,
   equations (23)–(26): inherited full-link source support and force identity.
3. `../../b08_relative_ordered_20261129/thermal/physical_beta_response_at_original_cut.md`,
   equations (1)–(16): the complete two-arc response and its independent
   original-integral form. No claim from the coupling-window averaging
   packet is used to bound a pointwise value.
4. `../../b08_ordered_current_20261129/physical/inputs/current_and_ward.md`:
   original canonical Wilson matrix, gauge action, source order, and
   inverse-free Haar–Berezin identities.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/ward_same_mass_residual`.
