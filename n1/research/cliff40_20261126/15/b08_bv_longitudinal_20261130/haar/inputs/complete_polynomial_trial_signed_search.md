# Polynomial electric trial in the original signed numerator

30 November 2026. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/signed_acceptance`.
Input: PR #239, commit `dd7e11c123c06a6d04a54d472648f33054741565`,
tree `5c256ff2f6a82e277b54bfe3851b45d70871029d`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

**Search outcome.** The polynomial electric trial leaves an explicitly
signed, fully integrated two-history moment. The original equation
\(P=0\) does not evaluate that moment. No original numerator endpoint,
admissible small-ratio sequence, or positive determinant margin is
obtained. This record declares **zero primary scientific groups and
zero diagnostic replay groups**. Its calculations specialize the
inherited numerator identities to the proposed trial; they do not add
a new completion condition. The reviewed score remains
\(1011/25=40.44\).

## 1. Original source and the proposed polynomial

Keep the original family and every source term:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad g_N^2=1/\log N,\qquad
\beta_N=4\log N,\qquad J=\lceil64\log N\rceil-2.
\tag{1}
\]

The [original condition][condition] defines
\(c_1,c_2,\tau_1,\tau_2,b_1,b_2,P,\widehat\delta,Z_N\).
The complete electric and magnetic marks of the [full current
theorem][ward] obey
\(T_\chi=T_{\chi^E}+T_{\chi^B}\). The proposed spinor trial is

\[
\begin{aligned}
H_a
&=T_{\chi^E_a}
 +e^{-80N^3}[T,[T,T_{\chi^E_a}]]\\
&=T_{\chi^E_a}
 +e^{-80N^3}\left(T^2T_{\chi^E_a}-2TT_{\chi^E_a}T
                 +T_{\chi^E_a}T^2\right).
\end{aligned}
\tag{2}
\]

Here \(T\) is the original full transfer operator. The scalar
\(e^{-80N^3}\) is explicit and independent of the bare mass. The
complete mark includes both temporal electric halves, the full
canonical density, and all four spinor outputs. This trial is used
only inside the proposed variational calculation. The original
physical readouts continue to contain \(T_{\chi^E}\).

For full transfer states \(r,s\), with eigenvalues \(\lambda_r\)
and \(\lambda_s\), (2) gives exactly

\[
\langle r|H|s\rangle
=\left[1+e^{-80N^3}(\lambda_r-\lambda_s)^2\right]
  \langle r|T_{\chi^E}|s\rangle.
\tag{3}
\]

The double commutator preserves the original coherent adjoint:
\([T,[T,T_{\chi^E_a}]]^\dagger
=(-C\gamma_0)_{ab}[T,[T,T_{\chi^E_b}]]\).
Consequently the paired ordinary response still has
\(\sinh(tE_{rs}/2)\), and the response containing \(\gamma_0\)
still has \(\cosh(tE_{rs}/2)\), where the inherited transition
energy is \(E_{rs}=\log(\lambda_r/\lambda_s)>0\).
The extra transfer factors are bounded at every fixed regulator;
the inherited neighboring-time trace bounds justify the complete
products below. No eigenstate is omitted. Equal eigenvalues have
zero centered derivative and retain their full original contribution
to \(c_2\).

## 2. The additional signed moment keeps two independent histories

Use the full original expansion in [the two-transition search
record][transitions]. Each independent history has a common spatial
momentum \(p_k\in(2\pi/N)\mathbb Z_N^3\), full state labels
\(r_k,s_k\), and eigenvalues \(\lambda_{r_k}>\lambda_{s_k}\),
for \(k=1,2\). The full spinor products below contract all original
spinor entries. Replacing the second-history electric mark by (2)
in that displayed expansion changes its value by precisely

\[
\begin{aligned}
&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\
                         \lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\
                         \lambda_{r_2}>\lambda_{s_2}}}
\frac{4(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}{N^6Z_N^2}
\sinh E_{r_1s_1}\,\sinh E_{r_2s_2}
e^{-80N^3}(\lambda_{r_2}-\lambda_{s_2})^2
\\
&\quad\times\Bigg\{
\sinh\!\left(\frac t2E_{r_1s_1}\right)
\cosh\!\left(\frac t2E_{r_2s_2}\right)
\|\langle r_1|T_\chi|s_1\rangle\|^2
\operatorname{Re}\!\left[
\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_{\chi^E}|s_2\rangle\right]
\\
&\qquad-
\cosh\!\left(\frac t2E_{r_1s_1}\right)
\sinh\!\left(\frac t2E_{r_2s_2}\right)
\left[\langle r_1|T_\chi|s_1\rangle^\dagger\gamma_0
\langle r_1|T_\chi|s_1\rangle\right]
\operatorname{Re}\!\left[
\langle r_2|T_\chi|s_2\rangle^\dagger
\langle r_2|T_{\chi^E}|s_2\rangle\right]
\Bigg\}.
\end{aligned}
\tag{4}
\]

At an original numerator zero, the unweighted expansion is zero.
Equation (4) remains. Multiplying each transition by the factor in
(3) is not multiplication of that zero by a common scalar. All
momenta and both complete physical histories in (4) remain independent.
The trial coefficient does not replace the physical normalization
\(N^3Z_Nc_2(t)\).

There is a further explicit term when the shifted source is used.
The exact identity
\(T_{\chi^E}=2T_{\chi^E+\chi^B/2}-T_\chi\) removes the
full-current term from the unweighted original expansion by exchanging
the two complete histories. In (4), the contribution obtained by
putting \(T_\chi\) in both displayed second-history electric
positions is instead

\[
\begin{aligned}
&\sum_{p_1,p_2}
\sum_{\substack{r_1,s_1:\ p_{r_1}=p_{s_1}=p_1\\
                         \lambda_{r_1}>\lambda_{s_1}}}
\sum_{\substack{r_2,s_2:\ p_{r_2}=p_{s_2}=p_2\\
                         \lambda_{r_2}>\lambda_{s_2}}}
\frac{4(\lambda_{r_1}\lambda_{s_1})^{(N-4)/2}
        (\lambda_{r_2}\lambda_{s_2})^{(N-4)/2}}{N^6Z_N^2}
\sinh E_{r_1s_1}\,\sinh E_{r_2s_2}
\\
&\quad\times
\sinh\!\left(\frac t2E_{r_1s_1}\right)
\cosh\!\left(\frac t2E_{r_2s_2}\right)
e^{-80N^3}\left[(\lambda_{r_2}-\lambda_{s_2})^2
      -(\lambda_{r_1}-\lambda_{s_1})^2\right]
\\
&\quad\times
\|\langle r_1|T_\chi|s_1\rangle\|^2
\left[\langle r_2|T_\chi|s_2\rangle^\dagger\gamma_0
\langle r_2|T_\chi|s_2\rangle\right].
\end{aligned}
\tag{5}
\]

To obtain (5), exchange the histories in the second term of (4)
after that full-current substitution. The two polynomial factors
then subtract in the displayed order. Thus (4) equals twice its
complete shifted-source version minus (5). The sign of (5) is not
fixed by a squared current norm: its other factor contains
\(\gamma_0\), and the transfer-eigenvalue difference has no fixed
order across independent histories. No nonzero value or sign of (5)
is asserted for the actual theory. Its zero value would itself need
an additional proved identity or a complete evaluation.

## 3. What the original feasible-set relation actually supplies

Use the inherited derivative-Gram labels
\(A=-\partial_0^c\langle\chi^E,\chi^E\rangle_t\),
\(C=-\partial_0^c\operatorname{Re}
\langle\chi^E,\chi^B\rangle_t\), and
\(G_+=-\partial_0^cc_2>0\). The [same-mass Ward calculation][momentum]
gives exactly

\[
\begin{gathered}
\tau_1=-(A+C),\qquad
\frac{P}{Z_N^2}=G_+\tau_2-(\partial_0^cc_1)(A+C),\\
P=0\quad\Longrightarrow\quad
\tau_2=\frac{\partial_0^cc_1}{G_+}(A+C),\qquad
\frac{\delta}{W}=\frac{A+C}{G_+},\qquad
W=c_1\partial_0^cc_1-c_2\partial_0^cc_2>0.
\end{gathered}
\tag{6}
\]

Equation (6) is the unweighted complete relation. It does not give
(4) or (5) a sign, and it cannot be differentiated in separation or
mass merely because it holds at a possible zero. Such differentiation
would require an identity on the corresponding whole family of
points, which has not been proved.

The variational target retains the positive ordinary derivative
form of the complete sources, with the same \(\sinh E\sinh(tE/2)\)
weight in every electric and magnetic term. The inherited signed
numerator retains the different
\(\sinh E\cosh(tE/2)\) weight and the full \(\gamma_0\)
contraction in (4). A bound for the ordinary polynomial-trial norm
or for its magnetic interference therefore does not assign the
signed quantities in (4)--(5). An actual positive variational margin
would provide the requested determinant route through (6); it would
still need the original same-family mass-existence argument.

The complete propagated-current formulas retain both endpoint
density derivatives, both temporal electric halves, all clover terms,
and both canonical source orders. Their bounds do not remove the
source-weighted term (5). No unweighted Haar cancellation is used to
assign a physical mixed center.

## 4. Original endpoint and residual alternatives remain open

The exact same-mass longitudinal relation is

\[
\frac{2P}{Z_N^2}
=mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2.
\tag{7}
\]

For the original cap endpoints, a sufficient signed pair would be

\[
\begin{aligned}
\left[(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2\right]_{m=-1/2592}
&<\frac{W(-1/2592)}{2592},\\
\left[(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2\right]_{m=1/2592}
&>-\frac{W(1/2592)}{2592}.
\end{aligned}
\tag{8}
\]

No signed interval for either complete expression in (8) has been
obtained. The caps are one allowed choice, not new required endpoints.
The [complete mass response][response] and [scalar Ward
contact][contact] retain every propagator, Pfaffian, source, density,
Wilson and cubic contribution. In particular their inherited scalar
contact cancels the proposed bare-mass Wronskian monotonicity. That
result is not counted again here. Although the scalar coefficient in
(2) is mass independent, a mass-derivative argument for the trial must
retain the mass dependence of all of its transfer factors. Holding
those factors fixed would not be the original mass response.

On the original regular set the exact residual remains

\[
\frac{P}{\widehat\delta}
=\frac{mW+(\partial_0^cc_1)b_1-(\partial_0^cc_2)b_2}
       {W+c_1b_2-c_2b_1}.
\tag{9}
\]

No admissible mass sequence with
\(N|P/\widehat\delta|\longrightarrow0\) is produced. Possible
common zeros retain the original vanishing-order and nearby-regular
criterion. All Pfaffian source polynomials remain valid on singular
charts, without absolute values or divided-background replacements.
No original acceptance clause, Ward history or ledger entry changes.

## Provenance and review

`source_provenance.json` binds all inherited texts to the exact PR #239
input tree. The polynomial formulas here are an explicit search
diagnostic in prose, with no separately claimed diagnostic program
or primary scientific group. A different agent reviews these
calculations; this author does not independently certify this component.

[condition]: ../../b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[ward]: ../../b08_bv_electric_row_20261129/signed/inputs/current_and_ward.md
[momentum]: ../../b08_bv_momentum_gram_20261129/signed/complete_momentum_signed_ward_relation.md
[transitions]: ../../b08_bv_two_gap_20261129/signed/complete_two_transition_signed_search.md
[commutator]: ../../b08_bv_two_gap_20261129/commutator/full_density_propagated_commutators.md
[contact]: ../../b08_bv_electric_row_20261129/signed/complete_longitudinal_mass_contact.md
[response]: ../../b08_signed_mass_response_20261129/mass_response/complete_integrated_mass_response.md
