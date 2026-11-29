# Correlated signed central-value investigation

29 November 2026. Human operator: Li Botao.
Researcher: ChatGPT, GPT-6 Astra Pro, `/root/correlated_central_32`.
Issue 149, `cliff40-15`, original theta-zero Wilson–Majorana B08.3.
Input: PR 211, `0248e80c6d1801fc7475feca660fc1f6e5cea209`.

**Outcome: no actual signed central value, regular small residual, endpoint
bracket, or tuned family was obtained.** This is a research record of
inherited identities and the remaining signed data, not a new theorem,
scientific control group, or completion supplier. The coefficientwise
mass enclosures of PR 211 are used only as the available regularity input;
their absolute budget is not tightened here.

The original domain remains

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad |m|\le1/2592,
\qquad\beta_N=4\log N,\qquad g_N^2=1/\log N.
\]

## 1. The correlated pair still requires two independent gauge histories

The original hatted readouts without a gauge argument are the complete
raw integrated amplitudes. A hatted readout with an argument `U` below
is its complete unweighted Berezin polynomial, including the original
oriented Pfaffian minor, both source rows and all spinor readouts. The
original independent products have exactly the representations

\[
\begin{aligned}
P={}&\int dU_1\,dU_2\,
e^{-\beta_N[S_W(U_1)+S_W(U_2)]/4}
\left[
\widehat s_2(U_1)\widehat\tau_1(U_2)
-\widehat s_1(U_1)\widehat\tau_2(U_2)
\right],\\
\widehat\delta={}&\int dU_1\,dU_2\,
e^{-\beta_N[S_W(U_1)+S_W(U_2)]/4}
\left[
\widehat c_1(U_1)\widehat\tau_2(U_2)
-\widehat c_2(U_1)\widehat\tau_1(U_2)
\right].
\end{aligned}
\]

These formulas are direct finite-dimensional Fubini consequences of the
inherited definitions. They permit a common complete quadrature and a
correlated joint enclosure for the two outputs. They do not identify
`U_1` with `U_2`. Such an identification would instead calculate a
single-history source correlation and change the original mass.

For a supplied positive rational precision `eta`, the existing scalar
certificate provides a certified evaluator for the complete signed
four-history expression

\[
P^2-(\eta/N)^2\widehat\delta^{\,2}
=\left(P-\frac\eta N\widehat\delta\right)
 \left(P+\frac\eta N\widehat\delta\right)
\]

at the exact prescribed coupling, with all higher action-expansion
orders enclosed. Its strict negativity proves both determinant
nonvanishing and the requested residual. The corresponding strict-witness
search terminates if and only if that finite-cutoff target actually has
a witness. Correlation-preserving rearrangement alone is not new
existence evidence and does not prove that this search terminates.

## 2. The physical source response cannot be replaced by a vacuum response

Keep the complete original mass insertion

\[
\Sigma=\frac12\sum_x\lambda_x^TC\lambda_x.
\]

Its superscript denotes insertion before the full original integration.
All original current rows are mass independent before converting to
canonical transfer coordinates. The exact response is therefore

\[
\begin{aligned}
\partial_mP={}&
-\widehat s_2^\Sigma\widehat\tau_1
-\widehat s_2\widehat\tau_1^\Sigma
+\widehat s_1^\Sigma\widehat\tau_2
+\widehat s_1\widehat\tau_2^\Sigma,\\
\partial_m(P/Z_m^2)={}&
\frac{\partial_mP}{Z_m^2}
+2\frac{P}{Z_m^2}\langle\Sigma\rangle.
\end{aligned}
\]

The first line retains the independently integrated histories and every
mass insertion. The second is the connected normalized derivative. The
vacuum term can vanish at an already established numerator zero, but the
source-weighted Pfaffian-score terms in the first line remain.

At positive mass the full derivative of each source minor contains

\[
\frac{\operatorname{Pf}(CD_W)}{\operatorname{Pf}(C)}
\left[\frac12\operatorname{Tr}(D_W^{-1})D_W^{-1}-D_W^{-2}\right].
\]

The trace and matrix multiplication include all original sites, colors
and spinor positions. On a Dirac kernel stratum it is the combined
polynomial minor derivative that continues. The two displayed inverse
terms are not separately substituted there. The complete breaking-source
response retains the original four- and six-gluino insertions.

The positive-mass accretivity of the original Wilson matrix does not by
itself orient this separated mixed-source response. No valid passage
from its complete spacetime quadratic form to a sign of either original
central determinant was found.

## 3. Existing strict Gram information leaves the required orientation open

The actual electric/magnetic derivative theorem proves a strictly
positive real Gram for the full currents. Its exact mixed relation is

\[
2\tau_1=
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
+\partial_0^c\langle\chi^E,\chi^E\rangle_t
+\partial_0^c c_2(t).
\]

The two selfresponses are strictly positive after multiplication by
minus one; their order is not supplied. That theorem explicitly allows
`tau_1=0` and does not exclude `tau_1=tau_2=0`. The original periodic
spatial and antiperiodic temporal spin boundaries do not permit treating
an electric/magnetic rotation as an established equality at the chosen
separation. No additional valid boundary-sensitive comparison was found.

Neither this Gram information nor the source-free mass response supplied
the needed actual signed orientation. This records the scope of the
attempt; it is not a theorem that an integrated sign or tuned family
cannot be proved by another argument.

## 4. Remaining physical input and exact source verification

For a local certificate, useful correlated central enclosures of

\[
P(m)/Z_m^2,\qquad P'(m)/Z_m^2,
\qquad\widehat\delta(m)/Z_m^2
\]

remain uncalculated. The new target still requires the original
asymptotic family, not one finite-period check. No full physical
`N=36` integral or substitute physical period was evaluated here.

The three original source files in `inputs/` were fetched independently
at the exact PR 211 input and their UTF-8 bytes, SHA256 identities and
Git blob identities were checked against the complete input tree.
The exact identities are in `source_registry.json`:

- `original_scalar_residual_certificate.md`: whole signed residual,
  exact logarithmic coupling, full Haar evaluation and conditional
  strict-witness termination.
- `complete_integrated_mass_response.md`: original source rows, full
  connected response and continuation through kernel strata.
- `original_electric_magnetic_derivative_gram.md`: strict actual real
  Gram, mixed electric response and explicit missing orientation.

No new scientific verifier was written because the displayed identities
are inherited consequences. New physical central values evaluated: zero.
New completion credit: zero. Reviewed score remains **40.44**; the
requested **40.47** is not established by this investigation.
