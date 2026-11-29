# Direct Ward force/current continuation: surviving density contacts

29 November 2026, America/New_York. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro. Task `cliff40-15`, Issue 149,
original Wilson–Majorana B08.3.

Input: PR #221, `673c63e3422c158c5b1def06541a77e08d8e5579`,
tree `d20727d58ed1eeb38ec66d001dd252f1268a8dfb`.
This packet is separate from the BV/QME work in PR #222 and the mass
lane in PR #219. No source from either independent lane is imported.

**The requested integrated estimate is not proved. The reviewed input
score is 40.44; this continuation justifies no additional scored leaf.**
The calculations below identify the contacts left by three attempted
comparisons. They neither prove nor disprove smallness of the actual
Wilson remainder. No absolute bound is substituted for the missing
current-relative estimate.

## 1. Unchanged physical target

Retain the original family

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad\beta_N=4\log N.
\]

The denominator is the already sewn complete current:

\[
N^3Z_Nc_2(t)=
\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}\right\|_2^2>0.
\tag{1}
\]

Every original mode, occupation, spinor output, clover leaf, orientation,
thermal arc and Majorana source order is retained analytically. The
complete electric–magnetic interference in (1) is unchanged. The full
Wilson matrix and the original temporal seam remain in the action

\[
S_{\mathrm{total}}=
\beta\sum_p\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
+\tfrac12\lambda^TC D_W(m)\lambda.
\]

The entire linked source is the unchanged expression in PR #221,
comparison equation (1):

\[
\begin{aligned}
&\left(1-\frac{I_2(\beta)}{I_1(\beta)}\right)\sum_x\chi_a^B(x)\\
&\quad-\frac12\sum_{x,i,j}(\gamma_0\gamma_i)_{ab}
\operatorname{tr}_{\mathbf2}\left[T_j\left\{
(U_e-W_e)(V_e^{-1}-W_e^{-1})
-(U_b^{-1}-W_b^{-1})(V_b-W_b)\right\}\right]\lambda_b^j(x).
\end{aligned}
\]

Use the existing readout
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\).
The starting point is exactly PR #221, comparison equation (10):

\[
\begin{aligned}
&\frac{\left|\operatorname{Re}\ell_2\left(
\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
[\text{the entire linked source displayed above}]
\sum_y\chi(0,y)^T\right)\right|}
{N^3Z_Nc_2(t)}\\
&=\frac{2}{15N^3Z_Nc_2(t)}\Bigg|
\operatorname{Re}\ell_2\left(
\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
\sum_{e,k}L_e^k\left\{[\text{the entire linked source displayed above}]
\sum_y\chi(0,y)^T\right\}
\left[\beta L_e^k\sum_p
\left(1-\tfrac12\operatorname{tr}_{\mathbf2}U_p\right)
+\tfrac12\lambda^TC(L_e^kD_W(m))\lambda\right]\right)\\
&\qquad+\frac32\frac{I_2(\beta)}{I_1(\beta)}
\operatorname{Re}\ell_2\left(
\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
\sum_x\chi^B(x)\sum_y\chi(0,y)^T\right)
-\frac32N^3Z_Nc_2(t)\Bigg|.
\end{aligned}
\tag{2}
\]

Here the link sum is over all original links, and \(x_0=t\).
There is one absolute value on the entire residual. The two original
conjugate placements retain their factor one half. The full Wilson
bilinear in (2), together with the two linear sources, is the complete
four-gluino insertion. Neither that term nor the magnetic mixed
pairing is deleted.

The source matching, degree-13 bond integration, Casimir coefficients
and scalar subtraction in the input are not repeated as new results.

## 2. Transfer smoothing needs the correct placement

The transfer calculation proves a spectral commutator inequality. Its
specialization to the original arc lengths is

\[
\left\|T^{(t-2)/2}[U,T]T^{(N-t-2)/2}\right\|_2
\le\frac1{t-1}
\left\|[U,T^{t-1}]T^{(N-2t)/2}\right\|_2.
\tag{3}
\]

Equation (3) is an operator estimate on the complete kinematic space;
it is not the original four-row current norm in (1). Its proof applies
the finite geometric-sum identity in the two spectral
variables of the same positive transfer. It does not assume that a
commutator commutes with the transfer or an ordered source.

The actual linked operator instead contains the adjacent product
\([U_e,T][T,U_e^{-1}]\), its distinct incoming counterpart, the
original boundary-source rows, and the magnetic complement. The
intermediate transfer eigenvalue inside the adjacent product has no
long thermal power. Equation (3) does not provide powers on its two
sides. Moving a power through the source generates the full density
contacts, already present in the original problem.

An exact eight-dimensional auxiliary algebra test retains two nonzero
bond-orientation contributions, both canonical source orders, a
noncommuting one-mode density and both original arc lengths. Its signed
test ratio stays strictly positive for all admitted periods. This
rejects suppression inferred from arc length alone. It is not a
Wilson model, an approximation to the physical gauge integral, or a
counterexample to (2) becoming small in the specified Wilson family.

The proposed good-region bootstrap has a separate placement gap.
Current-normalized plaquette moments for a completed column act at its
outer Hilbert–Schmidt cuts. The native loop factors occur inside its
two-step mark. Translating the entire correlator preserves these
relative positions. A moment for a second completed column would not,
by itself, move its plaquette to the internal mark. Moreover, the
bad-region Cauchy inequality introduces the norm of the linked column,
not its signed pairing with the current. A signed self-absorption is
therefore not justified. The force note states the corresponding
same-cut norm bootstrap as a conditional sufficient route; neither of
its physical premises is proved here. No contraction coefficient for
the complete linked remainder is proved.

## 3. The Casimir comparison retains transverse density derivatives

The all-score anticommutator identity is inherited from
`b08_relative_ordered_20261129/symbol/complete_ordered_source_tangent.md`,
equations (7)–(8). It is not new credit. This continuation tests its
quadratic-Casimir part with the full noncommuting source.

The exact add-and-subtract calculation retains the difference between
the original Bessel score and its quadratic-Casimir part. It leaves
transverse derivatives of

\[
K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}.
\tag{4}
\]

Those derivatives include both the spatial Wilson force and the
complete fermion-density derivative. The incoming and outgoing Lie
brackets have opposite signs. The full nonabelian terms are kept;
a one-generator scalar factorization does not remove them. The
calculation does not replace the exact score by a local symbol.

The inverse-free Berezin equation also does not remove this contact.
At separated supports its differentiated form contains the exact
pairing

\[
\begin{aligned}
&\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
\bigl((L_e^kD_W(m))\lambda\bigr)_a(x)
\sum_y\chi(0,y)^T\\
&\qquad=\frac12\int dU\,d_C\lambda\,e^{-S_{\mathrm{total}}}
\bigl(D_W(m)\lambda\bigr)_a(x)
\bigl[\lambda^TC(L_e^kD_W(m))\lambda\bigr]
\sum_y\chi(0,y)^T.
\end{aligned}
\tag{5}
\]

To prove (5), first use the separated Berezin equation at each fixed
gauge field. Differentiate that zero Berezin polynomial with the
original link derivative, retaining the derivative of its fermion
weight, and only then integrate the gauge field. This proves the sign
and factor one half without differentiating or dividing by a Pfaffian.
The original link derivative in (5) is supported near \(x_0=t\),
disjoint from the opposite current. The full Wilson stencil and both
hopping orientations remain. Any unchanged gauge-only coefficient
may multiply this identity. It contains \(D_W(m)\lambda\), not the
bare \(\lambda\) that occurs in the native force insertion. Replacing
one by the other would require a separate comparison; an inverse at a
singular background is not introduced. The four-gluino term survives.

## 4. Coupling differentiation returns a linked-source response

Differentiate the signed equality underlying (2), before taking
absolute values, at the physical coupling; alternatively vary an actual
set of plaquette couplings while retaining the same mass and fermion
hopping. The derivative of the complete force pairing contains the
derivative of its gauge-force factor as well as the differentiated
weight. Full Haar integration by parts combines those two terms.
Using the already matched two-Casimir identity returns exactly the
derivative of the original linked pairing, with coefficient
\(-15/2\). For a global beta derivative the derivative of
\(I_2(\beta)/I_1(\beta)\) remains as well.

After division by (1), the result still contains the signed connected
response of the linked source and the complete current. It is not a
closed differential equation for \(c_2(t)\) alone. A local gauge
anisotropy changes no fermion hopping, whereas the original force
pairing retains its four-gluino response. Keeping the full product
rule therefore prevents identification of that force pairing with
a current-only gauge response.

This diagnostic is an exact response calculation. It supplies no
pointwise beta estimate and no coupling-window substitute.

## 5. Same-mass alternative and acceptance

The inherited complete separated Ward cancellation gives

\[
\mathfrak m_N(m)=
\frac{\tau_1\partial_0^c c_1-\tau_2\partial_0^c c_2}
{c_1\tau_2-c_2\tau_1}.
\tag{6}
\]

It has not been converted here into a controlled residual at an
admissible mass. All amplitudes in (6) use the same original mass and
coupling. Nonvanishing of the complete current in (1) is not
nonvanishing of its different determinant denominator in (6).

The remaining task is a quantitative bound for the **whole** signed
residual in (2), or another original-Ward argument supplying admissible
same-mass witnesses with the original physical limiting quantifiers.
The contact terms in Sections 2–4 identify what these attempted
comparisons still need to control; they do not add requirements to the
original acceptance criteria.

\[
40.45-40.44=\frac1{100},\qquad
\text{open leaf weights}=\left\{\frac1{25},\frac1{25},\frac2{25}\right\}.
\]

No open leaf is completed. The ledger, criteria, weights and both
assessments remain unchanged. The full interacting \(N=36\) integral
has not been executed.

## Evidence and attribution

The component proof notes and exact checkers are:

- [Thermal-cut placement and conditional bootstrap](force/thermal_cut_bootstrap_diagnostic.md):
  [checker](force/verify_thermal_cut_bootstrap.py) and
  [receipt](force/thermal_cut_bootstrap_checks.json), three exact groups.
- [Quadratic-Casimir transverse contacts](casimir/quadratic_casimir_transverse_contact.md):
  [checker](casimir/verify_quadratic_casimir_transverse_contact.py) and
  [receipt](casimir/quadratic_casimir_transverse_checks.json), three exact groups.
- [Complete coupling-response diagnostic](residual/coupling_response_nonclosure_diagnostic.md):
  [checker](residual/verify_coupling_response_nonclosure.py) and
  [receipt](residual/coupling_response_nonclosure_checks.json), one exact group.

The author checks passed \(3+3+1=7\) exact groups. Their finite checks
audit the specific identities they execute; they do not prove uniform
Wilson estimates. The transfer fixture includes periods 36 and 39;
neither is an execution of the original interacting integral.
The input audit and separate nonauthor internal AI acceptance review
are in `reviews/`. Internal AI review is not external human refereeing
or formal proof certification.

Scientific authors are `/root/force_signed_comparison`,
`/root/force_casimir_comparison` and `/root/ward_same_mass_residual`;
integration and synthesis are by `/root`. The original one-mode
transfer diagnostic was derived by `/root/ward_same_mass_residual` and
extended to two nonzero orientations and a noncommuting source density
by `/root/force_signed_comparison`. The distinct reviewer is
`/root/force_acceptance`.

The source registry pins 43 immutable inputs, including the three
ordered-source and response references added to the initial input audit.
The assembled read-only command is

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_force_current_20261129/verify_packet.py --replay
```

The manifest and separate review record exact file hashes. Receipt
writes are intercepted during assembled replay. The runner verifies
all scientific inputs and frozen packet files without repository writes.
Publication and hosted validation must report the exact submitted
commit. No unpublished or parallel-lane result is used as evidence.
