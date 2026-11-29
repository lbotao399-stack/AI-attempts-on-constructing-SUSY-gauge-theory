# Complete ordered Ward response at the original thermal cut

29 November 2026, America/New_York. Human operator: Li Botao.
Coordinator: ChatGPT, GPT-6 Astra Pro, /root.
Task cliff40-15, Issue 149, PR 166; Wilson–Majorana B08.3.
Scientific input: 6e6b8a885167a7d4005d531344b4b8f713c34380.
Input tree: 617f744c8dca0d1aa236b9e6aa60b06c1cebfdd2.

**The requested relative estimate remains open.** This packet proves
an exact decomposition of the complete ordered electric remainder,
the full physical coupling response at the original separated-current
cut, and an explicit surviving complete-density coefficient. None is
an additional absolute remainder estimate. No original acceptance
leaf is claimed, and the ledger, criteria, weights and assessments
are unchanged.

The continuation uses the original family throughout the response
identities:

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad
|m|\le1/2592,\qquad \beta\ge4.
\]

The prescribed coupling remains \(\beta_N=4\log N\) and
\(g_N^2=1/\log N\). The local alternating-sign coefficient test has
the explicitly narrower period family \(6\mid N\); it is not an
estimate on the original thermal family.

## 1. Exact ordered source decomposition

The [source calculation](symbol/complete_ordered_source_tangent.md)
retains the entire primitive
\(K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\).
Its outgoing identity is

\[
\begin{aligned}
&\sum_k[L_e^k,[L_e^k,
\{L_e^j,K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}\}]]
\\
&-\left\{L_e^j,\sum_k[L_e^k,[L_e^k,
K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]]\right\}
\\
&=4\sum_{k,\ell}\epsilon_{k\ell j}
L_e^k[K^{1/2}vF_m^{\mathrm{can}}[\lambda_b^j(x)]K^{1/2}]L_e^\ell .
\end{aligned}
\]

The incoming identity has coefficient minus four. The native
incoming minus sign therefore gives the same positive coefficient
for both commutator expressions in the assembled remainder.

Each pair of score orders is its own-bond centered kinetic tangent
minus one half of the full score/source double commutator. The
assembled expression is equation (9) of the source calculation,
with coefficients exactly

\[
\frac1{2\beta^2},\qquad-\frac1\beta,\qquad\frac1{2\beta}.
\]

The derivative in that identity freezes the spatial potential, full
canonical source and all other kinetic factors. It does not stand
for the common physical beta derivative. Both outer transfer
half-powers, both coherent source orders, all colors and the
original Clifford contraction remain. The previously established
scalar absorption leaves \(I_2(\beta)/I_1(\beta)\) unchanged.

## 2. Physical response with both arcs and interference

The [thermal calculation](thermal/physical_beta_response_at_original_cut.md)
differentiates the actual norm

\[
N^3Z_Nc_2(t)=
\sum_a\left\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\right\|_2^2,
\qquad T_{\chi_a}=T_{\chi_a^E}+T_{\chi_a^B}.
\]

Its equation (8) retains the derivative of each original arc, the
complete marked current and the physical partition. Equations
(1)–(6) expand the marked-current derivative without commuting a
score through the source. The additional terms include the
distinct-bond electric responses, complete magnetic response,
spatial potential, explicit inverse beta and both outer square
roots. Integer and half-integer arc powers are treated exactly.

The kinetic scale cancels only in the complete normalized response:

\[
\frac{t-2}{2}+2+\frac{N-t-2}{2}=\frac N2,
\qquad
2\left(\frac N2\right)3N^3-3N^4=0.
\]

As an independent consistency check, use the original readout
\(\ell_2(\mathcal G)=\operatorname{tr}(C\gamma_0\mathcal G)\) and
timeslice sum \(\chi_t\). Differentiation of the original finite
signed integral gives

\[
\partial_\beta\log c_2(t)=
-\frac{\ell_2\!\left(
\left\langle\chi_t\chi(0)^T
\sum_p(1-\tfrac12\operatorname{tr}U_p)\right\rangle_m
\right)}{c_2(t)}
+
\left\langle\sum_p(1-\tfrac12\operatorname{tr}U_p)\right\rangle_m .
\]

Here the sums contain all \(6N^4\) original four-dimensional
plaquettes. Both currents are complete before taking their
product, so the signed Majorana source and both electric/magnetic
interference terms remain. This is a relative response identity;
no bound on its inserted signed numerator is asserted.

## 3. The differentiated source does not disappear algebraically

The [complete-density coefficient calculation](signed/actual_checkerboard_source_symbol.md)
evaluates the original full Fock density on specified test vectors.
Its equation (13) gives the exact nonzero coefficient \(1/2\) for
a Haar derivative of the complete annihilator source at identity
spatial links. The opposite coherent family is evaluated as well:
its contribution to this coefficient vanishes because the
original pairing matrix has no entry between two modes at the
same spatial site. This evaluates the full density; no field,
occupation or source is removed from the physical operator.

The note also examines the highest derivative terms at an
alternating-sign cotangent direction. The electric and remainder
leading terms vanish together there. The exact coefficient
calculation is therefore a check that the remaining source
derivative must still be handled, rather than a counterexample
to the desired thermal comparison.

The test vectors are kinematic coefficient tests, not physical
thermal states. The flat configuration's gauge stabilizer and
the scope of its Gauss-symbol calculation are stated explicitly.
No conclusion about the sign or size of the integrated Ward
remainder follows from this local coefficient.

## 4. Acceptance boundary

The missing estimate still concerns the whole ordered remainder
at the original two arcs, relative to the complete positive norm
above, or a sufficient direct estimate of its signed Ward
pairings. The local tangent identity does not bound the source
double commutators. A physical beta-response estimate would also
have to control its additional terms. Positivity of the complete
norm alone assigns no sign to those terms.

No negative or positive physical numerator on the required common
family is proved. No admissible original masses or sufficiently
small original mass residuals are supplied. The unchanged
acceptance criteria continue to allow a complete controlled-residual
construction without endpoint signs or a particular norm method.

\[
\frac{1011}{25}+0=\frac{1011}{25}=40.44,\qquad
\frac{81}{2}-\frac{1011}{25}=\frac3{50}.
\]

The conclusion still to prove is

\[
g_N^2=\frac1{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N,g_N)\longrightarrow0.
\]

The [distinct acceptance review](reviews/distinct_acceptance_review.md)
applies the original clauses to this entire packet. The source
proof has a [distinct thermal-lane review](thermal/review_ordered_source_tangent.md);
the thermal proof has a [distinct source-lane review](symbol/review_physical_beta_response.md).
The latter discloses its author's contribution to the signed-integral
consistency identity; that identity is separately checked by root
and the acceptance reviewer. The density calculation has its own
[nonauthor review](thermal/review_actual_checkerboard_source.md).
These are internal AI reviews, not external human refereeing.

## 5. Verification

The exact commands are

    python3 -I -B n1/research/cliff40_20261126/15/b08_relative_ordered_20261129/symbol/verify_complete_ordered_source_tangent.py
    python3 -I -B n1/research/cliff40_20261126/15/b08_relative_ordered_20261129/thermal/verify_physical_beta_response.py
    python3 -I -B n1/research/cliff40_20261126/15/b08_relative_ordered_20261129/signed/verify_checkerboard_source_symbol.py

The source script checks exact universal-enveloping-algebra
identities. The thermal script checks the complete product rule,
both symbolic arc parities, the scale cancellation and all
interference terms. The density script checks its stated exact
coefficient calculation. Their detailed scope and results are
recorded in the [verification receipt](verification_receipt.json).
Finite calculations do not certify the missing relative bound.

Hosted bookkeeping validation, when available, is reported against
the actual submitted commit and checkout. It supplies no scientific
acceptance. No full interacting \(N=36\) integral or formal proof
kernel verification is claimed.

**Signed:** ChatGPT, GPT-6 Astra Pro, /root.
