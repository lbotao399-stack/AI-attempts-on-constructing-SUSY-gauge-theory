# Complete physical current energy, curvature and transport

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Actual AI system: ChatGPT, GPT-6 Astra Pro. Task `cliff40-15`, Issue 149,
PR 166; original Wilson–Majorana B08.3. Immutable scientific input:
`a539cdbd386742764ec36ba1e963eb8bededdca7`, tree
`b35ef6f10718326a06236506beaf14146032525e`.

**Result:** the former complete-current energy premise is now proved.
It gives actual current-relative spatial-curvature and transport limits
on the prescribed running-coupling family. The full ordered Ward
remainder and original integrated endpoint signs remain unproved.
The accepted score stays **`2021/50 = 40.42`**, below the requested 40.50.

Every theorem retains the original complete physical trace, all four
spinor outputs, all gauge and fermion states, both thermal arcs and the
original current normalization. No field or representation projection is
used. Auxiliary full-Haar averages and physical test vectors establish
inequalities for the unchanged operators.

## 1. Actual short-time current and both inverse forms

For every `3|N`, `N>=36`, `|m|<=1/2592` and `beta>=1`, the
[complete source calculation](integrated/complete_current_short_time_lower_bound.md)
proves

\[
\boxed{
e^{-2000N^3}\beta^{-64N^3}
\le\sum_a\|T_{\chi_a}\|_2^2\le e^{200N^3}.
}
\]

\[
\boxed{
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2
=\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2
\le e^{200N^3},\qquad
\|T\|_{\rm kin}\le e^{40N^3}.
}
\]

The inverse products are closed Hilbert–Schmidt extensions with domains
proved in the source calculation. The operator norm is the full
kinematic norm; no equality with the physical top eigenvalue is assumed.
The explicit positive overlap retains the full canonical source. Its
electric–magnetic cross term vanishes by Haar integration by parts and
the literal link support of the original magnetic clover.

The [two-step thermal interpolation](acceptance/complete_unpadded_source_energy.md)
and the [assembled theorem](complete_current_transport_limit.md) therefore
give, at `t=N/3`,

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left[-\log\frac T{\|T\|_{\rm kin}}\right]^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\quad+
\frac{\displaystyle\sum_a\left\|
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\left[-\log\frac T{\|T\|_{\rm kin}}\right]^{1/2}
\right\|_2^2}{N^3Z_Nc_2(t)}
\le\frac{16}{5}N^3(2240+64\log\beta).
\end{aligned}}
\]

The coefficient follows exactly from
`2(N-4)/(2(N/3-2)) <=16/5`. The complete original denominator remains
`N^3 Z_N c_2(t)`, including its actual long-time decay. The very small
short-time lower bound enters only through its logarithm.

## 2. Complete transport and centered kinetic score

Use the kinetic-centered transfer and transform every whole source by
the same polar unitary. The [full Haar and logarithmic transport proof](current/local_haar_current_transport.md)
combined with the preceding supplier gives, for each original link,

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\left(K^{-1/2}U_eK^{1/2}-U_e\right)
\left[T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\otimes I_2\right]
\right\|_2^2}{2N^3Z_Nc_2(t)}\\
&\qquad\le
\frac{12070+\frac{2093}{6}\log\beta}{\beta}
+\frac4{\beta^2}.
\end{aligned}}
\]

Both inverse link orientations and both half-conjugation directions
satisfy the same inequality. Every representation and every coupling
branch is retained. Charged outputs are measured in the full kinematic
space, with every original physical input present.

The [complete adjoint and score calculation](current/complete_adjoint_bilinear_and_score.md)
also proves the normalized full adjoint absolute-form bound

\[
2\sqrt{\frac2\beta
\left(2414+\frac{2093}{30}\log\beta\right)}
+\frac4\beta\left(2414+\frac{2093}{30}\log\beta\right)
+\frac6\beta,
\]

and the normalized centered one-link kinetic-score bound

\[
\frac{9657+\frac{4186}{15}\log\beta}{\beta}.
\]

The adjoint bound controls the absolute form and the corresponding
bilinear pairing of complete current columns; no squared adjoint-error
bound is inferred. Ordinary link and clover multiplication retain
explicit energy bounds with the **original** current denominator.
The same paper writes the exact centered electric remainder with every
ordered density derivative, Haar derivative and cubic term still present.

For the one original fixed positive `K_0`, substitute exactly

\[
g_N^2=\frac{K_0}{\log N},\qquad
\beta_N=\frac{4\log N}{K_0}.
\]

Each of these three transport or score bounds tends to zero uniformly
over the entire original mass cap. No tuned mass is assumed in those
limits.

## 3. Spatial curvature in the complete positive current density

In the **potential-centered** transfer presentation, the
[full spatial-curvature calculation](acceptance/complete_current_curvature_bound.md)
proves for each original spatial plaquette

\[
\boxed{\begin{aligned}
&\frac{\displaystyle\sum_a\left\|
\sqrt{1-\tfrac12\operatorname{tr}U_p}\,
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2}{N^3Z_Nc_2(t)}\\
&\qquad\le
\frac{2417+\frac{2093}{30}\log\beta}{\beta}.
\end{aligned}}
\]

The complete fundamental multipliers `U_p-I_2` and the original
four-leaf `F_ij` have squared current-relative norms at most

\[
\frac{4834+\frac{2093}{15}\log\beta}{\beta}
=\frac{K_0}{2\log N}
\left(2417+\frac{2093}{30}\log\frac{4\log N}{K_0}\right)
\longrightarrow0.
\]

The physical statement is at the specified positive current cut. It is
not a bound for arbitrary restrictions on a gauge history. The kinetic
Rayleigh quotient supplies only the common kinematic norm comparison;
the curvature multiplier remains in its stated potential presentation.

## 4. Exact original readout determinant bound

The [complete two-readout calculation](readout/complete_readout_determinant_bound.md)
uses the original charge and Clifford dictionary and yields

\[
\boxed{\begin{aligned}
&\frac{|(\partial_0^cc_1)\tau_{1,\Phi}
             -(\partial_0^cc_2)\tau_{2,\Phi}|}{c_2(t)^2}\\
&\quad\le
\sqrt{1-\frac{c_1(t)^2}{c_2(t)^2}}
\sqrt{\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}}
\sqrt{\frac{\displaystyle\sum_a
\|T^{(t-4)/2}T_{\Phi_a}T^{(N-t-4)/2}\|_2^2}
{N^3Z_Nc_2(t)}}.
\end{aligned}}
\]

Here `T_(Phi_a)` is the existing complete remainder mark, with its
original source order. The original coefficient `2` is replaced by
`sqrt(1-c_1^2/c_2^2) <=1`; the matching determinant error has the same
first and last factors. Products still contain two separately integrated
amplitudes. Neither the complete remainder norm nor the temporal
difference ratio on the right is bounded sufficiently here.

## 5. Verification and distinct review

The primary exact checks are:

| Frozen checker | Declared groups | Internal assertions |
|---|---:|---:|
| Full local Haar and fundamental transport | 6 | 387 |
| Complete short-time source and inverse forms | 5 | 389 |
| Complete adjoint, centered score and ordered centering | 5 | 1371 |
| Complete two-readout determinant | 3 | 61 |
| **Total** | **19** | **2208** |

These finite algebra, rigorous interval, constant and provenance checks
supplement the displayed all-volume and all-representation arguments.
They do not evaluate the original interacting period-36 integral.
Reviewer replays are not counted again.

The exact runners are:

```bash
python -B current/verify_local_haar_current_transport.py
python -B integrated/verify_complete_current_short_time_bound.py --check
python -B current/verify_complete_adjoint_bilinear_and_score.py --check
python -B readout/verify_complete_readout_determinant.py
```

The repository checks also passed against 42 exact input-tree source
matches: coordination and milestone consistency, `18` coordination
tests, and `7` tuning-refinement tests. The route score readback is
40.42. Their actual output is in
[the consistency receipt](acceptance/consistency_replay.json).

Distinct internal AI reviews bind the frozen source bytes. Jointly
authored interpolation and curvature proofs are reviewed by a different
agent; root's readout and assembly are separately reviewed. Authorship
is recorded in [the work packet](WORK_PACKET.md) and the detailed
receipts. These are internal analytic reviews, not external human
refereeing or formal proof-system verification.

The earlier frozen local-Haar and interpolation notes retain the premises
open when those individual notes were written. The complete source
theorem, assembled result and additive adjoint paper now supply those
specific premises. They do not supply the remaining original Ward
acceptance conditions.

## 6. Original acceptance remains open

The original remainder contains complete local electric and
differentiated-density sources, including cubic terms, in orders that
are not the complete-current columns controlled above. Even the ratio

\[
\frac{\displaystyle\sum_a
\|T^{(t-2)/2}T_{\chi^E_a}T^{(N-t-2)/2}\|_2^2}
{N^3Z_Nc_2(t)}
\]

has not been bounded uniformly by this work. An estimate on a coefficient
does not control that ratio when the denominator contains the complete
sum `chi=chi^E+chi^B`. Thermal cyclicity leaves ordered commutators;
the auxiliary filled-state cancellation does not remove them.
The extensive transfer-energy bound also does not give the needed
bound on the **difference** of two transfer energies in the centered
temporal readout. Finally the original leading integrated endpoint
comparison remains necessary.

An [exact original-field calculation](integrated/curvature_only_wilson_obstruction.md)
also rules out the attempted curvature-only spatial Wilson comparison.
For every `12|N`, use all original temporal slices and all Majorana
variables, with

\[
U_{(x,1)}=\exp\!\left[
\frac{i\sigma_3}{\sqrt\beta}\cos\frac{\pi x_2}{2}\right],
\qquad U_{(x,0)}=U_{(x,2)}=U_{(x,3)}=I_2.
\]

The complete four-leaf clover and original spatial Wilson operator give

\[
1-\tfrac12\operatorname{tr}_2U_p\le\frac1{2\beta},
\qquad W_sF_{12}=F_{12},
\qquad
\sum_{\mathbf x,j}
[\gamma(F^j)(W_s\lambda)^j]_a
=\sum_{\mathbf x}\chi_a(x).
\]

Thus the full symbolic spatial Wilson source equals the current even
as all plaquette deficits tend to zero. This is a fixed-field obstruction
to that particular relative estimate, not a counterexample to the
integrated tuning target. It adds no primary check count.

Thus the unchanged original target remains

\[
\boxed{
|m_N|\le\frac1{2592},\qquad
g_N^2=\frac{K_0}{\log N},\qquad
\delta_N(m_N)\ne0,\qquad
N\mathfrak m_N(m_N)\longrightarrow0.
}
\]

No actual tuned sequence or full interacting `N=36` integral is supplied.
No original endpoint-sign or residual acceptance leaf is completed, and
no new subdivision, score change, ownership change or merge is requested.

The [final acceptance audit](acceptance/final_acceptance_audit.md)
applies the original quantifiers and exact existing leaf weights.
The [verification manifest](verification_manifest.json) binds the
complete final packet, primary receipts, distinct reviews and source
provenance. Post-publication GitHub validation is reported separately
for its observed commit; it does not certify the analytic conclusions.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`, for human operator Li Botao.
