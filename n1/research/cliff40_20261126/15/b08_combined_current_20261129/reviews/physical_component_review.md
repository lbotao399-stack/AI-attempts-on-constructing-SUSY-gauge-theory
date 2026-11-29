# Independent review of the physical gauge-charge reduction

29 November 2026, UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, /root/combined_acceptance.
This is nonauthor internal AI review, not external human refereeing or formal proof certification.

**Decision:** accept the exact physical-block reduction in [complete_physical_charge_blocks.md](../physical/complete_physical_charge_blocks.md) within its stated scope. It exposes the charged transfer comparisons in the actual linked mark. It proves no signed relative bound and closes no existing scored leaf.

## Analytic checks

The normalized Haar average of the inherited full gauge action is the original physical restriction. The dimension factors in the charged averages are three for an adjoint at the gluino site and four for fundamental charges at two distinct link endpoints. Orthogonality selects the stated irreducible representations and retains their entire multiplicity spaces. Since the full transfer and density commute with the gauge action, these are exact operator selections of the original gauge-and-Fock problem.

For the annihilator order, the right commutator acting on a physical input has one fundamental charge at each original endpoint. The fundamental-pair average therefore acts as its identity. After the left commutator and the original auxiliary color trace, the remaining tensor is adjoint at the gluino site; its adjoint average is likewise an identity. The canonical row keeps its exact density half-conjugations. These facts establish equation (4) without moving that row through the interacting transfer. They apply separately to the outgoing and incoming link orders.

I checked the creator equation (5) by taking the adjoint of equation (4). The charged averages are selfadjoint, each pair of transfer commutators reverses to itself, and the half-conjugated annihilator becomes the stated half-conjugated creator. The original color generator is antihermitian, so the same minus sign occurs on both sides. Moving this fixed numerical matrix inside the auxiliary color trace uses no cyclicity of a charged operator in the physical thermal trace. Both outer physical restrictions survive.

The creator can first produce an adjoint charge, so the next fundamental link admits both terms of

\[
\mathbf2\otimes\mathbf3=\mathbf2\oplus\mathbf4.
\]

The four-dimensional spin-three-halves component is not asserted to vanish at this intermediate stage. It cannot return to a singlet through the final fundamental link; equivalently, equation (5) follows only with the complete physical output retained. Thus the proof does not silently discard a charged excursion.

Equation (9) is the exact commutator expansion between the physical, fundamental-pair and adjoint blocks. Its two differences compare distinct transfer sectors. The uncontracted positive square consequently does not become a signed positive current pairing after the source and color contraction. No spectral ordering between those charged blocks is established.

I also reviewed the final equation (9a), which places the complete normalized central source between two fundamental-pair filters. The right filter follows from the original physical input and the left filter from its adjoint at the complete physical output. Neither step moves the source. The correctly normalized central source introduces no extra remainder; identifying it with the unchanged boundary-conjugated row would instead require the explicit density contact in the companion transfer proof. The component digest below includes this compatibility addition and its corrected explanation.

Restoring the original Clifford/site/color sums, Majorana dictionary, factor minus one half and complete magnetic complement reproduces the entire linked mark. Every full density and source coefficient remains. Both original thermal arcs, both conjugate source placements with their half-average, and electric/magnetic interference remain in the same pairing with

\[
N^3Z_Nc_2(t)=
\sum_a\left\|
T^{(t-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
T^{(N-t-2)/2}
\right\|_2^2.
\]

This equality holds at the prescribed point \(\beta_N=4\log N\), with no coupling average. The remaining problem is a signed comparison of the complete charged transitions and magnetic term against that denominator.

## Exact finite checks and correction

I read the entire verifier. Its Haar moments are exact rational moments on the unit quaternion sphere. The four groups check character normalization, both endpoint representations, the nonzero spin-three-halves component before final output, and its annihilation by the exact fundamental-return intertwiner.

During review I identified that the endpoint tensor fixture used a unitary inverse matrix where a represented contragredient matrix was intended. The author changed it to the complex-conjugate fundamental representation, explicitly documented the convention and reran all four groups. The written operator proof was unchanged.

I then independently replayed the corrected verifier with Python isolated/no-bytecode flags. The single receipt write was intercepted, and its generated text matched the stored receipt byte for byte. Proof, verifier and receipt digests were unchanged before and after replay. The checked intermediate spin-three-halves vector has squared norm \(2/3\), so its nonvanishing test is substantive.

All **four** primary groups passed. The independent replay adds zero primary groups. These are finite representation checks; the actual operator identities rest on the covariance and adjoint arguments above. No Wilson mode truncation or physical gauge integration is represented by the fixture, and the full interacting \(N=36\) integral was not executed.

The three scientific digests are frozen in [physical_component_review.json](physical_component_review.json). Operational metadata and later integration are outside this component freeze. The score remains \(1011/25=40.44\); no \(1/100\) increment or other new credit is justified by this component.

