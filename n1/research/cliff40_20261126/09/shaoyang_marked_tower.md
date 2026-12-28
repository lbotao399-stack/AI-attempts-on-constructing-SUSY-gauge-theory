# Separate marked Pfaffian: exact two-step transport and a contact diagnostic

Independent companion to #143/#119; task cliff40-09, Wilson–Majorana, unchanged C15. Human operator: Guo Shaoyang. Author: OpenAI Codex. Existing owners Renko6626 (#143) and Li Botao (#119) remain unchanged. Branch `shaoyang-susy-20261201-07`, base main `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`. Scope: these shaoyang-prefixed companion files only, plus generated research index. First missing estimate: local, supported full marked output admission, not existence of a finite integral.

## Sources and relation to the existing results

Read-only PR #208 head `27a271aa26cf5c5feb1e676c6494c7dd4f698cc9`: `marked_pfaffian_chart.md`, `grouped_noise_score_jets.md`, and the live issue handoff. Read-only #235 head `2130484b4ffcb66a13801dd4f1ea8966e6c2182e`: G36 and G19. Neither open PR is imported as merged acceptance. Main source `a901387556ac578738baa8c5e0c5360bcc865656`, under `n1/research/october_route_20261125/w5_soul_step/conditional_measure/`: `odd_ratio_and_complex_tube.md` (2),(7); `body_gauge/normalized_conditional_gauge_derivatives.md` (3),(6),(7). W1 Berezin Fubini and convolution are in main `n1/research/october_route_20261125/w1_body_soul/` at the base SHA. The original October source used by #208 is `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`; no new claim about its internal chart theorems is made here.

G36 forbids absorbing the coarse-pinned body into the unchanged Rep. The following exact transport uses a lawful pure-gauge Rep only for the pure-gauge density. It does not solve the marked local-activity or quantitative Intake problem. G19's quartic channel is explicitly retained; taking a logarithm and deleting degree four is not part of this construction. #208 already gives single-step marked scalar and finite-order score identities. The contribution here is a full-source two-step transport/jet recurrence, with an actual flat Wilson zero-mode diagnostic for losing the intermediate contact. This is not a new proof of the already known W1 convolution lemma.

## 1. Actual finite-regulator transport, without a modified-body Rep

Let U,V,W be consecutive compact lattice gauge fields with the original thermal geometry, tags and normalized October gauge kernels K1(U,V), K2(V,W). Assume the selected pure-gauge inputs satisfy the original Rep/Intake hypotheses at these two levels. Define

    r1(V) = ∫ K1(U,V) r0(U) dU,
    r2(W) = ∫ K2(V,W) r1(V) dV,
    P1(dU|V) = K1(U,V) r0(U) dU/r1(V),
    P2(dV|W) = K2(V,W) r1(V) dV/r2(W).

Here r0 is the lawful pure-gauge density, never r0 times a Pfaffian. The finite-volume Wilson r0 is positive, the noise is strictly positive and tags sum to one, so r1,r2>0. Calling them lawful *outputs* additionally requires the stated pure-gauge admission; positivity alone is insufficient.

Let Ψ0(U,λ;η,J) be the entire original fermionic factor, with original commuting and odd source tags and interaction. Let B1 and B2 be the literal physically normalized fermion kernels (source (2)), with all original orientations. Define the even-algebra-valued mark

    H1(V,χ;η,J) = ∫P1(dU|V) ∫d_Cf λ B1(χ,λ;U) Ψ0(U,λ;η,J),
    H2(W,ξ;η,J) = ∫P2(dV|W) ∫d_Cc χ B2(ξ,χ;V) H1(V,χ;η,J).       (T)

Then r2 H2 equals the actual two-step full blocked functional, coefficientwise. Proof: substitute the two definitions; r1 cancels exactly, leaving ∫dV dU K2 K1 r0 ∫dχ dλ B2 B1 Ψ0. Berezin integration is coefficient extraction on disjoint even-dimensional spaces and commutes here without a sign; compact integration commutes with the finite coefficient sums. For infinitely many commuting-source coefficients assert this coefficientwise, or require the original absolute weighted coefficient integrability before claiming norm convergence. This is an identity of the actual kernels, not a replacement kernel and not a Markov approximation to the modified law.

For a bare first step, source (7) gives H1=P1[f_m R1], with
f_m=L^(-6Nc) Pf(Cf(D_W+QᵀQ))/Pf(Cf) and R1 the **entire** displayed Schur/source/contact factor. At zero retained/external sources R1=1. Thus h1=body(H1)=P1[f_m]>0 and E1=H1/h1 is the complete normalized first output. At the second step the correct marked integrand is

    h1(V) ∫dχ B2(ξ,χ;V) E1(V,χ;η,J).                            (M)

It is not h1 alone, nor the Gaussian truncation of E1. Taking body after the χ integral uses all χ-degrees, including its quartic and higher coefficients. If h2=body(H2) is nonzero the final normalized source functional is H2/h2. Later positivity/nonvanishing is a separate hypothesis; (T) itself is division-free in fermion bodies and survives saturated sectors. All physical normalization factors in B1,B2 remain.

A fixed-V reference f_m(U#(V)) can cancel in a normalized first-step ratio, as in #208. It cannot be discarded from the unnormalized H1 when used in (T). More generally replacing H1 by c(V)H1 multiplies the entire second integrand by c(V); a W-dependent common nonzero scalar cancels universally from the final ratio; a V-dependent factor can cancel accidentally for special payoffs, but cannot be cancelled as a general transport rule. No claim that such a scalar is a local outgoing activity is made.

## 2. Ordered coarse contacts through the actual tower

For an ordered final-field test list A1,...,Ar set W_b(z)=(1+z_r A_r,b)...(1+z_1 A_1,b)W_b in the squarefree commuting algebra z_i²=0. A denotes the literal colorMat. For each original second-step tag t define

    L_t(z)=βp/2 Σ_b tr([(1+z_r A_r,b)...(1+z_1 A_1,b)-I]
                            W_b prediction(V,t)_b^(-1)),
    N(z)=Σ_t ∫dV likelihood(V,t) noise(prediction(V,t),W)
                  r1(V) exp(L_t(z)) ∫dχ B2 H1.

If B2 has a declared direct W dependence, replace it here by B2(W(z)); the same applies to source transport. Retain those direct jets. For the literal B2 above its gauge argument is V. All masks and U,V data are held in physical coordinates; there is no derivative of a selected chart's hard flag. Let D(z)=body(N(z)), meaning zero ξ,η,J after the χ integral. Define R=N/D only when D_empty≠0. With N_I,D_I the squarefree coefficients,

    R_empty=N_empty/D_empty,
    R_I=(N_I − Σ_{∅≠J⊆I} D_J R_(I\J))/D_empty.                (J)

This retains every denominator response and every ordered same-bond contact. Proof: compare coefficients in D R=N. For example the z1 z2 coefficient of L contains tr(A2 A1 W prediction^-1); commuting A1,A2 is invalid. The jet identity is exact at every fixed finite order, no all-order radius or Hit bound is inferred. Apply the same construction before either integration in (T): linearity gives the identical N_I and D_I. In particular intermediate normalization can be used only if its h1 factor is restored as in (M).

## 3. Actual flat periodic zero-mode witness: intermediate contact is observable

Use bare free Wilson fields U=V=I, **periodic fermions**, centered odd blocks L≥3, torus sides divisible by L². This is a deterministic physical-kernel diagnostic, not the antiperiodic thermal case or a counterexample to the gauge-integrated W5 theorem. In normalized constant Fourier modes Q1=Q2=1: the L^-2 block weights sum over L^4 sites and the normalized fine/coarse constant vectors supply the remaining factor L^-2. All nonzero alias momenta into the coarse constant mode have zero cell sum. The flat Wilson matrix on this mode is m I_12. Thus the constant mode decouples exactly; the other modes contribute a source-independent prefactor which cancels in the normalized retained constant-mode response.

The first step produces physical precision d1=Lm/(1+m). The second produces

    d2 = L d1/(1+d1) = L²m/[1+(L+1)m].                         (Z)

Its zero-mode scalar multiplier (product of the two mode factors) is
L^-12 [1+(L+1)m]^6. This is a factor in the Fourier decomposition, not the full lattice Pfaffian.

Replacing the composed kernel by a fresh normalized direct-ratio L² kernel instead gives d_direct=L²m/(1+m). For every nonzero positive m the discrepancy is

    d_direct − d2 = L³ m²/[(1+m)(1+(L+1)m)] > 0.

At L=3,m=1/216 (inside the first bare window 1/108), d1=3/217, d2=9/220, d_direct=9/217, discrepancy=27/47740. The direct-ratio-nine comparison here uses flat positive-m invertibility, not its much smaller sufficient all-compact signed-mass window. The same discrepancy also holds at m=1/58320, inside that window. The generated first constant-mode d1 is positive; no claim that the entire generated operator is a later bare Wilson input is needed. This is an exact retained quadratic coefficient of the physical normalized fixed-field functional. It refutes a contact-reset implementation of separate marking, not lawful separate marking itself. It is consistent with W1's existing convolution correction. At m=0 both precisions vanish: that negative control alone would miss the error.

A second forbidden shortcut is to transport just the scalar h1, replacing E1 by 1. In this sector that sets d1 to zero in the second Berezin integral and gives d2=0, instead of 9/220. This is why even a correct separately tracked scalar Pfaffian is not a complete next-step mark.

## 4. What this does and does not settle

(T) is an exact finite-regulator full-source coarse identity on the actual pure-gauge conditional laws, and (J) supplies its finite ordered contact bookkeeping. It is not the supported chart identity and quantitative prices requested for full #143 acceptance. Missing: local marked primitive representation for all coefficients, original physical radii, rough-cover relative normalization, complete interaction and moving-source invoices, and uniform changing-calendar next-input admission. #144's connected summation is separate. The actual periodic zero-mode negative controls establish neither a thermal obstruction nor a failure of the complete construction. No Lean proof was built; all formal status is unverified. No registry, criterion, ownership, or scientific assessment is changed.

Verification and separately attributed review are in the companion receipt and review files. Mathematical derivation and finite tests are distinct evidence.

## 5. Reproduction record

On the stated base, executed with Python 3.14.7 (standard library only):

```sh
python3 -I -B n1/research/cliff40_20261126/09/shaoyang_verify_marked_tower.py
python3 -I -B docs/maintenance/research_index.py
python3 -I -B coordination/manage.py check
```

The script output is committed verbatim as `shaoyang_marked_tower_receipt.json`: PASS, eight exact exterior full-source cases, 126 quotient coefficients, four-coefficient finite disintegration agreement, and all five negative controls detected. The exterior cases use L=9,25 so sqrt(L) is rational; they exercise a canonical two-generator block with two fine source generators, including mixed and source-only contacts. They are sign/contact algebra controls, not a twelve-component lattice computation. The twelve-dimensional mode formula is six canonical skew pairs with the inherited normalized C orientation. The L=3 witness and the additional ratio-9 admitted-mass control m=1/58320 are checked with exact Fractions. The mass-zero retained precision agrees for a reset kernel, while its source-only contact still disagrees; agreement at mass zero is consequently not a full-source check.

The index generator reported 104 directories. Coordination reported `Coordination check passed: 39 tasks, 21 PR snapshots, pinned assessment intact. No scientific proof certification.` No numerical Haar quadrature, GPU work, Lean compilation or all-volume test was performed. An initial `import sympy` probe failed because SymPy is absent; no dependency was installed. The first verifier run exposed a missing dictionary key for an exactly zero mass-zero coefficient; the sparse-polynomial lookup was corrected to return zero, and the entire verifier was rerun successfully. These are implementation observations, not failed physical conjectures.

Signed author: OpenAI Codex under Guo Shaoyang's explicitly authorized independent research line. The companion review identifies the separate AI reviewer; it is not external human review. Next step: connect the exact H1,H2 marks to actual primitive support/cover invoices without resetting E1 or its reference factor. No request to close #143 or #119.
