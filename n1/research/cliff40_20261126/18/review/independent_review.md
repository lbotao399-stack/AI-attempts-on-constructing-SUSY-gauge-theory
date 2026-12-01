# Independent review: Cliff40 task 18 / Issue #152

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, distinct agent
/root/cliff_task_audit. Author: /root/terminal_normalization.
Review date: 25 November 2026 UTC. This is an internal AI review by a
separate agent in the same model family, not external human refereeing or
Lean verification.

Main input: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`.
Acceptance pin: `b1ad828db63243a62941cc7416fe970710ffc654`.
Reviewed scope: all seven frozen files in
`n1/research/cliff40_20261126/18/`.
The companion receipt identifies every reviewed byte by SHA256 and Git blob
SHA1. The reviewer read the full analytic proof, imported transfer theorem,
source conventions, verifier, final README and continuation, and separately
executed the frozen verifier.

## Decision

**Accept the bounded signed-terminal theorem on the explicitly admitted
endpoint class.** The endpoint class is demonstrably nonempty and retains
the actual compact Wilson regulator. Admission of the same tuned
interacting histories is still unproved. Complete C18 and the official
Wilson–Majorana construction score are unchanged; the score stays 40/100.

## Analytic findings

1. **Correct reference and gaps.** The proof uses the entire W4
   \(D_{0,1}\) continuum-blocked reference, not the bare Wilson operator.
   Positivity and unit total mass of its continuum-image weights give
   \[
   \|D_{0,1}^{-1}\|\le\tfrac12+L_p/\pi,\qquad
   \sigma_{\min}(D_{0,1})\ge(\tfrac12+L_p/\pi)^{-1}.
   \]
   Its accretivity is the distinct bound
   \(\operatorname{Re}D_{0,1}\ge
   \tfrac12(\tfrac12+L_p/\pi)^{-2}I\).
   The full momentum product has exponent \(-3\), retaining the three
   adjoint colours; the determinant has exponent \(-6\).
   Quaternionic reality and an accretive homotopy fix the positive
   normalized Pfaffian sign independently of taking a square root.

2. **Connected-log inputs and normalization.** The complete row sum is
   bounded by \(\sqrt{12V}(\tfrac12+L_p/\pi)\). With the displayed W5
   internal radius and rooted norm, the convergence majorant is at most
   \(2\varepsilon\sqrt{12V}\). The resulting real scalar logarithm gives
   \(e^{-2V\varepsilon}\le\langle e^{-W}\rangle\le e^{2V\varepsilon}\).
   The good-set criterion rebases the *entire* quadratic difference
   \(D(U)-D_{0,1}\) into the soul before applying this statement.
   Its hypotheses are unnormalized body and complement bounds, not
   assumptions about a measure normalized by the unknown signed
   partition. The exact scalar relation is
   \[
   Z_{\rm raw}(\eta)=e^{v_{N,p}}\operatorname{Pf}(C)\widehat Z(\eta).
   \]
   The given vacuum coordinate is not selected after observing the
   unknown partition.

3. **Holonomy obstruction and singular coefficients.** The temporal link
   \(\exp[i\pi\sigma_3/(2L_p)]\) has identity plaquettes and Polyakov loop
   \(i\sigma_3\). Its charged adjoint phases cancel antiperiodicity in
   two colour directions, giving eight full-spinor Wilson zero modes at
   mass zero. The allowed October periods obey \(4\mid L_p\); the proof
   handles them. Complementary Pfaffian minors retain saturated source
   coefficients at these zeros. There is no pointwise division by a
   vanishing physical Pfaffian.

4. **Nonempty endpoint class with the actual gauge action.** For mass
   zero, the normalized Wilson Pfaffian is nonnegative on every compact
   field by positive-mass continuation, allowing zeros. With
   \(s=\sin[\pi/(2L_p)]\), \(r=s/16\), the healthy link neighborhood has
   gap at least \(s\), exact Haar mass
   \((r-\sin r\cos r)/\pi\) per link, and gauge action at most
   \(48r^2V\). The lower bound therefore retains all factors:
   \[
   c_{p,0}=e^{-48\bar\beta_p r^2V}
      \left(\frac{r-\sin r\cos r}{\pi}\right)^{4V}s^{6V}>0.
   \]
   All compact fields remain integrated with their original Wilson
   density; no artificial concentrated gauge density is introduced.

5. **Entire nonlinear soul.** The full complementary-minor bound is
   \[
   \left|\int d_C\chi\,e^{-\chi^{\mathsf T}CD\chi/2}\chi_I\right|
      \le\|D\|^{6V-|I|/2}.
   \]
   The resulting *global* coefficient norm is distinguished from W5's
   rooted norm. For \(\|D_W(0)\|\le8\), an entire real gauge-invariant
   soul of global norm at most
   \(\log[1+c_{p,0}/(2\,8^{6V})]\), at radius \(1/\sqrt8\),
   changes the partition by at most \(c_{p,0}/2\).
   The nonzero local quartic is genuine: its exact full coefficient norm
   is \(15V|t|/8\). This supplies a nonempty interior of admitted
   interacting endpoints, not only a source-free Gaussian example.

6. **Stronger signed-mass extension and attribution.** The unperturbed
   thermal-transfer lower bound
   \[
   Z_m\ge(1+m)^{6V}Z_{\rm gauge}\quad(m>-1)
   \]
   and inverse-free minor mechanism are existing inputs from the main
   repository, expressly credited. The reviewer read the original
   transfer proof and its positive-operator assumptions. The new
   calculation extends that bound to the complete nonlinear soul on
   \(|m|\le1/2592\). With operator bound \(20737/2592\), global soul
   budget
   \[
   \log\!\left[1+\frac12
       \left(\frac{2591}{20737}\right)^{6V}\right]
   \]
   at internal radius \(\sqrt{2592/20737}\), the perturbation is at most
   half the imported uniform lower bound. Thus
   \[
   \widehat Z_{m,W}\ge
       \frac12\left(\frac{2591}{2592}\right)^{6V}Z_{\rm gauge}.
   \]
   This argument does not claim pointwise nonnegative Pfaffians for
   negative mass. For \(\beta\le\bar\beta_p\), the explicit bound
   \(Z_{\rm gauge}\ge e^{-12\bar\beta_pV}\) is valid.

7. **Complete source norm.** Every transported original source, radius
   and contact is retained. Once its displayed global norm is at most
   \(M_p\), the same pure-gauge integral cancels in the ratio, giving
   \[
   \|\widehat Z(\eta)/\widehat Z(0)\|_{\rm src}
       \le2(20737/2591)^{6V}e^{M_p}.
   \]
   Source admission is a separate input. The physical-volume dependence
   is explicit, so this is not an infinite-volume estimate. At fixed
   terminal period the constants are independent of the ultraviolet
   cutoff, conditional on the same admitted endpoint parameters.

## Corrections resolved during review

The final text corrects the terminal-period condition to \(4\mid L_p\),
separates raw from canonical Berezin conventions, and explicitly rebases
the good-set Gaussian. It keeps the actual scalar gauge integral rather
than silently normalizing it to one. The positive-mass one-site scalar
check was corrected to
\((m+2)^2[(m+1+\cos\theta)^2+\sin^2\theta]^2\).
The existing transfer lower bound and minors are credited as inputs, with
the new soul/source extension separately identified. No frozen criterion
was weakened.

## Independent replay

Executed from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/18/verify_terminal_normalization.py --check
```

Observed exit code: **0**. Observed result: **PASS**, including byte equality
with both the frozen certificate and complete coefficient table.

- All 49,152 stored internal/source coefficients across six full
  twelve-generator fixtures, including zeros and the singular holonomy
  fixture.
- 24,576 complete exterior/minor identities, 12,288 even-minor operator
  bounds, and 12,288 vanishing odd labels.
- 20,480 normalized source-contact coefficients in the nonsingular
  fixtures; the singular fixture is treated by minors and saturation.
- 24,576 entries of the literal Wilson stencil on the eight zero modes
  of the actual \(4^4\) thermal lattice.
- Full Clifford, charge, reality, scalar Pfaffian, Haar-cap, quartic,
  and signed-mass-budget identities.
- Five negative controls for orientation, uncontrolled signed
  cancellation, a false all-background antiperiodic gap, division at
  singular Pfaffians, and an unpaid complement.

The auxiliary one-site fixtures are correctly distinguished from the
actual allowed \(4^4\) lattice. The analytic all-period and endpoint
statements are not inferred from finite checks.

## Sources and remaining obligation

All seven source-registry entries were independently matched to their
pinned Git blob SHA1 and SHA256 values. These include the full W4 free
family, merged W5 reference and connected-log sources, W2 reality,
existing transfer lower bound, original thermal normalization, and the
October period declaration.

The remaining task is to prove that the same interacting histories from
the trajectory and induction tasks yield the required given vacuum
coordinate, body, whole soul, and complete source norms, uniformly in the
cutoff. The endpoint theorem neither supplies those histories nor proves
C18's all-scale induction. No construction points or additional physical
mass-tuning claim are awarded here.

## Publication markup correction

The product index in equation (10) contained one literal carriage-return
byte. Replacing that markup with `\mathrm{in}` changes no mathematical
statement. Reversing this single replacement reconstructs exactly the
previously reviewed proof SHA256. The certificate changed only its embedded
proof SHA256; all other certificate values and all five other task files
are unchanged. The reviewer then reran the complete `--check` command:
exit **0**, **PASS**, including the refreshed certificate and unchanged
complete coefficient table. The companion receipt records these final
publication bytes. The substantive decision above is unchanged.

Signed: **ChatGPT, GPT-6 Astra Pro, /root/cliff_task_audit**.

