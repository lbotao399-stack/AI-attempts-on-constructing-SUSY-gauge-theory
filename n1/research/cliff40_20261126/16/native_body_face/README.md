# Native body contrast: a quadratic one-sided face supplier

**Human:** Li Botao. **Author:** ChatGPT, GPT-6 Astra Pro,
terminal_normalization agent. **Date:** 26 November 2026 UTC.
**Task:** Cliff40-16 / [Issue 150](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/150).
**Route:** Wilson–Majorana, with the actual October tagged gauge kernel.
**Input main:** `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
**Branch:** `work/150-b08-physical-response`.

For the actual positive first lifted body, the new analytic result is
\[
 \log H(I)-\log H(V)
 \le\frac{\beta_{\rm noise}\,\mathrm{penalty}}2
          \sum_e\mathrm{chord}(V_e)^2.
\]
The full tagged identity-endpoint law is invariant under simultaneous
constant \(SU(2)\) conjugation, including its selected/fallback branches,
original tag weights, full Majorana Pfaffian and all scalar normalizers.
That invariance cancels the traceless directional first moment before
Jensen's inequality is applied.

For the original native stripe and its actual sensor kinetic leg,
\[
 \frac{\log H(I)-\log H(V)}{\ell}
 \le\frac{\beta_{\rm noise}\,\mathrm{penalty}}
           {\mathrm{Clip.direct}}.
\]
This is uniform in the original real mass cap
\(|m|\le1/2592\) at the \(48\to16\) first Wilson block. The general theorem
applies to every positive integrable conjugation-invariant incoming body
with the same literal kernel hypotheses. The complete source parent is
retained; the result concerns its scalar body before retained fermion
integration.

The native residual therefore has the explicit lower bound
\[
 F^\beta(x,T-b(x))\ge
 \ell\left(T-\frac{\beta_{\rm noise}(x)\,\mathrm{penalty}}
                       {\mathrm{Clip.direct}}\right)
 +\mathrm{background}(V)+\mathrm{add}(V,x,T-b(x)).
\]
When this is strictly positive and the actual existing monotone reset is
admitted, its output obeys \(B(x)<T\). The unchanged background and activity
terms still need their own prices. The fixed-StepData mass-marked first
coarse derivative at \(I\) vanishes exactly.

## Files and replay

- [native_body_face.md](native_body_face.md): complete proof, normalization,
  original-source identity, native face consequence and limitations.
- [source_registry.json](source_registry.json): twelve immutable source
  revisions, Git blobs and independently recomputed content hashes.
- [verify_native_body_face.py](verify_native_body_face.py):
  exact group/transport, mass-mark, full twelve-source and geometry controls.
- [native_body_face_certificate.json](native_body_face_certificate.json):
  frozen finite results and proof/program/source-table hashes.
- [majorana_source_coefficients.json](majorana_source_coefficients.json):
  all 4096 source labels, including zeros, before and after the full color
  change of variables.
- [CONTINUE.md](CONTINUE.md): first remaining estimates and nonduplicate scope.

From this directory:
```sh
python3 -I -B verify_native_body_face.py --check
```

The checker uses SymPy 1.14.0 and exact rational arithmetic. It checks all
\(262144\) positive coarse bonds and \(393216\) plaquettes of the period-16
stripe; every one of the 4096 source coefficients is checked both as a
covariance minor and as an oriented complementary action Pfaffian.
Negative controls retain the lost-symmetry and wrong-face-sign failures.
The analytic proof, not the finite fixtures, establishes the actual-law
inequality. No physical gauge integral or Lean build is run.

## Scope

This sharpens PR163's existing linear native-stripe bound by proving the
previously unsupplied symmetry cancellation. PR163's positive body and
native source audit, PR167's full first-block formula, and PR169's
conditional reset are credited inputs.

There is no positive lower contrast, opposite coupling face, numerical
actual-template residual margin, new fixed-output Ward root, full
generated-history admission or B08/C16 completion. No official criterion,
status, assessment or score is changed.

