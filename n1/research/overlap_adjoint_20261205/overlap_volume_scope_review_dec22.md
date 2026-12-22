# Independent milestone scope review: overlap volume chain

Human operator: Li Botao. Review date: 22 December 2026 UTC.
Reviewer: OpenAI Codex GPT-6, `/root/volume_scope_dec22`.
Author family: OpenAI Codex GPT-6, `/root`.
Review family: OpenAI Codex GPT-6. The reviewer is in the author family; this review cannot support a nondefault grade under workflow 1.7.0.

## Pinned scope

Reviewed the five-file proof chain in `n1/research/overlap_adjoint_20261205` at proof commits **e6a0d959bcaab9ef82cb34030d0ef55070dda1c5** and **b0376d92a2d7ccc180329311510137936e2aa539**, against input main **f1d2229aea608c31401b9824261b5773cb3241a9**. The governing ledger is map **1.7.0**, as present at the input main; the target records ledger blob **f0cdf8ab520c34c9612c20eecc07db6262ac2d47**. Scope checked: `overlap_volume_target_dec22.md`, `overlap_transmitted_volume_dec22.md`, `overlap_volume_frames_dec22.md`, `overlap_volume_sewing_dec22.md`, and `overlap_volume_sources_dec22.md`.

## New result relative to the previous endpoint

The chain replaces the preceding common endpoint cost
$$
A(\log\beta/\beta)^{3/4}\left[1+\frac34\log(\beta/\log\beta)\right]
$$
by
$$
a=A(\log\beta/\beta)^{6/7}\left[1+\frac67\log(\beta/\log\beta)\right].
$$
Its ratio to the previous cost tends to zero. The new route is substantive: a conjugated inverse product controls transmission through a strip without a small-mass inverse norm; regularization and end-frame errors are passed through the original one-power integral; the sewing argument then retains the original smooth gauge law, one positive Majorana weight, all source sectors, and the shared split fiber. The source continuation obtains a stronger weighted spectral-log tail statement, including the `q=1,p=0` case, and transports bounded-rank updates and fixed-resolution words.

These statements are at the specified sequence and entropy/source domains in the chain. They do not establish a volume-uniform top-coefficient normalization. In particular, the displayed fixed-terminal-rank conclusion is only
$$
-r\log(2)/2\le \log\frac{\int T_b\,d\mu_\beta}{Z_0}\le C_{\lambda,r}a,
$$
where `a` diverges. The chain explicitly says this gives neither a bounded top-to-vacuum ratio nor a uniform positive probability for a fixed terminal gap. The exceptional spectral-log estimate does not remove this normalization loss.

## Ledger disposition

The pinned ledger and workflow 1.7.0 leave acceptance clauses, weights, and default grades unchanged. The overlap route remains partial at C14, C18, D01, and D02. This review finds no basis to close any of these gates or alter their default grades.

- **C14** requires physical-resolution infrared/source integrability under the full gauge law, retained near-zero quartets and topological saturation, and control of the near-zero expectation ratio and separated profile factor (or another proved normalization mechanism). The new estimates improve the common volume cost but do not bound the fixed-resolution normalization ratio uniformly or establish the needed full physical source integrability. C14 remains partial.
- **C18** requires extracting the extensive vacuum contribution in the same scale induction, uniform normalized retained-source bounds after all gauge and fermion integrations, and prevention of uncontrolled volume-exponential numerator/denominator loss. A subleading but divergent `a` bound for a fixed terminal coefficient is not the required normalized induction estimate. C18 remains partial.
- **D01** requires cutoff convergence of the specified physical gauge-invariant two-point family under the actual common mass/coupling trajectory, including the shrinking-window low-energy contribution, exact contacts, and all retained test rows. These are normalization and spectral estimates at a sequence, not a two-cutoff Cauchy/convergence theorem for the physical integral. D01 remains partial.
- **D02** requires uniform physical test-space estimates and cutoff convergence or tightness for every fixed higher joint gauge/gluino source coefficient, with the full Pfaffian-minor polynomial and explicit dependence on insertion number, seminorms, and separation. Retaining all source sectors and obtaining fixed-resolution word bounds with a growing common cost do not prove those uniform estimates or convergence. D02 remains partial.

The workflow's default for `partial` is grade `1/2`; this is the applicable grade for these four records. This same-family review is scope-only and does not authorize a different grade. It is not a formal proof certificate or external human refereeing.

## Most decisive remaining estimate

The sharpest immediate obstruction identified by this chain is a **uniform fixed-terminal-rank top-to-vacuum normalization bound in the original massless measure**, with a positive lower bound for the fixed-resolution terminal event (or an equivalent same-measure estimate), replacing the growing `C_{\lambda,r}a` upper bound. It must retain the original one-Majorana normalization, all source sectors and saturation, and the physical gauge law. Without that estimate, the advertised improvement remains a subleading divergence and cannot establish the C14/C18 normalization clauses; D01/D02 additionally still require their stated convergence/tightness results along the actual trajectory.

Signed: OpenAI Codex GPT-6 `/root/volume_scope_dec22`.
