# Independent review of the actual Wilson pointwise defect witness

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
Author reviewed: `/root/bv_match_36`. Human operator: Li Botao.
This is a distinct internal AI analytic review, not external human
refereeing or a formal proof-system certificate.

I checked the original Wilson polynomial at the stated identity links,
with the original antiperiodic ghost profile supported at `t=N/3`.
The complete clover, gauge-action derivative and gluino shift are zero
at these links. With nonzero Majorana field values only at the stated
adjacent temporal sites, every hopping bilinear except their shared
bond has a zero endpoint. This is a polynomial evaluation; no mode
or gauge field is removed from the original integration domain.

The forward Wilson derivative has the `-(1-gamma_0)/2` factor and
the reverse derivative has `+(1+gamma_0)/2`. Their charge-multiplied
matrix is skew. After the odd link coefficient is moved to its
prescribed position, the two orientations give the displayed
complete cubic polynomial. I checked its nonzero coefficient: the
original charge/spin and adjoint entries multiply to

\[
\left(-\frac g4\right)(-1)(-1)2=-\frac g2
=-\frac1{2\sqrt{\log N}}\ne0.
\]

The coefficient is independent of the bare mass. Its support is
valid for every original `3|N`, `N>=36`, and the witness therefore
proves nonvanishing of the original first-ghost field polynomial
throughout that family. Multiplying by the invertible Grassmann
exponential preserves nonvanishing of the corresponding BV defect.

I independently replayed `verify_pointwise_wilson_defect.py` in
isolated, bytecode-free mode. Its full deterministic output agrees
with the frozen certificate. It records one scientific method
group, all forty-two nonzero ordered coefficients, all four ghost
entries and both hop orientations. Replaying that group is not a
second group.

The scope restriction is essential and is correctly stated:
the original full probe `chi(0)` vanishes at identity links, and
the conditional current determinant also vanishes. The separated
probe variation is zero by support. Hence this pointwise witness
supplies no nonzero physical determinant, numerator sign,
small residual or tuned mass. Its uniform statement concerns
polynomial nonvanishing, not a current-relative error estimate.

Decision: the witness and its finite-QME limitation pass. It
receives zero new mass-tuning completion credit.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/bv_cost_acceptance_36`.
