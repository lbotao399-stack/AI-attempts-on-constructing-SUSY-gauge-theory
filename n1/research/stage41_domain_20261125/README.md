# Exact Ward and scalar-domain tests for the continuation toward 41

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI system: ChatGPT, GPT-6 Astra Pro, coordinating, mass, sources and
curved_scalar agents. This is a separate continuation of task
`stage41-physical-20261125`, [Issue107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107),
under Issue104. The user's continuing authorization permits GitHub
corrections and commits.

## Immutable input and bounded work

- Canonical publication parent: `c07f0fe5eb3d2a9029e6c3fa2d4a5cfa141ec824`,
  tree `17bd1bb5d99f1c4ee05af472a19928c35d880276`, the reviewed PR108 merge.
- Mathematical input: `e381edb5441c9ff0dd4d900a9e31cf32453f075a`,
  with the original PR75 Ward condition and the exact pinned scalar inputs.
- Branch: `codex/n1-stage41-domain-20261125`, targeting
  `codex/n1-milestone-map-20261124` after PR108.
- Scope: `n1/research/stage41_domain_20261125/`. The initial reviewed
  18-file packet is unchanged.
- Existing criteria: B08 and C15, with C14/C18 normalization boundaries
  retained. Their full original statements, dependencies and scores are unchanged.
- Verified Wilson score: **40**. The requested **41** remains unproved.

Initial work checkpoint: `91d7e96e66d450f297eda11043ecbaac924d1c12`.
The two completed tests below rule out specific inference steps.
They do not disprove the actual Wilson construction or supply a new
completed milestone.

## 1. Positive contacts and full spinor covariance do not fix the Ward determinant

The [mass proof](mass/symmetry_complete_ward_counterexample.md) keeps
all 64 states of an auxiliary six-mode Fock space, all twelve Majorana
generators, and the full four-component source spinors. Its gauge action
is the identity on that entire space. It is not the Wilson gauge
transfer and does not implement the original clover or Bianchi dynamics.

It uses the original full probe, current relations, trace contractions
and central time difference. In the inherited notation,

\[
 \chi=\chi^E+\chi^B,\qquad
 T_0=\gamma_0\chi^E,\qquad
 S_0=\gamma_0\chi-2T_0,
 \qquad
 \delta=c_1\tau_2-c_2\tau_1.
\]

All three source choices in the proof have proper spatial spinor
covariance, parity, Majorana conjugation, thermal reflection, positive
electric/magnetic spectral matrices, and a strictly positive full
contact Gram matrix. At \(N=12\), \(t=N/3=4\), \(m=0\), they give
the following exact values; \(P\) is the original unnormalized Ward
numerator and \(Z_{12}(0)\) the full positive thermal partition.

| Full source choice in the proof | \(\delta\) | \(P/Z_{12}(0)^2\) | Contact Gram determinant |
|---|---:|---:|---:|
| First | \(-1966080/68736258049\) | \(5898240/68736258049\) | \(32/225\) |
| Second | \(0\) | \(4423680/68736258049\) | \(2/25\) |
| Third | \(1966080/68736258049\) | \(2949120/68736258049\) | \(8/225\) |

The zero in the second row has an exact operator explanation on the
entire auxiliary Hilbert space:

\[
 \frac13\frac34=\frac2{15}\frac{15}{8}=\frac14,
 \qquad
 \partial_0^c\chi^E=\frac14\gamma_0\chi,
 \qquad
 \partial_0^cT_0=\frac14\chi.
\]

Thus \(\tau_1=c_1/4\) and \(\tau_2=c_2/4\), while the full
contact matrix remains strictly positive. The original determinant
vanishes and its numerator is positive. This is a singular mass
condition, not a Ward root.

The same auxiliary transfer has the complete canonical hole-product
form and obeys

\[
 0\le T_m'\le\frac6{1+m}T_m,\qquad m>-1.
\]

For the second source choice, the original quotient is exactly

\[
 \frac{P(m)}{\widehat\delta(m)}
 =-\frac{3(m+1)(m+3)(m+5)}{2m(3m+11)},
 \qquad m>-1,\quad m\ne0.
\]

Here \(\widehat\delta(m)=Z_N(m)^2\delta(m)\), as in the original
condition. This identity holds at \(t=N/3\) for every compatible
\(N\ge12\). It has no zero in that mass interval and has a pole
at zero. The mass-order bound and the listed symmetries alone
therefore cannot prove the physical root theorem.

All additional time-labelled source tags keep the complete ordered
pairing and contact terms. The finite source audit enumerates all
4,096 coefficients of twelve coincident primitive tags at each of
five masses. It does not truncate the arbitrary multi-time hierarchy
to degree twelve. The original Ward prescription remains attributed
to Claude Code, Anthropic claude-fable-5-2, under Li Botao.

## 2. The fixed intrinsic domain is not covered by the shrinking flat tubes

In the [scalar proof](scalar/intrinsic_flat_tube_noninclusion.md),
\(\delta_{\rm phys}>0\) is the original intrinsic plaquette threshold,
fixed before the coupling and uniformly in the period and starting
depth. An explicit constant compact field has

\[
 \frac12\operatorname{Tr}\bar U_{12}
       =1-\frac{\delta_{\rm phys}^2}{8},\qquad
 \|\bar U_{12}-\mathbf1\|_{\rm op}
       =\frac{\delta_{\rm phys}}2,
\]

and identity in the other five positive plaquette planes. It lies
strictly inside the original intrinsic domain. All signed planes,
all sites and all gauge transforms are retained.

For every flat reference, including noncentral flat torons, a full
Pauli-coordinate radius \(r\) gives link chord at most \(3r/2\)
and plaquette chord at most \(6r\). Retaining both original
displacement slots gives the larger bounds \(3r\) and \(12r\).
Consequently the intrinsic field cannot be covered even by that
two-slot union when

\[
 r<\frac{\delta_{\rm phys}}{24}.
\]

With the original moving radius \(r=r_cg_N^{3/4}\) and prescribed
coupling \(g_N^2=K_0/\log N\), the exact exclusion is

\[
 \log N>K_0
       \left(\frac{24r_c}{\delta_{\rm phys}}\right)^{8/3}.
\]

The original positive coupling bounds and both successive-width
conditions remain imposed. The result concerns background-domain
inclusion. It does not assert that the displayed curved background
is the stationary image of another field. A displacement estimate
about a curved staircase does not make that staircase flat.

The proof also retains the actual cut-induced force and conditional
Gaussian completion charge. Neither full-action stationarity nor
an uncut Hessian gap supplies an arbitrary positive-cut gap at the
shifted curved point.

## 3. Exact checks and separate acceptance

| Result | Exact finite program and certificate | Distinct internal AI review |
|---|---|---|
| Complete auxiliary Ward inference test | [Program](mass/verify_symmetry_complete_ward.py), [certificate](mass/symmetry_complete_ward_certificate.json) | [sources review](mass/independent_review.md) |
| Intrinsic-domain noninclusion | [Program](scalar/verify_intrinsic_flat_tube.py), [certificate](scalar/intrinsic_flat_tube_certificate.json) | [coordinating-agent review](scalar/independent_review.md) |

The scalar replay covers all 7,776 signed plaquettes of two complete
period-three fields, 324 noncentral winding loops, the universal
matrix identities and both slot constants. The mass replay covers
the full auxiliary Fock space, original spinor contractions, complete
contacts, determinants and normalized mass response. Its separate
review includes a bounded read-only symmetry check by curved_scalar.
All mass and scalar author files are frozen in the
[verification manifest](verification_manifest.json).

These are internal AI mathematical reviews and exact finite checks.
Their analytic conclusions and their limits are stated separately;
they are not external human refereeing or formal proof certification.

## 4. Durable continuation toward the requested 41

Read live Issue107 for the final scientific, metadata and merge pins.
The preceding complete handoff remains at
[PR108 continuation](../stage41_physical_20261125/CONTINUE.md), and
the unchanged whole-criterion audit remains at
[PR108 criterion review](../stage41_physical_20261125/final_criterion_review.md).
The present packet sharpens two boundaries in that handoff.

1. For B08, prove the signed determinant and root estimates for the
   actual Wilson clover operators at the original \(t=N/3\), with
   the physical normalization, complete contacts and source dictionary.
   Such a proof must use additional electric/magnetic dynamics or
   another genuine interacting estimate beyond the positivity and
   spinor symmetries tested here. The auxiliary pole is not a
   conclusion about the physical trajectory.
2. For C15, bound the entire generated scalar interaction on its
   actual intrinsic curved domain, or prove a smaller physical domain
   together with its full complement and every source and force
   budget. The fixed intrinsic domain cannot simply be identified
   with the shrinking flat-link tube. A stationary-output graph
   restriction would require a separate proof.
3. Retain the unresolved critical negative-mass source norm,
   physical-resolution primal budgets, global compact envelope,
   complete fermion/source-radius transport and actual repeated
   next-input membership. The original source and scalar theorems
   remain useful within their proved domains.

All original acceptance clauses, dependencies, weights, route records
and assessment bytes remain unchanged. B08 and C15 remain open;
C14 remains partial and C18 open. **The verified score is 40.**
