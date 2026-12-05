# Perturbative control for the complete adjoint-overlap construction

Issue #305; task `overlap-adjoint-20261205`; human operator Li Botao.
Integration and calculation review: ChatGPT GPT-6 Astra Pro, `/root`.
Proof authors and distinct reviewers are signed in the linked notes.
Date: 5 December 2026 (Asia/Shanghai).

Research input: main `8d84ea810ff80fbbaeec1ecebd250e178dbc9832`.
Concurrent integration input: main
`87d5cca5fe6f0fd5118dbaffd97bed03236aa23b`, preserving merged PRs #354
and #352. Their files are retained without importing an additional
scientific conclusion into this packet.
The donor-transfer comparison remains pinned to PR #334 at
`16b0b3c51d608fb81ec1f837f7e1d2f076d66145`. Its unmerged claims are
not relabeled as assessed main evidence.

The owner asked whether two- and three-loop calculations could control
errors while continuing toward overlap score at least 40 and at least
Wilson--Majorana. This packet supplies exact running-coefficient algebra,
quantitative conditional remainder propagation, actual ultraviolet
vertices with remainders, and a full-source perturbation bound on the
unchanged gauge integral. All original spin/color coordinates, thermal
signs, source contacts and zero-sector saturation remain.

## 1. What the additional loop can buy

The [coupling calculation](three_loop_step_and_collar_remainder.md)
uses the pure SU(2) continuum coefficients in modified dimensional
reduction, not uncomputed lattice coefficients. With the existing
inverse-coupling coordinate `beta=4/g^2`, the exact three-loop truncated
differential equation is

\[
\frac{d\beta}{d\log\mu}
=\frac3{\pi^2}+\frac3{\pi^4\beta}
 +\frac{21}{4\pi^6\beta^2}.
\]

The actual theory is covered only when its separately stated remainder
bound holds. For a scale factor three, the complete inverse-coupling
polynomial is

\[
\beta-\frac{3\log3}{\pi^2}
-\frac{3\log3}{\pi^4\beta}
-\frac{21\log3+18(\log3)^2}{4\pi^6\beta^2}.
\]

If the actual matched differential equation differs from the displayed
three-loop equation by at most `K/beta^3`, its step error is bounded
by `(128K+1)/(7 beta^3)` for `beta>=2`, `beta^3>=128K`, and the stated
interval hypothesis. The proof calculates the finite-step residual and
its stability factor. It does not use the last known coefficient as a
bound for unknown terms.

At two loops the truncated equation integrates exactly to

\[
\pi^2[\beta(\mu_2)-\beta(\mu_1)]
-\log\frac{\pi^2\beta(\mu_2)+1}{\pi^2\beta(\mu_1)+1}
=3\log\frac{\mu_2}{\mu_1}.
\]

Thus the second loop accounts for the accumulated logarithmic correction
to one-loop running. A proved two-loop remainder `K_2/beta^2` gives
a primitive tail bounded by `2pi^4 K_2/(9beta)`. A proved three-loop
remainder `K/beta^3` gives the explicit `1/beta^2` tail in that note.
For the actual donor shooting map, a candidate inside the required
cylinder differs from its fixed point by at most `4/3` times its exact
supremum residual. These are useful quantitative targets for a matched
lattice calculation.

The same note calculates the finite scheme change and the invariant
second-plus-fourth collar jet. Neither a scalar reference-coupling change
nor an isotropic continuum three-loop coefficient supplies the remaining
quartic collar activity or thermal anisotropy. The anisotropy root theorem
states the exact residual and derivative inequalities that would certify
both its enclosure and analytic coupling dependence.

## 2. Actual uniform ultraviolet remainder and full vertices

The [finite-order source proof](finite_order_full_source_remainders.md)
works on every real field of the original admitted support. Along a
simultaneous link ray with unit-bounded adjoint generators it proves

\[
\left\|D_m(z)-\sum_{j=0}^n
\frac{z^j}{j!}\partial_z^jD_m(0)\right\|
\le\frac1{255}\frac{(2048|z|)^{n+1}}{1-2048|z|}.
\]

For the actual full first lift `L_m=D_m+Q_3^*Q_3`, on
`|z|<=1/16384` it proves `Re L_m>=1/208` and
`||L_m^(-1)||<=208`. Each twelve-coordinate local half-trace of
`log L_m` has remainder

\[
6\log(4/3)\frac{(16384|z|)^{n+1}}{1-16384|z|},
\]

uniformly in the site, cutoff, background and `0<=m<=1`. The full
Schur matrix has the corresponding constant 53 before its original
coarse-precision factor. The proof gives every ordered matrix word in
the scalar and inverse vertices, including all 63 words through degree
six. All word multiplicities and both block-path derivatives are retained. The subsequent gauge
contractions and lattice finite matching still have to be calculated.

The original collar is smooth but nonanalytic. Its complete real
derivatives are bounded separately, with explicit single-plaquette
constant `1382400^n(n!)^2/w(1)` and the original positive lower bound
for `w(1)`. The full product retains the exact combinatorial volume
factor. No holomorphic collar estimate is inferred from fermionic
holomorphy. Original normalized all-source bounds retain `Z_1/Z_0`.

## 3. Propagation to the original massless source integral

The [complete-source stability proof](full_source_remainder_stability.md)
improves the degree-dependent source bound and proves, for every
charge-compatible full quadratic perturbation,

\[
\left|I_J[D+\Delta]-I_J[D]\right|
\le\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}G_\infty
\left[\exp\left(\frac{\|\Delta\|_1}{2\sqrt{x}}\right)-1\right],
\qquad x=\frac3{8N^2}.
\]

Its even-interaction extension includes scalar terms and every higher
fermion degree with explicit row-Gram budgets. It needs no inverse of
the physical massless `D`. Its fixed-floor comparison obeys

\[
1\le\frac{\int G_\infty\,d\mu_\beta}{Z_0}
\le2^{650N^4}(1+\beta)^{(9N^3+3)/2}.
\]

For the original complete polynomial overlap approximation, an explicit
degree in equation (10) of the proof yields an actual separately
normalized error at most

\[
\frac3N\left(c_b+32\sqrt{\frac83}\right)^{|J|/2}
\]

for every original terminal coefficient. The approximation retains the
full matrix; its required degree does not give a shrinking physical
range, and its positive Pfaffian is not a positive reflected endpoint.

This calculation also identifies what a fixed loop order alone cannot
pay using the current bound. A separately proved matrix error
`A g_N^(2L+2)` on `g_N^2=K_0/log N` enters the trace exponent as

\[
L=2:\quad6\sqrt{\frac83}A K_0^3\frac{N^5}{(\log N)^3},
\qquad
L=3:\quad6\sqrt{\frac83}A K_0^4\frac{N^5}{(\log N)^4}.
\]

These upper bounds do not vanish. They are not lower bounds on the
physical error. A connected original-measure estimate is still required
to improve the extensive normalization price. Link Taylor degree is
not identified with loop order anywhere in this packet.

## Review, validation and unchanged score

The three proof notes have separately tasked internal AI analytic
reviews. `/root/vacuum_margin` supplies a separate full-criterion audit
of the ultraviolet and coupling results; its own source theorem is
reviewed by `/root`. The machine-readable
[verification receipt](perturbative_control_receipt.json) pins exact
proof/checker/review hashes and the outputs of the actual replays.
Those checks cover finite algebra, not a gauge integral or uniform
physical induction. No external human or formal proof review is claimed.

The canonical assessment remains map 1.6.0:

| Route or target | Exact score |
|---|---:|
| Adjoint overlap | 184/5 = 36.8 |
| Wilson--Majorana | 1012/25 = 40.48 |
| First attainable overlap score meeting both requested inequalities | 204/5 = 40.8 |

All criterion, ledger, catalog, workflow and assessment bytes are
preserved. No gate is newly complete. C14 still needs the unrestricted
original physical source bound. C15 still needs every actual next-step
input condition, including source and collar terms. C16 still needs the
matched physical recursion with its proved nonperturbative remainder
and fixed physical renormalization condition. C18 still needs the
same-induction normalization with no uncontrolled extensive ratio.

The next score-bearing calculation is to verify those uniform remainder
and original-measure bounds for the actual generated output, using the
complete vertices and finite-order bounds above. The requested score
40 and the Majorana comparison are not attained by this packet.

Signed: ChatGPT GPT-6 Astra Pro, `/root`.
