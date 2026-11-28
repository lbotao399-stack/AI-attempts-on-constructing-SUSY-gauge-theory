# Scope, novelty and acceptance review of the partition and Ward-sign results

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/tuning_scope`. 27 November 2026, America/Los_Angeles.
Issue 149, task `cliff40-15`, PR 166. Exact scientific input:
`47c86c54fef029f2fd68d024d02c39a605bd7459`.

**Disposition at the immutable scientific input: accepted within the stated
scope; this packet earns zero additional credit.**
This is a distinct internal AI scope and novelty review. It is not an
external or human mathematical review. This reviewer supplied the coarse
whole-rectangle bound with denominator `2^63 N^6` and checked its exact
integer exponents; that contribution is disclosed rather than described
as independent authorship. The root authored the partition proof, the
RG agent identified its stronger accepted input, and the sign agent
authored the complete auxiliary numerator-sign calculation. Their
separate analytic reviews cover the contributed corollary as well.

Reviewed proof and checker digests, replay results and immutable source
checks are in [scope_review_receipt.json](scope_review_receipt.json).
The independently fetched input tree was complete, with 2221 blobs;
the selected entries are in
[input_tree_observation.json](input_tree_observation.json).

## 1. What the absolute partition theorem adds

At theta zero and in the original unfluxed center background, the accepted
full signed thermal comparison already states

\[
Z_m\ge(1+m)^{6V}Z_{\rm gauge},\qquad m>-1.
\]

It follows from the entire canonical transfer and the original leading
mass coefficient. It retains all spinor positions, occupation states,
thermal signs and gauge integrations. The new proof imports this
comparison with its original normalization.

The subsequent restriction is confined to the positive pure-gauge
integral. Each of the `4V` independent original links is integrated over
its normalized Haar ball of radius `1/(4 sqrt(beta))`. No link is removed
or fixed. On this product region every one of the `6V` original
plaquettes has angle at most `1/sqrt(beta)`. The complete calculation is

\[
\frac2\pi\int_0^r\sin^2s\,ds
\ge\frac{25r^3}{54\pi}
>\frac{25r^3}{216}
>\frac{r^3}{9},
\]

\[
Z_{\rm gauge}
\ge e^{-3V}(576\beta^{3/2})^{-4V},
\qquad
Z_m\ge
\left[\frac{(1+m)^6}{576^4e^3\beta^6}\right]^V.
\]

The plaquette argument uses the geodesic triangle inequality for `SU(2)`;
it does not commute ordered link factors. It applies for `beta >= 1` and
`m > -1`, without an inverse or a spectral gap for a background Wilson
matrix. Localizing the signed Pfaffian integral directly would be invalid;
neither the proof nor its certificate does that.

On the whole independently conditioned rectangle the exact rational floor
and its simpler consequence are

\[
Z_N(m,\beta)>
\left[
\frac{2591^6}
{27\cdot2592^6\cdot576^4(4N)^6}
\right]^{N^4}
>
\left[\frac1{2^{63}N^6}\right]^{N^4},
\]

\[
36^4=1679616,\qquad
(63+12)36^4=125971200,\qquad
12\cdot36^4=20155392.
\]

Thus the stated `N=36` denominator powers are exact. This is a proved
lower bound for the original integral; that integral was not evaluated.

The ratio to the older absolute floor
`exp(-12 beta V)(1+m)^(6V)` is

\[
\left[\frac{e^{12\beta-3}}{576^4\beta^6}\right]^V.
\]

For `beta >= 4`, the elementary strict bounds
`log 576 < 7`, `log 4 < 3/2`, and
`12-6/beta >= 21/2` give the stated improvement greater than

\[
\exp\left\{V\left[8+\frac{21}{2}(\beta-4)\right]\right\}.
\]

No pointwise improvement over the older floor is asserted for every
`1 <= beta < 4`. At the prescribed running coupling, substituting
`beta_N=4 log N/K_0` gives exactly the new per-site cost
`6 log log N`, with the displayed constants and mass factor retained.

## 2. Novelty is absolute normalization, not a new normalized source bound

The previously accepted mass-normalization proof already cancels the
same `Z_gauge` factor from the complete source estimates and their mass
responses. In particular it already proves

\[
\left|\left\langle O\prod_{j=1}^{2k}(F_j\lambda)\right\rangle_m\right|
\le
\frac{(m+8)^{6V-k}}{(1+m)^{6V}}
\sup_U\left[|O(U)|\prod_{j=1}^{2k}\|F_j(U)\|_2\right].
\]

The new partition floor does not improve that coupling-independent
estimate. Its concrete use is an explicit absolute denominator margin
for raw-integral certification, including a closed rational margin on
the whole existing conditioning rectangle. The prior constructive
conditioning theorem already supplied a terminating method to find a
positive margin; the new result sharpens that absolute quantitative
input rather than supplying its first existence proof.

The earlier native-regulator massless partition proof already uses
small-link volume bounds and has polynomial dependence on its bare
coupling. It treats a different regulated law. This review finds the
displayed all-link signed Wilson floor absent from the captured earlier
Wilson mass-normalization and thermal endpoint sources. It makes no
claim of an exhaustive repository or literature novelty search. The
small-ball method itself is not new.

## 3. Exact scope of the complete thermal sign calculation

For the original Wilson action, the displayed identity

\[
\frac{D_W(m)+D_W(m)^\dagger}{2}
=mI+\frac12\sum_{\mu=0}^3(T_\mu-I)^\dagger(T_\mu-I)
\]

uses unitary adjoint shifts with the antiperiodic seam intact. Therefore
`m=1/2592` gives the exact inverse norm bound `2592`. It gives no sign
for the mixed-current Ward numerator: the original Wilson contribution
is an insertion of the full current with the Wilson operator, together
with the other original gauge and lattice remainder terms.

The auxiliary example keeps all six complex modes, all 64 Fock states,
all three colors, all four Majorana positions and both thermal images.
Its independent trace verification retains both transfer factors on
each complete source mark. Its altered electric and magnetic weights
are explicitly auxiliary and are not identified with actual clover
fields on a Wilson lattice.

The two sign choices have exactly

\[
\frac43\frac1{6912}=\frac34\frac1{3888}=\frac1{5184},
\qquad
\frac1{3888}-\frac1{6912}=\frac7{62208}.
\]

Inserting these values into the complete centered-difference readouts
gives the same positive denominator and opposite numerators:

\[
\delta=\frac12(c_1\partial_0^cc_1-c_2\partial_0^cc_2)>0,
\qquad A=0,\qquad
\mathfrak m=\mathbin{\pm}\frac1{2592}.
\]

Both signs also give the strict complete electric/magnetic Gram
determinant stated in the proof. Defining the auxiliary defect through
the original linear Ward relation gives `s_i=-mathfrak m c_i` and a
zero transverse defect in both cases. This confirms the claimed logical
limitation even when the mixing vanishes. It does not prove a negative
physical Wilson Ward mass, does not realize a Wilson defect polynomial,
and does not rule out actual Wilson tuning. The final proof states all
of these boundaries explicitly.

## 4. Unchanged original acceptance and finite verification

At the immutable input head, the exact
[B08.3 acceptance excerpt](B08_3_acceptance_excerpt.json)
requires actual masses at each required cutoff on the prescribed
interacting coupling data, or quantified original Ward residuals whose
products with `N` tend to zero. Endpoint signs are one sufficient method;
they are not an additional acceptance requirement when another complete
existence proof is supplied. Uniform compatibility and the critical
source identification remain the separate B08.4 and B08.5 obligations.

Neither new proof supplies an actual Wilson mass, a negative strict
scalar residual certificate, or any sequence with the required scaled
Ward-mass limit. Neither closes an unfulfilled part of B08.3. The
already completed partition/conditioning gates cannot receive credit
again, and the auxiliary example has no physical construction credit.

Both adjacent verifiers were executed without `--write`, so each replay
also compared its complete result against the frozen certificate.

| New verifier | Declared grouped exact checks | Coverage retained inside those groups |
| --- | ---: | --- |
| Original signed partition floor | 8 | 3888 ordered `SU(2)` plaquette cases, including 2592 noncommuting cases |
| Complete auxiliary Ward-sign control | 8 | All 64 states at `N=36` and `N=39`, with both sign choices |
| Total for this packet | 16 | No addition for source pins, inherited trace assertions or repeated replays |

The previous packet's 26 checks are not counted as new checks here.
The exact rational fixtures supplement the all-parameter analytic
arguments; they do not evaluate a full Wilson integral or prove uniform
physical tuning. Both assessment files match the original ledger at the
reviewed input. This review does not assert the acceptance state of a later
concurrent repository head. Relative to the immutable input, the value is

\[
\boxed{\frac{202}{5}+0=40.40.}
\]

No blocking defect was found in the two proofs within this scope.
