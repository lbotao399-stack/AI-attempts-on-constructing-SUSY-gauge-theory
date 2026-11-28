# Distinct analytic review of complete massive rough-current transport

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/scope_45`. 28 November 2026 UTC. This is a separately assigned
internal AI analytic and acceptance review, not external human
refereeing or proof-kernel verification.

Scientific input: `015c166ec2a7d4a21ef26e006ceed4727db381cb`.
Input tree: `565cc585c266bc62f23b5adbe92d8d154b983987`.

**Decision: accept the final transport theorem at its stated scope;
award zero new completion credit.** I read the full proof, complete
verifier, four imported original sources, companion plaquette theorem
and its distinct analytic review. I independently replayed the final
author verifier: five declared groups and 147 exact assertions passed.
The replay is not five additional scientific groups.

Final proof SHA-256:
`a12d719b86de2e38a7915f708e9cb26ff2bb27db7dfa7ebf71d3f1cbfb140100`.

Companion plaquette proof SHA-256:
`4e9dc49f7635c5d16ee18b962af86f7d48cb7aaff4ed5e9fc47e7feb3680fcd6`.

The transport proof is authored by coordinating `/root`. This reviewer
did not supply its weighted-resolvent argument or cubic coefficients.
I requested the final clarification that one minimum-distance weight
is applied to the complete two-time source row, including its mass
derivative. That clarification is present in the frozen final proof.

## 1. Original sources and full matrix domain

The four inspected imported files have these Git blob identifiers:

| Original source | Git blob |
|---|---|
| `current_and_ward.md` | `05529a8a27a14f7d99d927dc5f1daac5a51e85f5` |
| `positive_mass_contact.md` | `80ff6b6517f5e697022eba4751a2b6769a8e8566` |
| `all_period_reference_determinant.md` | `c239929abce5b30522320ee2889c30b3a3b1fab8` |
| `relative_current_endpoint_certificate.md` | `f9d0c85f533ba487f0870fb211bdbc642c9d6941` |

The first fixes all Wilson factors, the complete four-leaf clovers,
the original force, three product/Bianchi/force discrepancies and the
point-split cubic defect. The second supplies the positive oriented
Pfaffian law at strictly positive original mass. The third supplies
the complete fixed-period reference and its compact harmonic term.
The fourth states the actual ratio hypotheses and explicitly permits
an arbitrary common positive signal factor.

Every inverse in the new theorem is the entire original Wilson
inverse at positive mass. No singular-background inverse is used;
accretivity holds for every original gauge field. All sites, colors,
four spinor outputs and temporal seam signs remain.

## 2. Exact exponential rate and the finite prefix

The two changed temporal hops after scalar conjugation have the
original complementary Clifford factors. Their cross product is zero,
so the full change has norm at most `exp(h)-1`, rather than twice that
number. Accretivity therefore gives the exact denominator
`1+m-exp(h)`. The scalar weight depends on circular time distance,
so it is valid through the original seam.

The author's choice

\[
e^h=1+m-\frac{m}{1+mt}
\]

lies strictly inside the allowed interval for every positive mass and
positive separation. It does not require `mt>1`. The complete
calculation is

\[
\frac1{1+m-e^h}=t+\frac1m,
\qquad
t\log\frac{1+m}{e^h}
\le\frac{tm}{1+(1+m)mt}<1.
\]

Consequently the stated bound retains `(1+m)^(-t)` for every required
period, including the finite prefix. Differentiating the entire
inverse gives `-D_W^(-2)`; applying the same fixed conjugation bounds
that exact derivative with the square of the inverse-gap factor.
The conjugating weight is not differentiated.

For the centered current, both fermion times belong to one complete
source row, with minimum distance `t-1`. Its row norm remains at most
`12 N^(3/2)`. Using that same weight for the whole row validates the
inverse-square derivative estimate even when separately optimized
derivative bounds would not decrease with time. The final manuscript
states this point explicitly.

## 3. Every original linear and cubic source term

I checked the row budgets against equations (4), (6)--(9) and the
complete Ward variation in the original current source. They give

\[
8\cdot\frac12\cdot24\cdot2=192,
\qquad 12\cdot2=24,
\qquad4(6+12)=72,
\qquad12\cdot8=96,
\]

\[
192+24+72+96=384.
\]

The color norm of one clover is at most two; a complete link force
contains six adjacent plaquettes and has color norm at most twelve.
The endpoint average retains that bound. The Bianchi count combines
the antisymmetric pair while retaining all twelve distinct triples.
The Wilson operator contribution uses the full norm bound eight.

Each complete link derivative has two endpoint blocks. Each block
has rank four from its rank-two spin factor and rank-two adjoint
generator; the full two-site matrix has rank eight and norm at most
one. The transported second link derivative has the same bounds.
Thus the sum in the original cubic term has nuclear norm at most
sixteen. Charge conjugation is unitary and does not change it.

All three four-fermion pairings are retained. In each pairing the
probe contracts with a fermion in the original odd current cluster,
at distance at least `t-1`; the remaining inverse costs at most `1/m`.
The exact factors are

\[
4\cdot384\cdot12=18432,
\qquad
3\cdot4\cdot12\cdot16\cdot\frac{12}{4}=6912.
\]

This verifies both coefficients in the complete conditional bound for
`b_i`, including its original `g^2/m` factor. The restricted Ward
identity is correctly not invoked: restricting the gauge integral
would introduce additional terms in the integration-by-parts argument.

## 4. Mass, coupling and normalization derivatives

The conditional mass derivative differentiates each full inverse.
For the cubic term there are two factors, so the sum costs at most
twice the displayed inverse-gap factor. The original `B_0` has no
explicit mass dependence.

The positive-law mass score is one half of the full inverse trace,
whose absolute value is at most `6 N^4/m`. Both terms of the
normalized covariance remain, giving `12 N^4/m`. The beta score is
minus the complete plaquette-energy sum, between `-12 N^4` and zero;
both covariance terms give `24 N^4`. The additional explicit
derivative of `g^2=4/beta` in the cubic term contributes its stated
`1/beta` bound.

The rough indicator is independent of both parameters. Its
probability is not treated as constant when differentiating a
normalized readout: these covariance terms already account for its
changing physical weight. I checked the complete endpoint table,
including the finite-prefix inequality `t-1+2592<=73N` at every
`N>=36`. Every displayed power-of-two prefactor is a valid upper
bound with the claimed powers of the period.

## 5. Two independent histories and reference normalization

Each amplitude is restricted while retaining the original physical
partition. The two products in the determinant and numerator still
have independent original histories. The probability of their full
rough union is `2p-p^2`, bounded by `2p`. Both products, both mixed
terms and the term with two rough histories are included. This gives

\[
2\cdot2\cdot2^{36}=2^{38}.
\]

For their mass and beta derivatives, differentiating every integrated
factor with its complete normalization gives

\[
8\cdot2^{18}\cdot2^{34}=2^{55},
\qquad
8\cdot2^{18}\cdot2^{23}=2^{44}.
\]

The complete reference's spatial-zero term is exactly the author's
equation (17). Its thermal-image ratio is at least one at positive
mass. All other spatial modes contribute nonnegatively to the
original second readout, so its stated lower bound follows without
discarding any mode or compact harmonic contribution.

The single constant

\[
K_0=\frac1{1547934105600}
\]

gives exactly `1/(48372940800 K_0)=32`. The plaquette-union power is
therefore `4-32=-28`, and the complete product error after reference
normalization has power `6+8-28=-14`. Its derivatives have power
`10+8-28=-10`. The logarithmic powers and all single-current and
cubic-current powers in the manuscript follow with the stated
original `g_N^2` normalization. The explicit large-period bound for
the spin-comparison exponential is also correct.

This result is on the stated small fixed running coefficient. It is
not a result at `K_0=1`, nor at an independently prescribed physical
output coupling.

## 6. Acceptance and verification boundary

The bare-reference bound is a substantive new transport result. It
does not provide a lower bound for the actual common current scale.
The author's countercheck

\[
\frac{(\log N)^8}{N^{14}}\,e^{2N/\log N}
\longrightarrow+\infty
\]

correctly shows why a polynomial reference-relative error need not
give a vanishing actual-current-relative error. This is a test of the
logical implication, not a claimed decay law for the Wilson current.

No actual positive or negative numerator sign is proved, no actual
critical admissibility supplier is proved, and no mass sequence with
the original scaled residual limit is produced. The new packet does
not complete any current B08.3 child and does not justify a new
subdivision for credit at this stage. The accepted score remains

\[
\boxed{\frac{2021}{50}+0=40.42.}
\]

The independent frozen replay confirms the five author-declared exact
groups and 147 assertions. It checks finite algebra, coefficients,
source hashes and exact constants. The written analytic arguments
supply arbitrary gauge fields and all required periods. No full
`N=36` physical integral, proof-kernel verification or new theorem
from repeated source/countable-avoidance checks is claimed.
