# Independent AI mathematical scope review

Reviewer: independent OpenAI Codex AI context, task `/root/independent_review`.
Last checked: 2026-12-02. This is internal AI written-proof review, not external
human refereeing and not Lean/formal verification. No remote or existing-project
mutation is authorized or performed. Requested input pin:
`c64603920bde112039193f27b9392c11a34f9faa`, Issue #138 / PR #274,
Wilson–Majorana first bare stage. The parent task owns live-source provenance.

Read the local AGENTS, November priority, COORDINATION, CONTRIBUTING, the pinned
chart/alarm/localized suppliers, and the prior local `far_distance_mass_tail.md`.
The compact gap, positivity, stencil geometry and prior core-TV theorem are
imported at their stated scope; this review does not silently promote them to
all-depth, continuum, terminal signed, or complete physical-source results.

## 1. Whole-compact Pfaffian supplier

Reviewed `work/pfaffian_response.md`, equations P1–P17, including its exact
normalization and scope qualifications. No mathematical error found.

The weighted inverse bound follows from the compact accretive gap and a
perturbation at most gamma/2. In the nonlocal part of the mixed derivative
`(1/2)Tr(R M_ej - R M_j R M_e)`, there are two inverse legs between the two
finite derivative supports. Both are required and both are present. The
contact rank and support bounds are conservatively enlarged, and compact
group derivative suprema explicitly replace chart-only suprema. Integrating
over genuine SU(2) link geodesics preserves compact admissibility and proves
the double finite difference without an affine-matrix interpolation.

For two exteriors with no complete local stencil meeting both the updated
links and their differing links, the action difference is independent of the
updated configuration even when guards are rough. It cancels in the exact
conditional partition-function quotient. All full-Pfaffian dependence remains.
The two conditional denominators have different prescribed boundaries but are
both disintegrations of the same original law; no replacement probability
measure or interior Pfaffian is introduced.

Independently checked the sharp normalized-tilt inequality. For Y in [a,b] and
m=E Y,

    TV <= (b-m)(m-a)/((b-a)m)
       <= (sqrt(b)-sqrt(a))/(sqrt(b)+sqrt(a))
       = tanh(log(b/a)/4).

The extremum is at m=sqrt(ab), so the factor 1/4 is correct. The a=b case is
the continuous zero bound. Thus oscillation of the log quotient bounded by D
does yield TV <= tanh(D/4). Marginalization contracts TV. The finite-torus
radial estimates use valid shortest signed representatives and preserve the
required four-dimensional count.

The written restriction to a *common* interior measurable set is essential.
Conditioning on absence of a bad connection can make the allowed interior
set depend on the exterior; a likelihood tilt alone then misses support
changes. The supplier correctly does not assert its theorem for that event.

## 2. Invariant kernels and the coupling obligations

For any measurable block B, a full conditional heatbath K_B satisfies

    integral nu(dz) K_B(z,dz') = nu(dz').

This follows directly by disintegration; overlapping blocks do not change it,
and any deterministic composition or state-independent mixture of invariant
kernels remains invariant. In the augmented law, fixed-uniform link-only
updates also preserve nu, because the identity holds separately in each u
fiber. They need not mix the *joint* law: an unupdated uniform is an invariant
coordinate. A fixed-u contraction cannot by itself eliminate the covariance
of conditional means over u.

Replacing only a core after sampling from its block marginal generally fails
invariance. As an exact diagnostic let P(X=Y=0)=P(X=Y=1)=3/8 and
P(X=0,Y=1)=P(X=1,Y=0)=1/8. Replacing X by its unconditional Bernoulli(1/2)
marginal while retaining Y produces the independent uniform law, not P. A
full block update, or drawing the core from its conditional law given the
retained collar, has the correct invariance property.

For a weighted Hamming drift criterion, the asserted interior disagreement
costs must be achieved by **one common coupling** of the two full block
kernels. Separate optimal couplings of several core marginals cannot simply
be combined. One maximal coupling of a single core, extended to the full
block by conditional collar draws, is valid and bounds its cost by

    sum(core weights) * TV(core marginals) + sum(shell weights).

The existing core-TV supplier controls links, not arbitrary additional
uniform coordinates. A joint-cell contraction must either extend that
comparison to the augmented core state or pay the remaining uniform
disagreements. This is a missing hypothesis if not explicitly discharged.

## 3. Near-boundary range bound and augmented core extension

Reviewed the added P14a. For each local term 0 <= s_l <= b_l, its difference
between two exterior choices lies in [-b_l,b_l]; its oscillation in the
interior is at most 2b_l. Therefore the total normalized log-tilt oscillation
is at most `2 beta C_mix + P(A,B)`. The stated TV bound is correct, covers
crossing Wilson terms and all rough sampler/guard changes, and makes no
unsupported derivative assertion about rough tags.

Reviewed `work/block_contraction.md`. Its augmented core extension explicitly
requires every action term reading a core-owned uniform to have its complete
link stencil in the clean region. Under that check the joint density restricted
to the gauge-only clean event is exactly independent of those uniforms. Hence
they are independent product Lebesgue under that restricted law. Averaging the
conditional core-link estimate and paying the clean-event complement proves
the displayed joint-core TV estimate. This valid argument resolves the
conditional-mean concern in Section 2; it is conditional on the complete
reverse-incidence/clean-independence check as explicitly stated.

## 4. Weighted criterion and its boundary price

The supplier defines coupling costs using an infimum over couplings of the
*whole* block law, not unrelated coordinatewise maxima. For a single
disagreement at j, blocks containing j remove it at total rate m, while each
other block has additional weighted cost at most w_j c_B(j;omega). The
inequality w_i/w_j <= exp(omega d(i,j)) holds for both proposed distance
weights. Telescoping in the finitely many cells, applying the transport
triangle inequality, iterating the uniform block-choice kernel, and
Poissonizing gives the claimed contraction rate delta*m when its explicit
criterion holds. Overlap causes no omission in this calculation.

The semigroup covariance integral is the reversible heatbath Dirichlet-form
identity and is valid. The subsequent numerical constant in its covariance
bound uses the real bounded-variable inequality
`|Cov(F,G)| <= osc(F) osc(G)/4`. I requested that it explicitly restrict that
display to real f,g, or enlarge its constant by splitting real and imaginary
parts for complex observables. The revised draft now does so; this review
finding is resolved. It was a scope/constant correction, not a failure of
the sufficient contraction criterion.

For unsaturated four-dimensional translated cubes, each site belongs to
V_R=(2R+1)^4 blocks, the count of near external blocks is exactly
V_(R+q)-V_R, and the uncoupled shell has V_R-V_(R-h) cells. Thus the coarse
upper bound's normalized shell price is exactly their product divided by V_R.
It grows as 256qhR^2 with h,q fixed. The displayed lower bound
16q(2R+1)^2 >= 144 is a correct lower bound on THIS UPPER-BOUND EXPRESSION.
It is not a lower bound on true coupling cost. The draft clearly preserves
this distinction and therefore does not assert a no-go theorem for the
original gauge model. Positive distance weights cannot improve this specific
shell upper bound.

The remaining target, a boundary-disagreement-localized full-block coupling
with controlled weighted cost and full Pfaffian tails, is genuinely absent
from the supplied inputs. A bounded cost per single near-boundary exterior
change would offset the surface/volume ratio. The present core-TV estimate
does not provide tangential localization of the shell.

## 5. Exact verifier: inspected and independently executed

Read every function of `outputs/verify_complement_response.py` and ran:

    python -I -B outputs/verify_complement_response.py

Exit code 0, independently obtained output:

    normalized_tilt ordinary sharp: 50 33
    pfaffian_derivative fixtures: 25
    full_pfaffian kernels rows detailed_balance remote_tilts: 64 768 4
    core_only_invariance_defect_TV: 57026869453545595314/317590918823089290259
    geometry 4d_shell periodic_tail: 98 96
    exterior_dependent_support: 1

The normalized tilt inequalities are evaluated exactly without logarithms.
The 4x4 antisymmetric fixtures check the Pfaffian square, first trace derivative
and mixed derivative. The 8x8 full Pfaffian is the determinant of a positive
tridiagonal 4x4 block in the correct orientation; its full normalized kernels
are invariant, adjacent overlapping compositions do not commute and are not
the union heatbath, and the core-only update has the exact positive defect
reported above. The distant-link tilt is nonconstant despite the lack of a
local-action connection to the updated site. The shell identity and torus
radial bounds are exact rational checks; the support-change fixture correctly
shows why a common weight alone cannot control changing supports.

These finite fixtures do not evaluate the original SU(2) integrals, determine
the physical compact constants, verify the unmet contraction hypothesis, or
formally verify the analytic statements.

## 6. Final integrated proof review

Read `outputs/complement_block_response.md` in full and checked its equations
(1)–(23). The integrated statement preserves the original positive intermediate
posterior, full ambient Pfaffian, joint uniforms, arbitrary rough shared
collars, and exact conditional denominators. It does not claim to estimate the
terminal signed denominator or to establish C15.

The additional far-block sum (22) is correct. For one exterior cell j, the
whole-block maximal coupling has failure probability bounded by

    C_P * sum_(x in B) exp(-2 alpha d(x,j)),
    C_P = pi^2 C_H n_g^2 / 4.

Multiplication by the weighted total block cost and
`d(i,j) <= d(x,j) + D` gives

    c_B(j;omega) <= C_P v exp(omega D)
                    * sum_(x in B) exp(-(2 alpha-omega)d(x,j)).

Every cell x lies in v translates, and every x in a block classified far has
`d(x,j)>q`. Splitting the remaining exponent into two halves proves

    sum_far c_B <= C_P v^2 exp(omega D)
                  * V_((2 alpha-omega)/2) exp(-(2 alpha-omega)q/2).

Thus neither the second v nor the half-exponent torus price is missing.
The diameter D=4(l-1) is valid, including periodic nearest-neighbour distance.
The exact shell expression (21), checked independently by expansion, is
`64(l^2-1)(l^4+4)/l^4`; its interpretation as a deficient majorant, rather than
a lower bound on original response, is consistently maintained.

Requested one final scope clarification: before (14)–(16), explicitly state
the imported high-beta threshold `beta >= max(1,beta_0,2K_0/t_h)` and
`0 < sigma <= s_0`, define the imported `t_h,b_*,R_h`, and distinguish the
chart half-width from the later geometric layer thickness h. I re-read the
revised passage: it now supplies these definitions, the thresholds, the
complete-stencil qualification, and the distinction `h_chart` versus h.
This finding is resolved. No other mathematical correction was found in the
final integrated proof.

**Final decision: accepted at the strict-partial scope.** The central all-distance
complement contraction remains unproved: the actual weighted full-block
coupling criterion (18) has not been established near the boundary, and
direct conditioning on the bad-connection complement would add an unpaid
exterior-dependent support change. The work provides a checkable actual
response bound and a precise obstruction to the stated crude coupling
estimate, not a no-go theorem for the model and not a complete mass-covariance
proof. No Lean theorem has been checked by this reviewer.

Signed: independent OpenAI Codex AI context `/root/independent_review`,
2026-12-02. This is separately attributed internal AI written-proof review;
it is neither external human refereeing nor formal verification.
