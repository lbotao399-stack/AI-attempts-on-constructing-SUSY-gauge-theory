# Independent internal AI scope review — P12

**Disposition: accept the bounded algebraic results, exact finite counterexamples,
and explicitly conditional joining statements at the science commit below.**
I found no remaining mathematical objection at that stated scope after the
repairs described below. This does not accept B08 or C14, identify a physical
critical trajectory, certify a continuum result, or authorize a merge.

- Human operator: Guo Shaoyang.
- Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, separate agent
  `/root/scope_reviewer`.
- Reviewed science commit: `6291b756293bfa077c637d3783432fa20c3989f3`.
- Main input: `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.
- Packet: `n1/research/cliff40_20261126/16/shaoyang_same_witness_20261201/`.
- Classification: distinct **internal AI review**, not external human
  refereeing or formal verification. I did not author or edit the science
  files, publish comments, push, or merge. My own verifier and review were
  written in a separate reviewer directory.

## 1. Scope and source audit

I read the five source proof inputs directly from Git at these exact heads,
including the complete covariance/margin and signed-projection notes:

| Input | Full source commit | Scope retained in this review |
|---|---|---|
| #241 | `04194252743676671b7a84dc607601f5f37af3db` | Abstract admitted-chart and same-law matching implications; no actual fixed-output graph supplied. |
| #242 | `fbf6871ce7471c00c9fff0694faa8bd5a1161cc2` | Complete thermal current form on the logarithmic bare-coupling path; the determinant implication is on the original numerator zero set. |
| #245 | `6e08bd5efbb9995ed377675402aa3961b269e509` | Exact bilinear covariance identity at finite regulator; a separate cutoff-error statement with the original, untruncated normalization and no numerical onset. |
| #246 | `e5bb30e5900fd62b7ee42264d974b0359404d75d` | Same-radius signed source budgets for the actual conditional law; no unconditioned Ward-root matching. |
| #247 | `6cdea086509eac8902e4d9802f6fa7638901c949` | Signed physical numerator interface on `J_N`; neither integrated endpoint sign is supplied. |

I also read the applicable repository instructions and the unchanged B08/C14
acceptance text at `b1ad828db63243a62941cc7416fe970710ffc654`, and checked
the relevant inherited mass, source, original-coupling, sign and stiffness
inputs against the packet's source manifest. The manifest distinguishes the
main-pinned map from archived PR166; it does not silently update acceptance.
These open-PR inputs are reviewed as explicit premises, not granted acceptance
by their mere existence.

The mass cap `[-1/2592,1/2592]`, the narrower
`J_N=[max(-1/2592,-3/(25 log N)),1/2592]`, temporal antiperiodic Majorana
condition, periodic gauge/spatial boundary, original one-adjoint-Majorana
content and Pfaffian orientation have not been interchanged. Fixed conditional
depth adds `3^k | N`. The normalization `beta=4/g^2` really does force `K=1`
when the bare path is `beta=4 log N`; a factor-four conversion from another
coordinate convention cannot by itself identify the laws or the output graph.

## 2. Independent mathematical findings

### B08 relative normalization and covariance

Expanding both bilinear covariances gives exactly
`K_D=A1*T2-A2*T1`, including for complex amplitudes and nonsymmetric
two-replica couplings with the declared two marginals. The original
`(Zg/Z)^2` factors cancel against `c2^2` in both the determinant and Ward
numerator. This removes the need for a *numerical* physical-vacuum lower
bound for those relative quantities, but does not remove the nonzero-vacuum
or current-positivity premises and gives no C14 source bound.

The retained sufficient test is correct: reverse triangle first gives
`|K_D,R| >= M-R_cov`; dividing by the untruncated `A2^2` and using
`0<A2<=U2` gives `(M-R_cov)/U2^2-epsilon`. Its strict threshold is
`M-R_cov>epsilon*U2^2`. A retained `Z_R` requires `(Z_R/Z)^2` conversion;
an uncorrected common-exterior product or a truncated current changes the
quantity. Taking the real part of each factor before multiplication is also
invalid. The supplied negative controls address these distinctions.

### Source reference, changed law and terminal weights

The same-base reference change is valid with its exact compensation:
`E_nu_c(f/p_c)=(Zg/Zc) E_q f`. A difference between reference names alone
is therefore not an obstruction.

For an actual base-law change with the same `p,p_c,M_r`, split the old
positive and negative Pfaffian expectations as `a-b/2` and `b/2`.
The new signed denominator is at least
`l*a-(l+u)*b/2`, while source excess plus twice the negative part is at
most `u*(s+b)`. This proves the stated bound, its monotonic use of supplied
`a0,s0,b0`, and its improvement over `l*a0-u*b0`. The minimal fixture
attains the new bound at zero mass and at the negative endpoint.

The weighted-measure-error version follows from two direct integral
triangles with the **same old comparator normalization**. Its dependence
on `|p|` and `M_r` cannot be replaced by unweighted total variation without
an envelope. Neither derivation divides by the physical Pfaffian. Zeros
and saturated coefficients remain present.

For terminal disintegration, the outer measure must be proportional to
`Zc(v) lambda(dv)`. Fubini then gives the three global budgets as its
conditional averages. A bound only at the identity terminal does not bound
these averages. A terminal conditional law is not automatically comparable
to the unrestricted law by a bounded density ratio on one common space.

### Minimal finite counterexamples

I independently expanded the exterior products using tuple-index monomials,
separately from the author's bit-mask implementation. The one-pair source
polynomial is `p+eta1*eta2` with the stated integration orientation; its
saturated coefficient remains one at `p=0`. At the same mass and radius,
the two base laws give source ratios `4/3` and `4`. Negative endpoint
Pfaffians and positive integrated partitions are simultaneously retained.
Two atoms are minimal for distinct normalized laws, and one pair is minimal
for nontrivial fermionic saturation. This minimality is relative to those
declared properties, not a Wilson realization theorem.

For the second fixture, the complete external polynomial is exactly
`(1+eta1*eta2)(1+F_v*chi1*chi2)` and its weighted coefficient maximum is
one on the stated interval. Conditional and integrated roots differ by
`d/4`; the integrated coefficient at the conditional root is `d/4`.
Nilpotence makes the corresponding logarithmic quadratic coefficient
identical. Thus perfect source control alone does not identify these two
scalar roots. Neither scalar is claimed to be a Wilson Ward mass.

### Mass window and inherited-law corollary

For `A>=0`, direct comparison of both enclosure endpoints with `J_N`
proves the inclusion and strict-below equivalences in (9) and (10).
Using the upper alpha endpoint for inclusion and lower endpoint for
exclusion is correct. The program's rational logarithm bounds and the
certified tests are conservative. At `alpha*K=c`, the remainder still
matters. The volume-tail exponent only supplies a sufficient upper-bound
mechanism; failure of that mechanism is not growth of the actual ratio.

I read the inherited main stiffness-response note in full at blob
`547cf2ea182fe6d0a62cb95f7e65bbafa5b55fed` under the main input above.
Its strict stiffness dependence and divergence are inherited hypotheses
of the new joining corollary, not P12's new proof. For fixed `k` and a
subsequently fixed `rho`, `alpha_k(rho)>=c+2eta` and
`e_N log N<=eta` give
`m_sc<=-(c+eta)/log N<-c/log N`; the other displayed inequality gives
`m_sc>=-d`. This proves (12) and refutes a universal, kernel-independent
window claim for this actual family of conditional kernels. It changes
the auxiliary conditional kernel, whose normalized full integration leaves
the original physical Ward amplitudes fixed. It says nothing about the
default stiffness's root, a numerical stiffness, or an accompanying C14
budget there. The constants and thresholds depend on the fixed chosen
stiffness. The packet states these limitations explicitly.

The `N=432` negative-Pfaffian example is used only for mass-window membership
and to retain the possibility of negative sectors. Its inherited sign
certificate was not recomputed in this review. Its gauge cost has not been
converted into a probability or an integrated obstruction.

### Root-only joining statement

Continuity and strict opposite signs of the raw original numerator give
a zero by IVT. Same-law source control on every candidate zero makes the
vacuum positive there. The complete-current `rho` condition then makes the
determinant positive at that zero. The corrected retained certificate is
an alternative determinant route. Nonvanishing away from the numerator
zeros is unnecessary for this finite existence conclusion. Paying a
nonzero normalized error with the current-relative route additionally
needs the actual lower anchor `W/c2^2`; positivity alone is insufficient.
An exact zero and a nonzero denominator do not establish transversality,
uniqueness, an admitted fixed-output graph or a critical family.

## 3. Adversarial checker findings and repairs

The first reviewed draft did not explicitly require continuity of the raw
numerator or positivity of the original current. Opposite endpoint signs
alone admit a discontinuous no-root function, and a positive upper bound
on `A2` does not assert `A2>0`. Common empty or non-text identity fields
could also pass if repeated across suppliers. I reported these issues;
the author independently tightened the same gaps before the pinned
science commit.

The reviewed version requires four explicit cited analytic hypotheses:
continuity, positive original current, positive comparator, and complete
same-law source representation. It rejects missing, empty, non-text and
common unknown-placeholder declarations. It also binds explicit history
parameters, including kernel stiffness, into the common witness identity.
My later literal `unknown` attacks reject correctly.

The resulting contract is a **conditional input checker**. It checks
declarations and sufficient rational inequalities; it does not verify the
truth of a citation or establish an actual interacting estimate. A user
can still write a false nonempty claim, as in any declaration-based
interface. The output and proof expressly deny physical or scientific
acceptance, so this is a stated boundary rather than a remaining theorem
claim. `--actual` is the supplied source-audit snapshot, not a generic
proof assistant. Exact equality of domain declarations is conservative;
valid conversions require a separately proved conversion before intake.

## 4. Verification actually executed

All final computations below ran on the already authorized RDC device,
MacBook-Pro-3.local, using Python's standard library and CPU only. The
remote repository had a clean worktree at the exact reviewed science
commit before and after the checks. No physical Haar integration, GPU job,
Lean proof or external review was performed.

The exact commands, output exit codes and output hashes are in
[`review_run_receipt.json`](review_run_receipt.json). The independent
program and results are [`independent_verify.py`](independent_verify.py)
and [`independent_results.json`](independent_results.json).

| Executed check | Result |
|---|---|
| Independent verifier with `--expected-commit 6291b756293bfa077c637d3783432fa20c3989f3` | Exit 0, `PASS`. |
| Author `verify.py` | Exit 0, `PASS`; 23 candidate negative controls, plus its stated finite checks. |
| `witness.py --source-check` | Exit 0; all 26 pinned source blobs and SHA-256 hashes match. This certifies bytes only. |
| `witness.py --actual actual_inputs.json` | Expected exit 2, `REJECT_INTAKE`, 27 recorded reasons. |
| `witness.py --candidate finite_candidate.json` | Exit 0, `PASS_CONDITIONAL_INTAKE`; finite auxiliary fixture only. |

The independent verifier adds 120 exact complex three-state covariance
cases with nonexchangeable couplings, 1,273 three-state density-transfer
cases, 1,060 weighted base-measure comparisons, 4,000 compensated
nonconstant-reference identities, 14 tuple-based full exterior polynomial
checks, 240 direct mass-enclosure comparisons, 18 independent telescoping
log-series comparisons, and 166 rejected adversarial candidates. These
checks falsify common implementation mistakes and verify the finite
instances they execute; the analytic arguments above are separate.

### Bound science bytes

| File | SHA-256 |
|---|---|
| `PROOF.md` | `6ae649cd8c6cf3a222b75ae7351af007e339fde1c12a9921ad7685982d40d752` |
| `witness.py` | `e8be51beb1f9c6aeee3828b04dc28290886e170b22882c75b73ff13cd3e7dd1c` |
| `verify.py` | `38fa84bab8d7670a8229af3a6f4bd51bd845cba3358368fcb0c78e70e8056720` |
| `actual_inputs.json` | `c7774f194d5a1f637c64939819e2c1bf104b73d9dd217c694567a078ccb54498` |
| `finite_candidate.json` | `364a6dd032522e61444dabaf0cf81dbd21125f2750a0fc7eb407065f19b81e48` |
| `README.md` | `af5f12fa8006b7936fc178768b2a7636495203136b75e420b998c353dc4f1ce6` |
| `sources.json` | `bdf1c10b01d14c232c52ea2ae74e194974d40fd6ad6687c927bf00e70ba65ad9` |

## 5. Acceptance and handoff

The original B08 criterion still requires an interacting critical trajectory
in the common locality and physical-source domain. C14 still requires the
physical-resolution normalized source/composite estimate, with saturation
and the actual gauge law. Neither full criterion is proved by this packet.
The source comparison bound, minimal inference counterexamples, arithmetic
window obstruction and conditional root bridge are useful bounded research
results. They receive no new milestone or score acceptance in this review.

The next physical supplier is still a signed endpoint certificate together
with one quantitative determinant route, on one actually admitted path,
followed by source control at the same physical zeros with the actual
radius, history parameters, maps, contacts and law. The five pinned PRs
do not yet supply that conjunction. A default-stiffness conditional scalar
root cannot be substituted for the physical Ward root without a theorem.

This review records no unresolved objection to the bounded claims at the
bound science bytes. Repository CI, any later changes, maintainer authority
and all merge gates remain separate. This report supplies **no maintainer
merge authorization** and requests no scientific acceptance update.

Signed: `/root/scope_reviewer`, OpenAI ChatGPT, GPT-6 Astra Pro — distinct
internal AI reviewer of science commit
`6291b756293bfa077c637d3783432fa20c3989f3`.
