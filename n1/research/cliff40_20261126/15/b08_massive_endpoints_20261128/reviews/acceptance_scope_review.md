# Distinct acceptance and scope review of the massive endpoint packet

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/independent_science`. Date: 27 November 2026, America/Los_Angeles.
Original Wilson–Majorana route, Issue 149, task `cliff40-15`, PR 166.
Exact scientific input: `47c86c54fef029f2fd68d024d02c39a605bd7459`.
This is an **internal AI review**, not external human refereeing or
formal verification.

**Verdict: accept the two stated ordered-reference results and the
explicit conditional physical-current certificate. Do not complete
B08.3, B08.4, or B08.5 and do not award new credit. The unchanged
accepted Wilson score remains `202/5 = 40.40`.**

## 1. Authorship and independence

The fixed-mass reference theorem is authored by `/root/tuning_analysis`;
the finite-period complete spatial-zero determinant floor is authored
by `/root/acceptance_audit`; the relative-current certificate is authored
by `/root`. I authored none of those three results. My separate
[analytic review](massive_reference_analytic_review.md) records an
independent derivation and complete spinor-trace replay of the first
two results.

During discussion I suggested an alternative tolerance of `1/8` with
different rational bounds for the relative certificate. That suggestion
was not adopted. This review checks the coordinator's unchanged
`1/32` hypothesis and displayed constants. No accepted result depends
on my unused alternative. I requested that the certificate explicitly
state `N>=36`, which the coordinator added before this final review.

The coordinator's replay of another agent's review script remains a
coordinator replay; it is not counted as an independently performed
review action. The commands listed below were actually run by this
reviewer on the staged packet.

## 2. Exact existing acceptance

I read the unchanged canonical B08.3–B08.5 entries in
`n1/milestones/ledger.json` and both assessment files. B08.3 requires
actual Wilson bare masses on the prescribed interacting coupling data,
at every required cutoff, with either exact original Ward-mass zeros
or quantified residuals whose product with `N` tends to zero. Its
existing text explicitly excludes fixed-period ordered weak-coupling
roots as sufficient evidence. If physical output coupling is prescribed,
the mass and that coupling must be solved together.

The accepted prescription keeps the original mass cap and complete
physical Ward readouts, with `g_N^2=1/log N` in this packet's proposed
comparison. B08.4 separately requires compatible additive tuning on one
interacting trajectory. B08.5 separately requires the critical locality
and complete physical-source domain and identification with the soft-mass
coefficient of the full renormalized local output.

The new packet changes none of these statements, none of their weights,
and none of the route statuses. It creates no smaller scoring gate.
All three canonical metadata files inspected here have their exact
input-tree blobs; the snapshot records this byte-level check. Their
route totals remain native original 25, native four-corner 26, and
Wilson–Majorana `202/5`.

## 3. The two reference results retain their actual scope

The [fixed-mass calculation](../reference/fixed_mass_reference_endpoints.md)
starts from the full compact reference obtained by taking `g` to zero
at each fixed period. It then takes the large-period limit at a fixed
nonzero mass. It retains the complete spatial sum, both antiperiodic
images, every original spinor and clover contraction, and the compact
harmonic contribution. Its nonzero leading determinant is calculated
before dividing to obtain the mass limit
\[
\lim\mathfrak m_{N,0}(m)=\frac{m(2+m)}{2(1+m)}.
\]
Its uniformity is on compact subsets of the punctured mass cap. It
does not assert uniformity across zero mass or a rate transferring the
reference to the simultaneous interacting coupling.

The [finite-period floor](../zero_mode/complete_zero_mode_determinant_floor.md)
bounds the complete reference determinant. Its justification is an
exact nonnegative remainder decomposition of the full two-index
expression. It does not infer a lower bound merely from computing the
determinant of selected source entries. The retained spatial-zero term
includes both the nonconstant electric contribution and the compact
harmonic curvature. The explicit floor preserves its exponential scale
and vanishes at zero mass, where the previously established separate
nonzero-momentum reference floor remains applicable.

I approve these bounded mathematical statements. Neither is an
actual positive-coupling endpoint estimate.

## 4. Independent check of the relative-current certificate

The [certificate](../relative_current_endpoint_certificate.md) is now
explicitly restricted to `3|N`, `N>=36`, `t=N/3`, and a fixed nonzero
mass in the original cap. The imported full-current result gives
`c_2>0` in this domain. Division by the actual `c_2` is therefore
legitimate before the Ward determinant has been proved nonzero.
It leaves all original Ward products and their independent
integrations intact.

The five hypotheses concern actual fully integrated ratios. They are
not statements about an unnormalized source estimate or a vacuum
coefficient. A common positive amplitude factor cancels from all five
ratios and from the Ward mass. Thus the certificate does not require
the interacting signal to retain the bare reference decay exponent.
This cancellation does not prove that the five ratios are close.

I checked the complete error calculation with tolerance `1/32`.
The reference normalized determinant and signed numerator both lie
in `[4/9,1/2]`. The respective error budgets include all linear and
quadratic terms and are
\[
\frac{65}{1024},\qquad \frac{131}{1536}.
\]
The stated floors are consequently
\[
\frac49-\frac{65}{1024}=\frac{3511}{9216}>0,
\qquad
\frac49-\frac{131}{1536}=\frac{1655}{4608}>0.
\]
The lower and upper comparisons for the mass follow from the exact
positive margins
\[
\frac{1939}{9216},\qquad \frac{535}{2304}.
\]
Hence the conditional result
\[
\frac12\sinh|\log(1+m)|
\le\frac{m}{|m|}\mathfrak m
\le2\sinh|\log(1+m)|
\]
and both rational cap-endpoint margins are correct.

The verifier checks all 32 corners of the five-coordinate error box
for each of the two mass signs. Each tested expression is affine in
each separate error coordinate, so those 64 signed corners cover
the full error box. The remaining continuous reference parameter is
checked by exact quadratic extrema on the entire interval `[0,1/3]`.
This is an exhaustive check of the declared algebraic certificate,
not sampling of a physical integral.

## 5. What is still missing

The proposed endpoint route still needs both of the following physical
suppliers:

1. A proof of the actual five-ratio comparison, or another sufficient
   physical sign/residual estimate, at the prescribed coupling for
   every sufficiently large admitted cutoff. The ordered reference
   convergence alone supplies no such comparison.
2. An admissible intervening numerator zero or the permitted small
   original-mass residual witnesses. Even conditional opposite
   endpoint numerator signs do not exclude a common numerator and
   determinant zero. At an original numerator zero the existing
   common-zero theorem gives the precise admissibility test
   `(tau_1,tau_2)!=(0,0)`; it does not prove that this test succeeds.

Neither supplier is established in this packet. No original interacting
`N=36` integral was evaluated, no successful actual critical point is
claimed, and no cutoff sequence meeting the original scaled-mass limit
has been constructed. No uniqueness, bounded-mixing, full ultraviolet
closure, or mass-gap requirement is added to B08.3 by this review.
The acceptance's alternative complete existence proofs remain allowed.

## 6. Actual verification and accounting

I ran the three staged primary verifiers by their absolute local paths,
recorded in the snapshot. Their equivalent repository-root commands are:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/reference/verify_fixed_mass_reference_endpoints.py --check
python3 -I -B n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/zero_mode/verify_complete_zero_mode_determinant_floor.py
python3 -I -B n1/research/cliff40_20261126/15/b08_massive_endpoints_20261128/verify_relative_current_endpoint_certificate.py
```

All passed with exactly
\[
\boxed{11+6+9=26}
\]
declared primary grouped scientific checks. The separate provenance
checks, reviewer replays, number of scalar assertions within a group,
and repeated execution of the same checks are excluded from this
primary total. My earlier separate seven-group replay is a reviewer
check, not seven more primary results.

The programs verify the finite algebra and stored certificate contents
they actually execute. The complete arbitrary-period reference claims
rest on the written analytic proofs and their pinned inputs. Neither
the finite programs nor this internal AI review supplies the missing
interacting existence theorem.

The score conclusion is therefore
\[
\boxed{\frac{202}{5}+0=40.40,}
\]
and the requested `40.60` remains unproved under the unchanged map.
