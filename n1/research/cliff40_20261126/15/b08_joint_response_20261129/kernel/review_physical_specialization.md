# Independent review of the complete signed physical specialization

29 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/joint_kernel_34`. This is a distinct internal AI analytic review,
not external refereeing or formal verification. Input remains PR 215,
`3734fd7bf60dbc9dc1726117697a5f45b7d5882e`.

**Reviewed result:** the complete signed determinant enclosure and
two-independent-history Ward numerator enclosure in
[the physical note](../physical/full_signed_current_enclosure.md) are
correct as pointwise finite-regulator inequalities. They retain the
unevaluated physical centers and radii. They supply no endpoint sign,
determinant exclusion, regular tuned mass or asymptotic family.

## Analytic review

I read the entire note and verifier and checked all six pinned source
hashes. I checked the original normalized-column dictionary against the
pinned complete longitudinal Gram, then independently verified the
following steps.

1. The width-eight commutator has the original half powers
   `(t-8)/2,(N-t-8)/2`, with the signed `T^6` commutator and no changed
   thermal cut. All four source placements in the two differences
   give separation offsets `0,+6,-6,0`, with coefficients
   `+1/4,-1/4,-1/4,+1/4`. The opposite coherent adjoint of the bare
   `S_0,T_0` sources gives the negative second difference in equation
   (9), whereas the electric/magnetic pair in (14) has the displayed
   positive sign. Both heterogeneous orientations are retained.

2. Inserting the complete source identities
   `S_0=gamma_0(chi^B-chi^E)` and `T_0=gamma_0 chi^E` gives exactly
   the `-4` interference coefficient in (12) and the signed electric/
   magnetic Gram determinant in (13). The source difference is not
   bounded by a norm of the total current by dropping that interference.

3. The complete determinant probe is
   `gamma_0[chi]-(c_1/c_2)[chi]`; its norm squared is
   `1-c_1^2/c_2^2`. Its mixed response has the minus sign in (15).
   Both current moments in (17) are required. Applying the general-norm
   centered Gram calculation gives (18), with no missing denominator
   or second-moment factor. The second density is exactly the full
   convolution, whose mass is `1/9`.

4. For the numerator, expansion of both antisymmetric tensors gives
   twice `(s_2 tau_1-s_1 tau_2)/c_2^2`. Their squared norms also have
   factors of two, so the quarter from the squared target pairing
   cancels the product of those two factors. Equations (26)--(27)
   therefore have the correct normalization. The multiplier is the
   product at two independent energies; it is not a one-history
   square. Both ordinary and `gamma_0` first and second moments remain.

5. The two electric/electric tensors in (27a) have coefficients `-2`
   and `+2` and cancel, including after the independent kernels.
   Expanding the remaining total-current/electric Gram reproduces the
   same signed electric/magnetic Gram in (13). The scalar cancellation
   in (27d) is exact. It supplies no sign because the remaining complete
   electric column and its signed mixed pairings are not controlled.

6. The complete Ward-defect identity is used only after integration of
   the original physical strip. All source/Pfaffian and normalization
   responses remain in (31)--(32). In particular two cubic `B_0` sources
   together with the mass insertion have an eight-gluino term, which
   is retained. The positive fixed-parameter Gram is not asserted to
   have a positive connected derivative. PR 211's explicit raw
   coefficient bounds are not applied to separate modular moments.

I also checked the admitted odd-period conversion of the differentiable
integer factors to common half-power representatives, and the strict
positive complete-current denominator. These use the exact inherited
source results; they are not new acceptance credit.

## Exact independent replay and byte binding

I inspected the full verifier and replayed
`python3 -I -B physical/verify_signed_current_enclosure.py`.
All **four** exact method groups and all **six** immutable source checks
passed. The stdout bytes equal the author's frozen receipt exactly.
The replay is recorded in
[physical_independent_replay.json](physical_independent_replay.json).
It adds no scientific group to the author's four groups.

The reviewed proof, verifier, receipt and registry hashes are bound in
[physical_reviewed_bytes.json](physical_reviewed_bytes.json).
The proof SHA256 is
`62063fb0cc8dc83e6c9ff7a96a8a5ebf40911ac5a472407a4711843aebf5a3a8`.

## Acceptance scope

No actual signed integrated center or covariance radius is evaluated
at `beta_N=4 log N`. No determinant interval is proved to exclude zero.
No physical mass bracket or rigorously small regular residual is obtained
for the required family. The auxiliary checks are algebraic method
checks and are not physical Wilson integrals. New completion credit is
zero; the reviewed score remains `1011/25=40.44`.
