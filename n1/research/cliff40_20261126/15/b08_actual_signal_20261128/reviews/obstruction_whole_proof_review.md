# Distinct whole-proof review of the action/source certificate obstruction

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/scope_454`. Author reviewed: `/root/current_sign_454`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3, PR 166.
Immutable input: `db0a458c9ade46752a5707064ee9f1e0166d0bdb`, tree
`6da8e88c63de96d5ff8edd83dca3d97cabe8bf13`.

**Decision: accept the exact obstruction at its stated constant-margin
scope. No actual integrated sign or admissible mass is proved; no new
milestone credit follows.**

This is a separately tasked internal AI review, not external human
refereeing or formal verification. The reviewed manuscript, script,
finite output and source hashes are pinned in
`obstruction_whole_proof_review_receipt.json`. The reviewer suggested
explicit scope limitations and a real-coefficient convention check;
the central-field construction and the obstruction are the author's.

## 1. Original field and normalization

I checked the actual four-leaf clover and the normalization
`A=S_W/4` against the immutable original current source. The complete
periodic field with temporal links equal to the identity and spatial
links equal to `(-1)^(x_0)` times the identity has every temporal
plaquette equal to minus the identity and every spatial plaquette equal
to the identity. The temporal seam has the required sign because N is
even. The original antiperiodic Majorana prescription is untouched.

Each complete clover is zero because every oriented plaquette equals
its inverse. The action is exactly

\[
A=3N^4\cdot2+3N^4\cdot0=6N^4.
\]

Every first link derivative of the gauge action vanishes: the complete
trace contains one traceless original generator. The second-derivative
coefficient is also exact. On a single plaquette, summing all three
generator directions and all four distinct links gives

\[
\sum_{e,a}X_{e,a}^{2}
\left(1-\frac12\operatorname{tr}U_p\right)
=\frac32\operatorname{tr}U_p.
\]

Summing all `6N^4` original plaquettes therefore gives

\[
\sum_{e,a}X_{e,a}^{2}A=3(6N^4-A)=0
\]

at the displayed field. This is the sum of second derivatives. The
individual second derivatives are not asserted to vanish.

The witness belongs to the original compact Wilson integration domain.
It need not satisfy the smooth-field event from the preceding input
packet: a constant-margin certificate from that input claims an
inequality on the entire original gauge domain.

## 2. Complete raw source derivatives

Every direct raw readout `widehat c_i(U), widehat s_i(U),
widehat tau_i(U)` is a finite sum of the complete two-Majorana minor
times its original sink and probe clover rows. For the two differentiated
currents both centered translates remain, with their exact coefficients.
This polynomial representation holds on every Dirac-kernel stratum;
there is no inverse-matrix argument at a singular field.

The literal four-clover paths place the probe's link time anchors in
`{N-1,0,1}` and all sink anchors in
`{t-2,t-1,t,t+1,t+2}`. With `t=N/3` and `N>=36`, these sets are disjoint.
Spatial summation changes no temporal anchor. Thus no one original link
can differentiate both zero source rows.

The full product rule, including all derivatives of the minor and any
polynomial coefficient, proves that each readout's value, every first
link derivative and every second derivative in one link direction are
zero at the witness. The only second-derivative term without an
undifferentiated source row contains a first derivative of each row;
support separation makes it zero as well. This remains true for the
real and imaginary coefficient parts separately.

Mixed second derivatives in different links can be nonzero. They are
absent from the stated scalar weighted Haar generator. The proof
correctly makes no assertion that the entire source Hessian vanishes.

## 3. Entire stated correction class

The manuscript permits any polynomial of the separate history actions,
plus any polynomial multiple of the six complete direct raw readouts,
with coefficients depending on every link in every history. No degree
restriction is used.

Every raw-readout multiple has zero value and zero required first and
second derivatives by the complete product rule. For the action
polynomial, the chain rule contains action gradients squared and the
summed action second derivatives, all zero at the witness. Since the
generator differentiates one history at a time, no additional
cross-history second derivative appears.

The actual two-history numerator and determinant kernels vanish at the
product of these fields. The original four-history residual kernel also
vanishes there. Therefore, for every correction in the stated class,

\[
\boxed{F+\mathcal L_{\beta,r}H=0.}
\]

It cannot have a strictly positive constant lower bound on the full
domain. The statement holds for every even admitted N and every fixed
positive beta. It therefore includes the displayed unit-coefficient
family and any allowed single fixed positive K_0 family, without
changing the canonical coupling criterion.

There is no conflict with the input's engineered sign-changing positive
example: its auxiliary kernel equals one at the balanced product field.
The new obstruction concerns the actual Ward kernels, which equal zero
there, and the specified correction class.

## 4. Necessary limitations checked

The final manuscript preserves all of the following limitations.

- A corrected polynomial may be nonnegative everywhere, vanish at this
  field and be positive on an open set. That would prove a positive
  integral and is not excluded.
- Unrestricted scalar corrections, corrections containing appropriate
  source derivatives, and general vector divergence corrections remain
  possible.
- The complete raw defect `b_i` is outside the displayed source ideal.
  Its cubic sink need not have the second clover factor. An integrated
  Ward rewrite cannot be imposed as a fixed-field identity to bring it
  inside the obstruction.
- The actual integrated numerator may have either sign; this proof does
  not decide it or exclude a critical mass.
- No field, spinor output, clover leaf, Majorana minor, thermal sign,
  independent history, cubic defect or normalization response has been
  removed from the physical prescription.

These are mathematical boundaries of the theorem, not proposed changes
to the physical model. In particular the result is not a no-go theorem
for the actual Haar-certificate method or for physical tuning.

## 5. Verification actually performed

I read the entire proof, the three source documents used by the author,
and the complete finite verifier. I ran the final author verifier with
its explicit source root and output in the reviewer's owned directory;
all four declared primary groups passed. Its recorded initial symbolic
substitution error is a repaired checker error, not an unreported
physical failure. I checked the final product-rule substitution directly.

I also wrote and ran `review_obstruction.py`, independently constructing
the original four closed clover words and the original generator
Casimir. At N=36 it gives

\[
A=10\,077\,696,\qquad
\sum_{e,a}X_{e,a}^{2}A=0,
\]

with probe anchors `{0,1,35}` and sink anchors `{10,11,12,13,14}`.
At N=42 it gives

\[
A=18\,670\,176,\qquad
\sum_{e,a}X_{e,a}^{2}A=0,
\]

with probe anchors `{0,1,41}` and sink anchors `{12,13,14,15,16}`.
The exact finite outputs are in `obstruction_independent_replay.json`.
The arbitrary-period and arbitrary-polynomial claims rest on the written
parity, support, product-rule and chain-rule proofs. No complete
physical gauge or Majorana integral was executed.

The four author groups remain four primary groups. Reviewer replays,
additional local checks, source hashes and individual closed words do
not increase that count or supply a new scientific completion leaf.

## 6. Acceptance consequence

B08.3.3 and B08.3.4 still need their actual paired physical signs.
B08.3.5 still needs actual admissible masses or the full quantified
original scaled-mass residual construction. The obstruction supplies
none of these and does not prove the possible separate admissibility
supplier identified in the scope audit.

\[
\boxed{\frac{2021}{50}+0=40.42<40.45.}
\]

No weight, refinement, physical target or canonical record is changed
by this review.
