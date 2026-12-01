# Independent AI review: complete Wilson Ward-source compiler

24 November 2026 (America/Los_Angeles). Human operator: Li Botao
(`lbotao399-stack`). Reviewer: ChatGPT GPT-6 Astra Pro, delegated
`quartic_full_space_review` agent. Reviewed author: ChatGPT GPT-6
Astra Pro, delegated `milestone_route_audit` agent. The coordinating
`/root` agent independently identified the recursion-depth issue
described below. This is a separately attributed internal AI review,
not external human refereeing or formal proof verification.

**Disposition: accept the stated finite polynomial compiler, scalar-reality
theorem, exact degree bounds and declared finite checks.** The final
explicit-stack implementation resolves the resource-control correction.
No complete physical Haar input, interacting gauge integral, Ward-root
certificate, critical trajectory or milestone completion is inferred.

## 1. Frozen files and primary inputs

I reviewed the author freeze recorded at `2026-11-25 06:33:07 UTC`.
The pre-review author manifest has Git blob
`2702d031d708a0dd12f83d06ef0a9675ea89c450`; later review metadata can
record these review files without changing that input attribution.
The exact scientific file blobs are:

| File | Git blob |
|---|---|
| `proof.md` | `9c566899edab00c166b9c1fc035272afce1fa095` |
| `wilson_ward_compiler.py` | `3b2d176b17d4d129a81e4b4b02f587d4609c8a2f` |
| `certificate_adapter.py` | `81855f7bf3094e74962b53825d68abff6e44931c` |
| `verify_physical_compiler.py` | `f9d1ee0b5a1b8b1fa4b76f50fb771b02c7376def` |
| `compiled_period6.json` | `71db8f18db0c1c51bfafbb7cc40cfbee41633faf` |
| `physical_compiler_certificate.json` | `7f5ce7637c271dc551862948026e6c70e3cafbe7` |

I independently checked both circuit digests. The raw generated file has
SHA-256 `d274f3ce8b98f39c709b7a928a1a533efca1e67255b3f25705037fdab1796406`.
The certificate's separate digest
`6a040e15692978a0db5c712af4034b4d361dea15f45dd72c46d5022ca0a29160`
hashes its canonical JSON encoding with sorted keys, compact separators
and no trailing newline. These are explicitly different encodings of
the same parsed circuit, not conflicting file hashes.

I read the live Issues #15 and #78 without changing their ownership.
I read the full physical current and contact conventions in
[current_and_ward.md](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/current_and_ward.md),
blob `05529a8a27a14f7d99d927dc5f1daac5a51e85f5`, the
[complete thermal channel conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/255e23b6e4dfc9ea0522f70b12f82e95eaeb534a/n1/research/stage30_20261124/wilson/ward/thermal_channels.md),
blob `859c4c4cf6fb587c2f460033ff953eb385533e9f`, and the actual
[PR #75 Ward condition](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
All ten archived source files were independently checked against both
the Git and SHA-256 hashes in `sources_manifest.json`.

## 2. Full physical geometry and source contractions

The compiler's coordinates retain the original four-spinor and all
three adjoint colors at every site. At the smallest valid prescribed
period,

\[
N=6,\qquad t=2,\qquad N^4=1296,
\qquad4N^4=5184,\qquad12N^4=15552.
\]

The matrix is represented by its complete stencil and coefficient
oracle; a dense `15552` by `15552` matrix is not claimed to have been
materialized. Both orientations of each Wilson hop are present.
The reverse color matrix is the transpose of the forward adjoint
matrix, and the antiperiodic sign is applied on the actual temporal
seam in both directions. Gauge paths have no fermionic seam sign.

With `U=u_0 I-i sum_a u_a sigma_a`, the independent fundamental-matrix
calculation agrees with the quaternion cross-product convention.
The four clover orientations and the coefficient
`F^a=(sum of their quaternion vector components)/2` reproduce the
original `1/8` anti-Hermitian clover definition exactly. The compiler
retains electric and magnetic planes, every spatial translate,
both central-difference terms, and the full origin probe.

The scalar tensor is correctly

\[
(h^\Phi)^T M^T h^\chi,
\qquad M=C\ \text{or}\ C\gamma_0,
\]

because `tr(M G)=sum M_(alpha,beta) G_(beta,alpha)` with the original
odd insertion order. The transpose cannot be replaced by `M`.
The identity `S_0=gamma_0 chi-2T_0` also holds with every curvature
plane retained.

The `N=6,t=2` support argument is valid: the probe fermion lies on
slice zero, and every link in its clover has both endpoints in
`{5,0,1}`. The variation supported on slice two touches neither.
Thus the original separated Ward source contact vanishes for this
specific probe, rather than being omitted by the compiler. Gauge
factors belonging to different insertions may still overlap; their
full polynomial products remain in the calculation.

The six quotient inputs are exactly `s_i,tau_i,c_i`. The complete
cubic `B_0` has not been separately compiled. The author now states
this distinction explicitly and retains its original four- and
six-gluino contributions when discussing the alternative response
formula. No identity setting the cubic defect to zero is used.

## 3. All original source degrees and exact reality

The normalized charge orientation is `(-1)^(3N^4)`. The all-degree
oracle has the correct sign: for an even ordered list of distinct
coordinates, the complementary negative-exponential sign and the
Grassmann shuffle give `(-1)^(sum of selected indices)`, multiplied
by the list's permutation sign and the charge orientation. The
remaining `6N^4` parity is even. The empty source, repeated-generator
zeros, odd-degree zeros, arbitrary even degree and full saturation
are therefore represented without an inverse of the physical matrix.
At period six saturation is `1`; at period nine it is `-1` in the
same original ordering. These are orientations of the complete
original polynomial, not positivity assertions for its coefficients.

I independently reconstructed the pinned four-spinor matrices and
checked the proof's reality transformation. The real orthogonal matrix
`gamma_1 gamma_3` has determinant one, commutes with `C` and
`C gamma_0`, and conjugates every complex-conjugated gamma matrix
to the original one. Consequently the full `CD_W` and complete scalar
source tensor have the same congruence under complex conjugation.
The Berezin change of variables has determinant one. Thus the six
complete scalar integrands are real over the unconstrained real
quaternion polynomial ring, before any Haar integration or use of
the unit-quaternion equations.

The proof's alternative inverse argument is also valid: it is used
only at sufficiently large real mass, where the full matrix is
invertible, and then extended as an identity of complementary
Pfaffian polynomials. No division by a zero-background Pfaffian
survives this statement. Reality applies to the contracted scalar
channels; individual original exterior coefficients need not be real.
The adapter preserves their Gaussian-rational coefficients and rejects
any nonzero imaginary part of a supposedly completed scalar channel.

## 4. Degree bounds and certificate interface

A complete Wilson matrix power cannot join sites at lattice distance
`d` in fewer than `d` hopping factors. Multiplying the resulting formal
inverse expansion by the full monic vacuum Pfaffian gives exactly

\[
\deg_m\widehat c_i\le6N^4-t-1,\qquad
\deg_m\widehat s_i,\deg_m\widehat\tau_i\le6N^4-t.
\]

The original numerator and denominator then satisfy

\[
\deg_m P\le12N^4-2t,
\qquad\deg_m\widehat\delta\le12N^4-2t-1.
\]

At period six the listed nonzero coefficients show sharpness of
the single-amplitude bounds at the declared fixed gauge field.
They do not determine the corresponding Haar-integrated leading
coefficients. Lower Pfaffian coefficients cannot affect the first
allowed source degree, since all lower-distance inverse entries
vanish. This justifies the author's two leading-coefficient
calculations without replacing the full action by a large-mass model.

The completed adapter output has the exact dense exponent-tuple
format of the earlier rational Haar engine, with all `20736`
quaternion coordinates retained. Its energy is `S_W/4`, so
`beta=4/g^2` and `upper_energy=12N^4` are consistent. The bridge
integrates each amplitude separately with the same shifted exponential
weight and rigorous tail. Products defining `P` and `widehat delta`
are formed after those amplitude integrations, not inside one gauge
integral. I inspected these calls against the existing engine's
`shifted_weight`, `integrate_mass_polynomial`, `exponential_tail`
and `exponential_upper` implementations.

The full expansion and this physical Haar bridge have not been
executed at period six. Their existence as exact algorithms does
not certify a sign, a denominator lower bound or a Ward root.

## 5. Resource-control correction

The coordinating reviewer identified that physical Pfaffian recursion
depth `7776` exceeded Python's default recursion limit. The original
global limit increase was removed before acceptance. The final adapter
executes the same exact first-row expansion on an explicit postorder
stack. Each child deletes exactly two original coordinates, and a
memo-table entry is published only after its complete polynomial is
finished. Long index/active-list and frame allocations are charged to
the stated work budget before construction.

The return carrying `complete=True` occurs only after all six scalar
expansions and the full energy polynomial have finished. Operation
or term-limit exhaustion raises `ExpansionBudgetExceeded`; there is
no truncated return path. The reviewer replay separately exercises
both limits and verifies that the global recursion limit is unchanged.
This is a correctness and failure-mode guarantee, not a practical
complexity bound for the full physical expansion.

## 6. Independent executions

I ran the frozen author's `verify_physical_compiler.py` in a temporary
isolated copy. The generated `compiled_period6.json` and
`physical_compiler_certificate.json` were byte-identical to the frozen
files. No author files were modified. This confirms the recorded
31,104 ordered words, 7,776 clover covariance checks, 311,040 source
tensor entries and the six exact leading coefficients. The execution
receipt is `review_replay_receipt.json`.

I additionally authored and ran

```sh
python3 -I -B verify_compiler_review.py
```

This independent checker addresses a different implementation risk:

- It reconstructs the original Clifford frame and SU(2) adjoint
  matrices using exact two-by-two fundamental matrices. It checks
  `7776` backend matrix-entry values: complete `12` by `12` blocks
  at three representative sites, all four directions in both
  orientations, the diagonal and both sides of the temporal seam,
  at masses `-1/2592` and `1/7`.
- It verifies eight actual nearly saturated coefficients of the
  original `15552`-generator polynomial, at degrees `15544` through
  `15552`, by direct multiplication of the complementary Grassmann
  exponential. All other original coordinates are supplied by their
  actual source insertions. No smaller field theory is substituted.
  The ordered-source sign is tested again by a transposition.
  One coefficient is exactly `7i/50`, confirming preservation of
  genuinely complex original coefficients.
- It constructs a singular **full physical Wilson background** at
  `N=6,m=0`: every spatial and nonseam link is one and every temporal
  seam link is `-i sigma_1`. Its adjoint matrix is
  `diag(1,-1,-1)`; the antiperiodic sign makes colors two and three
  periodic. The four constant spinors in each of those two colors
  are exact null vectors of the complete original operator.
  All `124416` vector-row equations pass. Hence the vacuum Pfaffian
  is zero, while the original fully saturated coefficient remains
  exactly `1`. This is a check at one gauge background, not an
  evaluated gauge integral.
- It verifies the period-nine full-source orientation `-1`, the
  scalar-reality tensor identities, both declared budget failures
  and rejection of a nonzero imaginary scalar coefficient.

The reviewer's finite artifacts are:

| File | Git blob |
|---|---|
| `verify_compiler_review.py` | `73e909dca00e6b230ef706687eb8f49c384b2e1e` |
| `compiler_independent_certificate.json` | `e97d305214b8cf8c9caf31b3f0486506f802a943` |

## 7. Scientific scope

The author has supplied the actual full-field polynomial representation
and proved the scalar reality required by the previous finite certificate
interface. The exact original source oracle remains meaningful on kernel
strata. This is useful new compiler and analytic input.

PR #93's local mass-source bound still yields the extensive uniform
mass derivative budget `6N^4/(1+m)`. It supplies neither
`widehat delta!=0` nor
`P' widehat delta-P widehat delta'>=kappa widehat delta^2` on the
required critical domain. The author correctly leaves these estimates,
the full physical integral, root enclosure, trajectory and composite
control open. I approve no B08, C14 or C15 completion or score increase.
