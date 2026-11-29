# Independent acceptance audit of the structured Haar continuation

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_39`.
Human operator: Li Botao. Issue 149; task `cliff40-15`.
Scientific input: PR 228, `0325a3c896573496f97788d120467392999c42d0`,
tree `7316761eaf74b0723634029ecf7c207e1050cf95`.

**Decision: the stated structural and finite method results pass within
their declared scopes. No unfinished original tuning leaf is discharged.
New completion credit is zero; the reviewed score remains `1011/25 = 40.44`.
The requested 40.45 is not established.**

This is a distinct internal AI acceptance audit. The reviewer authored none
of the four scientific modules or their analytic reviews. It is not human
refereeing or a formal proof certificate. The machine-readable decision
binds the inspected bytes. Publication, preservation of the eventual Git
tree, and remote CI are separate checks performed after this acceptance
decision; this audit does not claim to have inspected an unpublished commit.

## 1. The unchanged acceptance statement

I independently fetched the input commit and both original acceptance
sources from GitHub. The commit has the declared tree and sole parent
`478dbb65198ba7f5591d2a1bdc145ffc59a0edd2`. The copied Map 1.5.0 criterion
has Git blob `1628fa0e681cff975e6491bd3547c0bd7790a360`; the original mass
prescription has Git blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
Their bytes agree with both these independent reads and the pinned input
tree. The receipt and provenance are recorded in this directory.

The required physical conclusion remains an actual admissible family at
the prescribed coupling, with determinant exclusion and residual control
at the **same original bare masses**:

\[
\beta_N=4\log N,\qquad g_N^2=\frac1{\log N},\qquad
|m_N|\le\frac1{2592},\qquad
\widehat\delta_N(m_N)\ne0,
\]

\[
N\left|\frac{P_N(m_N)}{\widehat\delta_N(m_N)}\right|
\longrightarrow0.
\tag{1}
\]

The new all-period statements concern `3|N`, `N>=36`, at `t=N/3`.
Every required smaller-cutoff clause of the original construction remains
in force; it is neither discharged nor removed by a tail estimate.
Both hatted quadratic values keep `(Z_N c_2)^2`, the original antiperiodic
fermion time condition, both thermal arcs, both full spinor readouts and
the original unfiltered determinant probe.

An integrated signed bracket with determinant exclusion on the possible
numerator-zero set is sufficient. A direct regular small-residual
construction, or another complete admissible existence argument, is also
allowed. This audit adds no requirement of a simple root, unique root,
uniform numerator slope, exact finite-volume quantum master equation,
or a full first-period numerical integral.

The remaining leaf weights are `4/100` for B08.3.3, `4/100` for B08.3.4,
and `8/100` for B08.3.5. Previously complete B08.3.1, B08.3.2 and the
shared B08.3.6 supplier retain their prior credit. Partial progress in a
leaf earns no fraction of its weight, and a new local norm identity does
not receive a second award for the already credited current supplier.

## 2. The full-lattice Haar cancellation is valid

The source-support theorem uses complete unweighted Berezin polynomials,
including the original adjoint Wilson Pfaffian and every source minor.
The fixed-field reality argument acts on all spinors by `gamma_1 gamma_3`.
It has determinant one, preserves the charge pairing and both readout
matrices, and restores every Clifford coefficient after complex
conjugation. Adjoint transports, curvature color coefficients and thermal
seam signs are real. No gauge field, time coordinate or history is
changed, and no retained inverse is required. Thus the thirteen auxiliary
bilinears are real; their off-diagonal signs remain undetermined until
the actual contractions are performed.

The new exact center contraction has a stronger content. Each complete
two-source term has a probe clover leaf and a sink clover leaf. A product
has four plaquette boundaries, while its complete adjoint coefficient is
invariant under independent link-center signs. A surviving four-leaf term
must pair identical geometric plaquettes: a nonempty set of at most four
distinct elementary plaquettes cannot have zero edge boundary. Indeed a
given plaquette's four edges would require four different further faces.
At the stated large periods no small wrapping exception occurs.

The original probe and sink supports are disjoint. The magnetic sink
of `s_i+tau_i` lies on slice `t-1` or `t+1`, including every backward
clover path. It cannot coincide with an electric sink plaquette or a
magnetic `c_j` plaquette on slice `t`. This proves the complete identities

\[
\langle(\widehat s_i+\widehat\tau_i)\widehat\tau_j\rangle_{\rm Haar}=0,
\qquad
\langle(\widehat s_i+\widehat\tau_i)\widehat c_j\rangle_{\rm Haar}=0.
\tag{2}
\]

The coefficient in (2) is `s_i+tau_i`, because the electric part of the
original `S_0` is exactly `-T_0`. All leaf orientations, source signs and
remaining adjoint Pfaffian factors stay inside the center contraction.
Arbitrary mass derivatives preserve this center argument because their
complete scalar mass insertions are center invariant.

The product gauge weight, including the difference between a full product
weight and its common finite counterpart, is symmetric under history
exchange. Averaging the complete kernels with their exchanged values
therefore leaves both physical integrals unchanged. The Haar mean and
half-difference are orthogonal. Substituting (2) into their complete
quadratic forms gives the paired Gram of the proof using only the original
thirteen families. In particular,

\[
\mathcal K^{\rm Haar,paired}_{12}=0,
\qquad
0\preceq\mathcal K^{\rm Haar,paired}\preceq\mathcal K^{\rm Haar},
\qquad
\mathcal K^{\rm Haar,paired}_{11}
\le\tfrac12\mathcal K^{\rm Haar}_{11}.
\tag{3}
\]

The zero in (3) is an exact cancellation of the signed original and
exchange contributions. It is not an entrywise positivity assertion,
nor does it make the physical outputs statistically independent.
Crucially, the Wilson gauge weight supplies additional center characters.
Equation (2) is not an orthogonality theorem for that interacting weight.
Neither (2) nor (3) yields a physical numerator sign or an admissible mass.

## 3. Character integration and actual-current normalization

The character expansion has the correct normalized Haar coefficient
`exp(-beta)(I_n-I_(n+2))` for the dimension-`n+1` character. Multiplying
by that dimension gives the positive coefficient masses whose sum is
one. Absolute uniform convergence follows from the unitary normalized
character bound. Complete source and Pfaffian coefficients are retained
inside each contracted representation assignment; their signs are not
replaced by the signs of the expansion coefficients.

The local parity and representation-compatibility tests are necessary
zero rules. They do not impose a finite global representation bandwidth:
arbitrarily large compatible labels can circulate on closed surfaces.
The same qualification is necessary when interpreting the exact finite
bandwidth of the auxiliary one-link fixture.

For the declared cutoff the tail calculation is genuinely uniform on
the original prescribed trajectory:

\[
J=\lceil64\log N\rceil-2,\qquad
q_{N,J}<N^{-128},\qquad
1-(1-q_{N,J})^{12N^4}<N^{-123}.
\tag{4}
\]

The exact coefficient ratio gives the geometric tail, and the displayed
factorial estimate has exponent `-2063/16` before weakening it to
`-128`. The number of plaquettes is `6N^4` for one history and `12N^4`
for the product of two histories. At `N=36` the exact cutoff is `228`.
No generic choice of coupling is substituted for `beta_N=4 log N`.

Haar Cauchy–Schwarz gives the outer-product error bound with the square
of the two-history scalar tail multiplying
`mathcal K^(Haar,paired)/(Z_N c_2)^4`. The two error entries themselves
remain normalized by `(Z_N c_2)^2`. A signed finite character kernel is
allowed: the argument requires a squared weight error, not positivity of
that kernel or of the physical Pfaffian.

The same `c2,c2` member of the thirteen families bounds the current
error. A calculated current center exceeding its full radius gives a
lower bound for the original actual `Z_N c_2`; only the right-hand side
of the error enclosure may use that lower bound. This is a valid
conditional stopping test without the old universal current lower bound.
It has not been executed successfully on the original lattice.

A small scalar tail by itself does not control the complete normalized
error. The actual paired diagonal sizes and the actual current must
still be related. This missing comparison is precisely why (4) does not
prove a physical small-residual sequence.

The finite force defect contains both Bessel boundary terms. Its link
derivative multiplies the original `Xx_p` and every other finite
plaquette factor. The complete source derivatives, Pfaffian derivatives,
point-split cubic insertion and ordered further contacts remain in
addition. Mass differentiation retains all even insertions and the
derivative of the current-square denominator. No truncated Ward sum is
used as a signed-center estimate.

## 4. What the finite computation establishes

The local tensor fixture retains all four spinors and three adjoint
colors of its twelve-coordinate fine matrix. Its complete even-source
polynomial has 2048 coefficients and all 2048 first mass coefficients.
The full four- and six-source families are present. The exact sphere
relation changes only the polynomial representative, preserving every
source on every original group element. The physical construction uses
complementary Pfaffian polynomials, including at retained kernels.

The executed `66 by 66` open-source Haar tensor, its rank nineteen,
its signed off-diagonal entries, and the thirteen auxiliary scalar
contractions are complete local data. The three reuse comparisons count
specified scalar products after polynomial formation. They exclude
integer bit growth and global network width. Direct Ward can use the
same contractions; these counts establish no total speedup over that lane.

The auxiliary clover holonomies are assigned boundary rows, not an
embedding of the original separated thermal lattice. In particular they
need not satisfy the original support identities (2). The Bessel-weighted
calculation at mass zero and `beta=4 log36` evaluates all nineteen
one-link source and bilinear integrals, with signed coefficients retained.
It certifies a positive auxiliary determinant and the same auxiliary
current margin. Its ratio obeys

\[
3<\frac{P^{\rm fixture}}{\widehat\delta^{\rm fixture}}<4.
\tag{5}
\]

Thus it does not prove a small residual even in that auxiliary problem.
It cannot be transferred to the original determinant, physical endpoint
signs or asymptotic family. A finite method check has been executed;
the original `N=36` signed integral has not.

## 5. The exact original-link batch is also a method result

The selected temporal links have spatial residue zero modulo three.
The two temporal edges of every temporal plaquette have distinct residues,
also across a seam when `3|N`. Hence the `N^4/3` chosen links can be
integrated simultaneously without sharing a plaquette. The exact staple
series and all its derivative tensors are entire at zero staple.
They act on the complete source polynomial rather than a vacuum factor
alone, and keep the original external gauge-action scalar.

This exact batch has no gauge-action truncation error. It replaces the
remaining link dependence by coupled entire staple functions; those
individual functions do not inherit the old finite polynomial degree.
The scalar radial-series error bound is not an error estimate for the
full source contraction or its actual-current normalization. These scope
limits are explicitly maintained in the proof and its separate review.

## 6. Verification and credit

I inspected all four proofs, their primary verifiers and receipts, the
complete source payload and open tensor as regenerated evidence, and
the four separately attributed analytic review records. The acceptance
replay runs the frozen verifiers read-only and confirms

\[
5+4+4+4=17
\]

declared method groups, with

\[
19438+670+218+8893=29219
\]

internal assertions. The separate replay receipt identifies the exact
commands and code hashes. These are replays of the primary groups,
not additional scientific groups or physical samples.

The analytic reviews independently cover the complete source coefficients,
signed Haar contractions, actual source supports, full character-weighted
fixture intervals, force boundary and staple identities. Their inspected
proof and code hashes match the final files. This constitutes internal
AI review only. No formal or human referee check is asserted.

The first acceptance replay exposed an isolated-interpreter import failure
in the tensor verifier: its sibling module was not on the import path
under `python3 -I -B`. The author corrected the verifier to resolve its
own sibling directory explicitly. The core mathematics, source payloads
and scientific receipt did not change. The final isolated replay and
review bindings use the corrected verifier; the initial failed run is
not counted as a passed check.

| Original requirement | New evidence | Acceptance result |
| --- | --- | --- |
| Same prescribed coupling | Uniform scalar tail at `beta_N=4 log N` | Valid method estimate; no tuned mass supplied |
| Actual physical endpoint signs | No original signed center computed | B08.3.3 and B08.3.4 remain open |
| Nonzero physical determinant at possible numerator zeros | Exact interface and auxiliary determinant only | No physical exclusion established |
| Admissible masses with the original N-scaled residual limit | No original sequence or limiting comparison | B08.3.5 remains open |
| Original fields, sources and normalization | Full polynomial, contacts and two histories retained | Preservation accepted within the method |
| Previously complete shared current supplier | No new complete acceptance leaf | No repeated credit |

The first missing estimate is a signed contraction or enclosure of the
remaining original gauge network, together with a sufficiently small
error relative to the same actual current and determinant at the same
bare masses. A complete alternate admissible argument remains permitted.
The ledger, criterion and independent direct Ward work require no change.

Signed: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_39`.
