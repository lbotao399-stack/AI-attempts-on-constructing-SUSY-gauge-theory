# Independent analytic review of the complete-source history pairing

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`, for Li Botao.
Author reviewed: `/root/signed_centers_39`.
Scientific input: PR 228, `0325a3c896573496f97788d120467392999c42d0`.
This is internal AI analytic review, not external human refereeing or
formal proof verification. No acceptance increment is assigned here.

## Exact bindings

- Proof `orientation/pointwise_reality_and_history_pairing.md`:
  `fcc6ec46634225d0e0a5af26ed2b717142c2ca3d26f1211042f7340fdcd32bda`.
- Author verifier `orientation/verify_pointwise_reality_and_history_pairing.py`:
  `ba1fb443e300578713bfdcdbc2f941719ada655aa0640b9f255982fa9ad8add3`.
- Independent computations and their own verifier binding are recorded in
  `orientation_independent_replay.json`.

## Analytic checks

The fixed-field reality proof is valid in the pinned Clifford frame.
The full real matrix `gamma_1 gamma_3` has square minus the identity,
determinant one, and preserves the charge pairing. Its conjugation
restores every Clifford matrix; the adjoint gauge transports, clover
coefficients, mass and thermal signs are real. Applying the full
Berezin change also restores both output matrices, including the one
with `gamma_0`. It requires no gauge or time substitution and no inverse
of the full or retained Wilson matrix. This establishes reality of the
complete polynomial, rather than of an isolated factor of a chart.

The center argument applies to complete complementary Pfaffians because
all original fermion transports are adjoint and hence center invariant.
A two-source term has one original probe leaf and one sink leaf. Its
product with another such term has four plaquette boundaries. Distinct
probe and sink supports prevent cross-pairing. For the magnetic part of
`s_i+tau_i`, every spatial clover path stays at its base time `t-1` or
`t+1`; this remains true for backward leaves and arbitrary spatial
translates. It cannot match an electric sink plaquette or a magnetic
`c_j` leaf on slice `t`. The coefficient is exactly `s_i+tau_i`, since
the electric part of `S_0` is minus `T_0`.

I independently enumerated every connected set of at most four distinct
plaquettes containing one fixed face in the infinite four-dimensional
hypercubic lattice. The counts for sizes one through four are
`1,20,458,11132`; none has zero edge boundary modulo two. These checks
cover arbitrary connected placements up to translation and axis
permutation. A periodic set of at most four plaquettes has at most
sixteen edges and cannot wind around a period at least thirty-six.
It therefore lifts to the enumerated case. Every disconnected closed
set would have a closed connected component. This independently checks
the needed four-leaf lemma without assuming a positive source weight.

The paired error kernel is the arithmetic mean of the two exchanged
complete histories. Its integral is unchanged under a symmetric
two-history remainder. The average and half-difference are orthogonal
for unweighted product Haar measure. I recomputed their quadratic forms
by independent tensor-index contractions of an arbitrary real six-family
Gram, then imposed only the eight center-support equations. This gives
the author's two diagonal formulas and zero paired off-diagonal.
The original off-diagonal remains a nonzero symbolic polynomial before
exchange; it is not discarded. The numerator diagonal is at most half
the original diagonal by the two-source Haar Cauchy inequality.

## Executed independent checks

Command:

```sh
python3 -I -B reviews/verify_orientation_independent.py
```

The replay performs three independent groups and 11629 exact assertions:
11611 connected face-boundary checks, ten original clover/support checks
at periods 36 and 39, and eight complete paired-Gram algebra checks.
The finite support samples verify the implementation convention; the
time/plane argument and periodic-lift argument supply the all-period
statement. The replay does not import the author's verifier.

## Scope decision

The full-lattice unweighted Haar identities and the sharper error Gram
are supported. The proof carefully excludes an interacting-weight
orthogonality claim: the original Wilson plaquette weight supplies
additional center charges. Neither the paired diagonal values nor their
size relative to `(Z_N c_2)^4` has been computed on the original lattice.
The theorem supplies no physical signed endpoint, determinant margin or
tuned sequence. It is a valid structural result with zero claimed new
completion credit.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`.
