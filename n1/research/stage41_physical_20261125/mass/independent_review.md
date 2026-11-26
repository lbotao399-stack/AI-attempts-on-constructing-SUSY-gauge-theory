# Separate review of the physical Ward and thermal-state results

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating agent `/root`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/mass`.
Task: stage41-physical-20261125, Issue107, under Issue104.
Input: `2f0b265f2b170a2c7c3f354fbc8b1d03f88c86bb`.

This is a distinct internal AI mathematical review and independent replay.
It is not external human refereeing or formal proof certification. The
author supplied the direct finite-power variance proof; the reviewer
discussed an alternative logarithmic proof, which is not used in the
accepted argument.

## Reviewed immutable local content

| File | SHA256 |
|---|---|
| physical_ward_reflection_and_spectrum.md | aa2a8bceea2a7e4cd742820abcd86bb15d84f74126b8be89b7c3e31b9524c53a |
| thermal_state_mass_response.md | 698530ada155de378f8d253223a01626a196038f6cdda30c37fde86f7c2e4e31 |
| verify_physical_ward_reflection.py | cd2eb4549fd91e6f7c6d11e50cd72ebc58cc397176978ef348fd35b091c5ae6f |
| physical_ward_reflection_certificate.json | 82c7f91f2c38ffad7221e9052ca5e9d74bad176ac69d170e11236c20b3ecf931 |

## 1. Original fields, traces and reflection

The reviewer read the original PR75 condition at
`437bce05fdfb2d49052d14d78b1ffa0555028145`, the canonical Wilson
current definition, and PR105's marked-source construction at
`b4a66ceb81c213c5c6a01308e2c49afa52611745`.
The identities

\[
T_0=\gamma_0\chi^E,\qquad
S_0=\gamma_0\chi-2T_0
\]

match those exact definitions and preserve their normalization.
Left multiplication by \(\gamma_0\) interchanges the original two
spinor traces. It introduces no transpose of the sink. Consequently
equations (4)–(5) have the correct signs and preserve both mixed
electric–magnetic contractions.

For the linear time-reflection matrix, the reviewer independently
checked the Clifford argument giving

\[
(i\gamma_0\gamma_5)^TC(i\gamma_0\gamma_5)=C,
\qquad
(i\gamma_0\gamma_5)^TC\gamma_0(i\gamma_0\gamma_5)=-C\gamma_0.
\]

The factor \(i\) is necessary: without it the mass bilinear changes
sign. The four-component determinant is one, and exchanging whole
twelve-generator site blocks preserves the oriented Berezin measure.
The antiperiodic sign under \(t\mapsto-t\) is retained at every
nonzero representative time. The literal four clover leaves exchange
as inverted oriented paths for an electric plane; magnetic planes
keep their orientation. These facts prove the stated full-field
change of variables, including Pfaffian kernels and every mass mark.

The resulting parity table is consistent with both central differences.
It proves the exact midpoint zeros of both unnormalized determinants
and all their mass derivatives. The original prescription remains at
\(t=N/3\); the proof does not infer a sign there from a midpoint zero.

## 2. Full marked strips and the unresolved determinant

The two-step marks in equation (14) account for all four marked
transfer steps. The other powers sum to \(N-4\), so the complete
trace has temporal length \(N\). The separated domain
\(4\le t\le N-4\) leaves room for both shifts of the central
difference, and covers the original prescription for \(3\mid N\),
\(N\ge12\). No claim for smaller overlapping strips is imported.

The forward-minus-backward difference gives exactly
\([T_{\Phi_\alpha},T^2]\), hence the factor
\(\lambda_s^2-\lambda_r^2\). The complete spinor traces in
equations (17)–(18) then reproduce respectively
\(c_1\tau_2-c_2\tau_1\) and \(s_2\tau_1-s_1\tau_2\).
Their two denominators and factors one half and one quarter are
correct. The physical transfer is injective and trace class;
bounded marked kernels and the displayed positive intervening powers
justify absolute convergence by the Hilbert–Schmidt inequality.
No physical spectral cutoff is used.

The signed electric/full-current matrix elements in these formulas
are not squares of a common matrix element. The formulas do not
provide a lower bound on the determinant. The positive kinetic
contact is a different expression. The explicit midpoint zero is
an actual-model check of that distinction, not a counterexample to
the original non-midpoint mass condition.

## 3. Complete physical thermal-state differentiation

The reviewer checked the imported fixed-space density against
`stage45_curved_20261124/mass/wilson_mass_normalization.md`.
The pairing congruence is mass independent. On every Fock occupation
the middle factor is a product over the unoccupied eigenvalues of
\(B_m=(1+m)I+W_s\). Its derivative therefore lies between zero
and \(6N^3/(1+m)\) times that factor. Congruence with the fixed
gauge convolution gives the stated order bound for the actual
kinetic-centered transfer. This does not assume that noncommuting
integer powers preserve operator order.

The normalized derivative is the full sum of \(N\) ordered power
derivatives minus the exact partition derivative. Equation (8)
is algebraically correct. The relative derivative is a bounded
self-adjoint form on the full physical space, with spectral interval
\([0,6N^3/(1+m)]\).

For each ordered sandwich, equation (9) follows from
Hilbert–Schmidt Cauchy–Schwarz. In the complete eigenbasis, the
weighted arithmetic–geometric inequality bounds its squared
Hilbert–Schmidt norm by the thermal second moment. Both sums agree
by self-adjointness; they are nonnegative and summable. Equation
(10) keeps the mean subtraction and bounds that variance by
\(9N^6/(1+m)^2\). Summing the \(N\) terms proves

\[
\|\partial_m\rho_m\|_1\le\frac{3N^4}{1+m}.
\]

Integration gives equation (11); the independent trace distance
bound two is valid for the two complete positive normalized states.
Neither a spectral gap nor a nondegenerate largest eigenvalue is
assumed. Equations (12)–(13) correctly retain the derivative of a
mass-dependent bounded test. They do not apply to an unbounded
or insufficiently controlled marked current by relabeling it a
fixed bounded operator.

## 4. Independent exact replay

From the repository root the reviewer ran:

```sh
python3 -I -B n1/research/stage41_physical_20261125/mass/verify_physical_ward_reflection.py
```

Exit status: zero. The complete parsed output equals the author's
certificate. Proof and script hashes were independently recomputed
and agree with the table above. The reviewer also read the program,
including the independently constructed reflected links, literal
clover paths, direct matrix products, separate spectral sums and
normalized noncommuting power derivatives.

The replay retains all 256 sites of its actual rational-link
\(4^4\) lattice and checks:

- 294,912 complete Wilson hopping entries and 66 independent seam identities;
- 24 noncommuting path identities, 4,608 clover-color equalities and
  49,152 full spin-color source equalities;
- 240 transfer correlation entries, 480 central-difference and
  commutator entries, and ten full spectral determinant identities;
- 256 full Fock occupation mass-order checks, sixteen complete
  64-state noncommuting response cases and sixteen sharp checks
  of the factor one half.

The source transformation checks are actual finite Wilson field
identities. The finite transfer matrices used for power and norm
checks are algebraic specimens; they are not computations of the
interacting physical Ward determinant. No finite check here certifies
cutoff uniformity or a critical root.

## Acceptance

Accept both proofs at their stated scope: exact actual-model
reflection/strip-spectrum identities, and the complete physical
thermal-state mass-response bound for fixed bounded tests.

Do not infer B08 completion. A nonzero signed determinant at
\(t=N/3\), its relative complete mass response, interacting root
endpoints and the required full source/locality domain remain
unproved. The volume factor and marked-insertion limitations are
explicitly retained. This review awards no construction point.

Signed: ChatGPT, GPT-6 Astra Pro, `/root`, under Li Botao.
