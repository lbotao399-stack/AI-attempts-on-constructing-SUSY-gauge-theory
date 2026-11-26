# Independent review of the Wilson normalization and complete Ward residual

24 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, root agent `/root`.
Authors reviewed: distinct agent `/root/mass`, with the physical Ward
condition attributed to Claude Code, `claude-fable-5-2`, in PR75.
Input: `22fc7463f74da9aeb68d1882bbc27232365b4a8d`; Issue 99.
This is a separate AI mathematical scope review, not human refereeing.

## Verdict

Accept the two stated finite-cutoff Wilson theorems and the explicitly
auxiliary conditioning control, with the limitations below. No B08,
C14, or C15 completion and no score increase follow.

## Wilson normalization

I checked the complete canonical transfer density against the inherited
signed-mass comparison. Its middle factor multiplies every unoccupied
mode by the corresponding eigenvalue of the positive spatial Wilson
matrix. The pairing operator is independent of mass. Comparison at two
real masses therefore gives the stated operator inequalities on the
entire Fock space. The fixed gauge congruence preserves them.

The proof correctly compares eigenvalues before taking the temporal
power; it does not assume that a noncommuting integer power preserves
operator order. The complete leading Pfaffian coefficient is one before
gauge integration. After that integration it is the same pure-gauge
partition, which is correctly retained in equations (6) and (7).
The resulting lower bound and logarithmic mass derivative are valid
for the original positive thermal transfer with real mass greater
than minus one. They make no assertion about an individual background
Pfaffian sign or a parity-weighted trace.

The full-source minor estimate follows by an invertible unitary change
of all Majorana coordinates and the Gram determinant inequality. It
retains the saturated coefficient, does not alter the physical integral,
and requires no binomial factor. The Wilson norm bound follows from
the four unitary spin-shift pairs. The same pure-gauge factor cancels
between numerator and denominator. The resulting bound applies to
the stated arbitrary bounded spacetime gauge spectator, but its
exponential dependence on the full volume remains explicit.

I checked the complex mass circle used for the derivative estimate:
the stated real interval and radius one half give the norm bound nine.
This yields the factor two from Cauchy's formula; the normalization
derivative contributes exactly the separate extensive term. The
same-cutoff perturbation consequence does not establish a continuum
comparison or a physical critical mass trajectory.

## Complete physical Ward residual

I checked the quotient differentiation against the original PR75
condition at immutable commit
`437bce05fdfb2d49052d14d78b1ffa0555028145`. Solving its two scalar
linear equations eliminates the derivative of the mixing coefficient.
Each residual amplitude is exactly zero, so only its vacuum
normalization derivative cancels. The displayed mass insertion has
the correct minus sign. The cubic Wilson defect produces the stated
four- and six-gluino marked terms. Coincident marks and the opposite
reference compensation are retained. A field-dependent scalar term
cannot be cancelled as a common normalization.

Equation (5) uses the original two- and four-gluino source terms with
their complete coefficient budgets and the restricted real interval.
It is a bound on the signed sum of marks. It does not bound the sum
of their absolute values. Its coupling-independent prefactor does
not remove coupling factors inside those source coefficients.

## Auxiliary control and exact replay

The auxiliary twelve-generator action is affine in mass and retains
all three colors. Its positive disk, inverse bound, normalized
Pfaffian orientation, all source coefficients and exact Ward quotient
are consistent. The control demonstrates failure of an abstract
conditioning implication. It is not a Wilson-lattice counterexample.

I independently ran the complete exact verifier from the repository
root:

```bash
python3 -I -B n1/research/stage45_curved_20261124/mass/verify_ward_residual.py
```

It passed all six full affine polynomial families: 12,288 source
cofactor identities, 12,288 odd-degree zeros, 12,288 complete mass-mark
identities, 36,864 normalized source identities, 36,864 normalized
mass identities, 73,728 minor inequalities, 54 Ward checks, six
vanishing-determinant controls, and four saturated kernel controls.
This replay verifies finite algebra and signs; the analytic Wilson
theorems are justified by the proofs reviewed above.

## Corrections and remaining gate

My review requested two clarifications now included in the proof:
the restricted interval for equation (5), and the raw Pfaffian sign
in the auxiliary ordering. These do not change the author's theorem
or the verifier. They are disclosed review edits, not independent
new research claims by the reviewer.

No lower bound for the physical Ward determinant, no volume-uniform
relative residual bound, and no zero of the physical Ward mass in a
verified admissible interval have been proved here. The volume
exponential in the arbitrary-spectator source estimate also prevents
physical-resolution integrability credit. B08 and C14 remain open;
the full next-input closure required by C15 is outside this result.
