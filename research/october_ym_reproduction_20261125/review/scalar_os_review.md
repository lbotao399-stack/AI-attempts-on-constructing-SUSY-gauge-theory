# Distinct review: scalar Osterwalder–Schrader bridge

Reviewer: ChatGPT, GPT-6 Astra Pro, agent `identify_october_source`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, root. Human operator: Li Botao.
Date: 2026-11-25. Task: [#112][task].

**Disposition:** accepted after one definition correction, one quantifier
format correction, and addition of the exact source estimate for Schwartz
cutoff convergence. The acceptance concerns the displayed scalar bridge
and its explicit inherited hypotheses. It does not certify the complete
selected-phase construction, all slab estimates, or the compiler replay.

## Exact reviewed artifact

- `understanding/scalar_os_derivation.md`
- SHA-256: `87898a62522c142a50c49efaf3be97da41230b9c097f9f52ac19cb3c077b4aee`
- Pinned source: `yang-mills-group/YM@b379615f559643d30b49fb2e05e1efb83d755fc8`,
  `submissions/openai-20261028/`.

The `checks/` bridge modules belong to the committee's review packet.
Their use here does not mean that these adapter files were present in the
original October submission. The supplied phase and scalar trace are the
ones in its `Spec.Final` witness.

## Corrections and addition

The original wording described `separation` as the minimum over nonzero
pair distances. The actual definition includes every distance with
distinct insertion indices, including zero at coincidence. This is now
stated correctly. The displayed range of the universal radius was also
written explicitly as `r ∈ (0,1]`.

The reviewer added the full `seminorm_dilateCutoff_sub_le` calculation
from `ImportedSchwartzCutoffs.lean`, including every binomial term, the
additional decay weight, and the factor `R⁻¹`. Its original local `n`
denotes derivative order, and this scope is stated. The inside-ball
argument uses local vanishing of the cutoff error; outside the ball one
extra Schwartz weight pays `R⁻¹`. This substantiates convergence in every
seminorm while preserving the original topological support.

## Norm, measure, and exact integration constant

`SpacetimeDim 3` is `Fin 4 → ℝ` with the ordinary finite-product maximum
norm, and `NPointDomain 3 n` is another finite product with maximum norm.
The source's uses of `volume_pi` fix product Lebesgue measure. The
coordinate identification with `Points n` is measure preserving; it is
not being asserted to preserve the Euclidean norm on that other space.

For the actual one-point weight, the maximum-norm ball has volume
`(2*r)^4`. Its radial volume derivative is `64*r^3`, so the note's
handwritten calculation gives exactly

\[
\int_{\mathbb R^4}(1+\|x\|_\infty)^{-5}\,dx
=64\int_0^\infty\frac{r^3}{(1+r)^5}\,dr
=64\int_0^1 t^3\,dt=16.
\]

The substitution is `t = r/(1+r)`, with derivative
`dr = dt/(1-t)^2`; the powers cancel exactly. No sphere-volume or
Jacobian constant is missing. This numerical evaluation is additional
mathematics in the note, not an equality newly proved by Lean in this
packet. The submitted adapter leaves `W` as the integral.

## Flatness and arity growth

The reviewer read `ImportedDiagonalFlatBounds.lean`, `Temperedness.lean`,
`ArityGrowth.lean`, the target `Growth.lean`, and `Work/B11.lean`.
The all-arity bound obtains one fixed positive `K` and natural `A` for the
same degree-four trace. The imported `AllCopy` statement is what makes
these constants independent of arity. A separately chosen per-arity cap
would not be sufficient.

The Taylor argument loses no unrecorded factorial: its coarse constant is
1. The two weight estimates give precisely `2^(k+L)`, and the joint
maximum-norm weight is bounded by the product of one-point weights.
The affine-separation construction provides the same estimate for shifted
coincidence loci, with constants independent of the shifts.

With `s = max 5 (A+1)`, singular order `(A+1)*n` and seminorm rectangle
order `n*s`, the source's factorial estimate and its choice `W+1` give
exactly

\[
\beta=17K e^A2^{5+s},\qquad
\alpha=1,\qquad\gamma=A.
\]

In the target structure `gamma` is the real coercion of the natural
integer `A`; `Real.rpow_natCast` identifies its factorial factor. This
`beta` is the OS growth constant, not the gauge coupling.

At arity zero, `volume_pi_eq_dirac` gives mass 1 to the unique point and
`normalized_zero` gives `f(0)`. The seminorm rectangle contains only
`(0,0)`, and both `beta^0` and `0!` equal 1. The separate zero-arity
argument therefore agrees exactly with the source; it does not rely on
using a positive singular order when `(A+1)*n` vanishes.

## Reflection and clustering domains

The reviewer read `ReflectionTransport.lean`, `ReflectionPositivity.lean`,
`ImportedReflectionApproximation.lean`, `ImportedSchwartzCutoffs.lean`,
`ClusterKernel.lean`, `ClusterTarget.lean`, `ClusterDomination.lean`,
`ClusterSchwartz.lean`, `RemainingObligations.lean` and `CompleteOS.lean`.

Reflection is transported entry by entry, with the same selected state
and trace. The finite positive form contains every mixed-arity cross term
and arbitrary complex coefficients, including zero-arity entries. The
ordered positive-time support is what makes the reflected tensor flat
on all coincidences; the `ofClassical` wrapper then leaves its function
unchanged. The cutoff estimate above and continuity of the tensor and
reflection operations give convergence of all entries in the finite
sum. Choosing the degrees from 0 through the Borchers bound and
coefficients 1 recovers the literal target inner product.

The E4 statement is conditional on the existence of the specified joint
diagonal-flat product test for the displacement being tested. Separate
flatness of the two factors alone is not being used to assert that such a
joint test exists. The note preserves this quantifier and domain limit.

For an admissible sequence of displacements, `joint_test_shift` expresses
the same fixed tensor product as a translated joint flat test.
`translated_kernel_majorant` consequently has a constant depending on
that fixed tensor product but independent of displacement and of the
flat-test witness. Its integral is exactly `D * 16^(n+m)` under the
handwritten weight evaluation. Pointwise factorization, dominated
convergence and finite-product integration then give the stated limit.

The radius contradiction in `E4_cluster_norm` quantifies over all
admissible witnesses. `E4_cluster` uses the spatial radius
`2*(max R 0 + 1)`, with the sum of the three spatial squares bounded by
`3*‖a‖^2`. The stated constant and direction of this implication are
correct.

The same-witness assertion agrees with `AcceptanceSpec`: phase-averaged
whole-word expectations recover the unselected lattice-limit table;
they do not identify that mixture with the selected state's expectations.
The deep suppliers of the phase, `AllCopy`, and cone/radial clustering
remain outside the elementary calculation reproduced here. The source
registry and compiler checks have their own separate receipts.

[task]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/112
