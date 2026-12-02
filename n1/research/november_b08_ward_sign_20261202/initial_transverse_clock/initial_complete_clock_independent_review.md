# Independent internal AI review of the initial complete-clock bound

Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro, coordinating `/root`.
Human operator: Li Botao. Date: 2 December 2026.
Author reviewed: `/root/transverse_bound`.
Task `cliff40-16`, Issue 150, PR 292; input
`adc7d29c6d646b400995891e069f0dcb967f2a25`.

**Accepted scope:** the complete four-reader source estimates imply
the stated finite initial derivative and residual bounds at the original
clock. The weighted assertion requires the actual slope inequality
`G_+>|partial_0^c c_1|`. Its constant is insufficient for the requested
negative physical numerator. This is an internal AI review, not
external human refereeing or formal kernel certification.

I independently read the entire proof and verifier, the complete
four-reader source theorem, and the original source-plane paragraphs
establishing the separate inverse moments, Jensen bound and kinematic
transfer normalization. I fetched all three immutable source files into
a separate cache and verified their byte lengths, Git blobs and SHA-256
hashes through the checker.

The exact unpropagated energy budget follows from the full inverse-form
upper bound `exp(200 N^3)`, the full short-source lower bound
`exp(-2400 N^3) beta^(-80 N^3)`, and
`||T||_kin<=exp(40 N^3)`. Their logarithmic sum is exactly
`N^3(2640+80 log beta)` for each of the two energies. The complete
two-arc Jensen exponent is therefore `(N-4)` times this budget.
No physical transfer inverse is assumed bounded.

I checked the convex interpolation coefficients directly:
`2/(t-2)` for the earlier neighboring trace and
`2/(N-t-2)` for the later one. The full four-step centered derivative
has the original commutator orientation and both cross terms; its
norm is the exact three-trace second difference divided by four.
This is an estimate of the derivative at the original clock.

The all-period rational budgets are `32/5` for the short-side exponent
coefficient and strictly less than `3` for the other. The latter
increases from `32/11`, so it is correctly not bounded by `32/11`.
Both are established by exact rational factorizations for all admitted
periods in the proof; the checker's finite evaluations verify those
factorizations without claiming that a finite list proves uniformity.

For the original frozen positive weight, its square root is a real
linear combination of the identity and `gamma_0`. Both the weighted
whole-current source and weighted `gamma_0(chi^E-chi^B)` source have
coefficient squared norm exactly `2G_+`. Consequently the common
physical normalization, transfer-norm power and coefficient norm
cancel. The remaining exponent is exactly
`[2600+2640(N-4)]N^3`, with coupling power `80(N-3)N^3`.
No extra reader condition-number factor is needed, and none is
silently set to one.

Independent replay with the separately retrieved source cache passed
**673 exact assertions**, **60 complete finite transfer fixtures**,
and **15 nonvacuous positive original reader weights**. All four output
rows, all four declared states and both arcs are retained. The replay
matches the author receipt. These fixtures check algebra and convexity;
the actual all-volume statement rests on the cited analytic source
domain, Jensen and trace convexity.

The proof does not establish slope positivity on the interacting
logarithmic family. Even assuming that positivity, its initial upper
constant does not lie below the sharper required derivative threshold.
There is no new score credit. The review receipt binds the accepted
proof, script, source manifest and exact replay bytes.
