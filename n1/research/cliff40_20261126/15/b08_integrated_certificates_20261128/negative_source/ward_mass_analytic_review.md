# Independent review of complete negative-mass source norm and winding response

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/ward_mass`; 28 November 2026, America/Los_Angeles.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.

**Decision: accept equations (2)–(17) at their displayed complete-source,
low-curvature, fixed-negative-mass scope. No integrated numerator sign,
signed-law probability comparison, critical trajectory or score credit
follows.** This is an internal AI analytic review, not external human
refereeing or formal proof-kernel verification.

The reviewed proof is `complete_source_spin_comparison.md`, authored by
`/root`, with the mass-response contribution (12)–(13) by
`/root/acceptance_audit`. I did not author either contribution. I authored
the companion covariant-shift gap; its independent acceptance belongs
to `/root/acceptance_audit`, and this report does not self-review that
input theorem.

## Complete source determinant and raw radius

The input norm is the Euclidean weighted norm of every Berezin source
coefficient. Its logarithm is one quarter of the full trace logarithm.
The matrix dimension is exactly `12N^4`; hence the determinant exponent
in (4) is `3N^4`. At `t<=1/(4320N^2)`,

\[
3N^4\log(1+4320^2t^2)\le3.
\]

This proves precisely `e^3`, with no restriction of exterior degree.
The raw radius decreases as `N^(-2)`; the text does not silently transfer
it to physical smeared sources. At `t=0` the norm is the Pfaffian modulus,
not its oriented value.

## Full winding series

For the auxiliary bounds `a,b,r` in (7),

\[
\frac{(a+b)^2}{4}(1+2r\cos\theta+r^2)
=\frac{a^2+b^2}{2}+\frac{b^2-a^2}{2}\cos\theta,
\quad
\frac{(a+b)^2}{4}(1-r^2)=ab.
\]

These identities give the logarithm and inverse series (8) and (11)
with their stated coefficients. Their convergence is uniform in the
operator argument at each source weight. The bound
`r<=34559/34561<1` is uniform over every nonnegative source weight.

The final proof uses the exact stronger Wilson directional stencil.
In the full `D^dagger D`, a proposed pair of successive hops in one
oriented direction has coefficient `(I+gamma_mu)(I-gamma_mu)/4` or
its reverse; both vanish before any gauge trace. Each remaining factor
has signed displacement at most one in each coordinate. A degree-`k`
polynomial trace therefore cannot wind when `k<N`, even though its
total path length can reach `2k`. This holds at odd periods too.
All spin/color coefficients and both seam orientations remain.

The logarithm tail starts at `N`. Its coefficient before bounding
`1/k` is

\[
\frac14\cdot2\cdot(2\cdot12N^4)
=12N^4,
\qquad
\frac{12}{1-34559/34561}=207366.
\]

Since `1/k<=1/N` on this tail, the final bound is exactly
`207366 N^3 (34559/34561)^N`. It includes the full dimension,
both structures and the full logarithm-series factor.

## Independent audit of the complete mass response

At the fixed real mass, differentiation of the full determinant gives

\[
\partial_m\log\|P_{m,\sigma}\|_t
=\frac14\operatorname{Tr}
\bigl[(D^\dagger D+t^2I)^{-1}(D^\dagger+D)\bigr]
=\frac12\operatorname{ReTr}
\bigl[(D^\dagger D+t^2I)^{-1}D\bigr].
\]

This uses Hermiticity of the inverse and trace cyclicity; normality of
`D` is unnecessary. The Chebyshev expansion is inserted into this exact
derivative. Its auxiliary endpoint parameters are kept fixed while
evaluating the derivative, so no differentiated-series or moving-bound
term is missing.

The extra `D` factor adds at most one unit of signed displacement
in each coordinate. The first possibly winding term is `k=N-1`
for both parities of `N`. The inverse tail has
norm at most `2r^L/[ab(1-r)]`. Each of the two traces then costs the full
dimension `12N^4` and `||D||<=8`, with the exact outer factor `1/2`.
Consequently the combined coefficient is

\[
\frac12\cdot2\cdot12N^4\cdot8
\cdot\frac{2}{(8/4320)(1-34559/34561)}
=1791642240N^4.
\]

This independently confirms (13), including its full volume factor.
It bounds the derivative of the entire source norm; it is not obtained
by differentiating (6).

## Original-link response

The derivative in (14) follows from the same determinant identity:
the conjugate pair of full trace terms becomes twice their real part.
The original link derivative has rank at most eight and norm at most
one, including temporal seam links. Its nuclear norm is therefore at
most eight. Both forward and backward hopping terms remain.

The same-direction double-hop spin products also vanish in the entire
`D^dagger X D`: the link derivative acts only on its color coefficients.
Its remaining signed displacement is at most one per coordinate.
The correct first possibly winding term in the degree-`k` trace is
therefore `N-1`. The derivative of an original gauge link does not
change the scalar seam-sign product. The two-tail coefficient is

\[
\frac12\cdot2\cdot8\cdot8
\cdot\frac{2}{(8/4320)(1-34559/34561)}
=1194428160.
\]

This confirms (15) without a volume factor. Locality of the derivative
controls its rank; it does not truncate the complete inverse.

## Signed normalization and physical limits

Equation (16) retains the actual positive thermal partition of the
original model while its restricted numerator uses the absolute
Pfaffian. That ratio is not identified with a probability. Its square
for two independent complete histories is correct. A Pfaffian modulus
comparison for seam choices supplies no phase or component sign.

The conditional current bound (17) follows from the full inverse gap,
the inherited complete current-row norms and the exact factor four
for the spinor trace. One common temporal weight at separation
`N/3-1` controls both centered-difference times, retaining their
coefficients. The original normalized integrated current, its signed
complement and its actual signal scale remain to be controlled.

The scope conclusion is correct: neither this theorem nor the
companion gap completes any unchanged B08.3 leaf. The mass derivative
proof is independently accepted at the stated fixed negative endpoint.
Finite verifier replay, once available, is a separate receipt and is
not counted as a new analytic result.
