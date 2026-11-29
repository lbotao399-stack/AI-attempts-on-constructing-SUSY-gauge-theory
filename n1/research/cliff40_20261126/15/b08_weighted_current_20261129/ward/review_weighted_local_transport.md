# Independent analytic review of the retained-density transport estimate

29 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/ward_cancellation`.
Author reviewed: `/root/moment_control`.
Scientific input: `b9166c73bd3c4f1504f9ae9967b56086e67c199f`.

Reviewed local draft: `../moments/weighted_local_transport.md`, SHA-256
`65a0242e51c8d5eeb4525891a670496aa7488c97cabc2350aa5f2d807e242e8c`.
This is a distinct internal AI analytic review, not external human
refereeing or a formal proof-system certificate.

The reviewed final version explicitly restricts its actual-current
insertion to the inherited normalization domain \(\beta\ge4\).
Its universal local operator estimates retain their stated
\(\beta>0\) domain. This clarification is included in this review.

## 1. The new local norm comparison

The scalar integral in the author's equation (4) is positive because
the complete frozen canonical density is a positive operator. Its
maximizer exists by compactness. Along any one-link geodesic, the
Wilson logarithm changes by a cosine term and a sine term. The
normalized weighted mean of the sine coefficient is zero at the
maximizer. The mean cosine coefficient is at most \(4\beta\).
Jensen's inequality consequently gives exactly

\[
\frac{\text{scalar integral at the geodesic endpoint}}
 {\text{scalar integral at its maximizer}}
\ge e^{-4\beta(1-\cos\theta)}.
\]

The denominator is strictly positive whenever the norm test is
nonzero. The estimate holds throughout the full radial interval;
no Taylor estimate or sign of the pointwise square-root kernel is
needed. The inherited complete-density comparison supplies the
additional factor \(e^{-6\pi/(1+m)}\).

The original kernel section has squared norm one because its
convolution square is the Wilson kernel, whose diagonal is one.
The resulting integral is \(\lambda_0(6\beta)\). Direct change of
variables gives

\[
\lambda_0(6\beta)
=6^{-3/2}\frac2\pi\int_0^{12}
e^{-\beta x}\sqrt{x(2-x/6)}\,dx
\ge6^{-3/2}\lambda_0(\beta).
\]

Thus the author's equation (3), and its congruence form (11), follow
with the stated constant. Repeating the argument with other omitted
bond coordinates treated as parameters is valid: the positive
operator remains a direct integral in those coordinates, and its
norm is their essential supremum. The four-factor and eight-factor
constants therefore have the displayed exponents.

## 2. Kernel commutators and exact constants

Integrating the derivative of
\(x^{3/2}(2-x)^{1/2}e^{-\beta x}\) gives the equality in the author's
(12); both boundary values vanish. Therefore the normalized Wilson
radial mean of \(x\) is at most \(3/(2\beta)\). The fundamental
matrix difference has exact squared norm \(2x\), so the positive
kernel Schur estimate gives (13).

The square-root inequality used in (14) is valid for bounded positive
operators without a positive pointwise square-root kernel. Apply
operator monotonicity in both directions to
\(K_e\) and its complete unitary conjugate by the fundamental link
matrix. Each difference of square roots is bounded above and below
by the square root of the original norm difference times the
identity. This proves the stated squared commutator estimate.

The density and spectator factors are retained in (15). Iterating
the kernel difference over four or eight ordered fundamental factors
gives (16)--(17), including repeated links. The number of different
omitted bonds is at most the number of matrix factors; the local
density constant is greater than one, so using the latter count is
an upper bound.

The complete clover square has \(8\cdot8=64\) ordered terms, each
with coefficient modulus \(1/64\). The auxiliary trace costs at
most two in norm. Thus its squared bound is

\[
2^2\cdot8=32
\]

times the eight-bond constant. The coefficient \(4/N^3\) multiplying
exactly \(3N^3\) spatial and plane terms costs twelve in norm.
Its squared constant is therefore

\[
12^2\cdot32=4608.
\]

No canonical fermion contact has been identified with this scalar
coefficient; the author's scope statement retains the quadratic
fermion contribution.

## 3. Actual current placement and the boundary of the theorem

The column used by the author is exactly

\[
T^{(t-4)/2}(TT_{\chi_a}T)T^{(N-t-4)/2}
=T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}.
\]

Its full spinor Hilbert--Schmidt norm is the original
\(N^3Z_Nc_2(t)\). The fundamental auxiliary identity contributes
exactly two in (21). The bounded weighted commutator extends to this
full column by continuity, so no unpaired inverse kinetic power is
applied. Substitution \(\beta=4\log N\) gives exactly the two
constants in (23), uniformly for \(|m|\le1/2592\).

The estimate retains \(\|T\|_{\rm kin}\), the left \(T^{1/2}\)
factor, and the original complete current column. None of these may
be removed by this proof. In particular it proves neither a bound
relative to the quadratic form of \(T\), nor a comparison of the
one-gluino-density column with the full current. The other ordered
contact corrections and differentiated electric source remain.

**Review conclusion.** No error was found in the new analytic chain
from the author's equations (3) through (23), under the explicitly
imported complete-density tangent estimate. This is a quantitative
transport result for the stated retained-density normalization. It
does not establish an actual Ward numerator sign, an admissible
tuned mass, or an additional accepted scoring leaf.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/ward_cancellation`.
