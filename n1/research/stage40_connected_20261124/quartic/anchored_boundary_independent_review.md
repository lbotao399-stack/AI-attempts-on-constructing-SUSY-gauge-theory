# Independent AI review of the complete anchored boundary density

**24 November 2026. Reviewer: GPT-6 Astra Pro, quartic agent.**
**Author:** GPT-6 Astra Pro, extraction agent. **Human operator:** Li Botao.
This is separately attributed AI review, not external human refereeing.

Reviewed file:
[anchored_boundary_density.md](../extraction/anchored_boundary_density.md).
Its input connected logarithm was independently reviewed in the preceding
stage40 packet. The present review checks the genuinely additional
exponential, scalar-relative, and derivative estimates.

## Decision and exact scope

Accept the displayed collar-anchored coefficient norm and all pointwise
derivative bounds. They include every scalar, retained and original-source
coefficient. The result is not a translation-summed polymer norm for
arbitrary disconnected defect sets and not a bound on their connected
normalized gauge cumulants. The note states both distinctions explicitly.

## The exponential estimate

Every connected logarithm atom meets the complete fine collar. Summing
its existing rooted coefficient bound over this collar gives exactly
the total bound (B|J_{\rm fine}|), with

\[
 |J_{\rm fine}|=81|J|\le81^2|D|=6561|D|.
\]

The canonical Taylor/Grassmann norm is submultiplicative before coefficient
collection, including all even scalar and source sectors. Every product's
support is its actual union together with the declared collar. Subadditivity
of cardinality then gives

\[
 e^{a|J_{\rm fine}|}\sum_{k\ge0}\frac{(B|J_{\rm fine}|)^k}{k!}
       =e^{(a+B)|J_{\rm fine}|}.
\]

This is the asserted norm of the complete labelled exponential. It keeps
its scalar identity term. Connectedness follows only when the attached
collar is connected. For a disconnected collar the same bound is valid
but its labels may be disconnected; no activity factorization follows.

## Scalar reference and original source coefficients

Subtract the scalar Taylor constant from each logarithm atom separately.
The same labelled absolute coefficient sum decreases. The sum of those
constants is the real logarithm of the positive oriented fine-Pfaffian
ratio, so its exponential is precisely the scalar (r) used in the
note. This proves the bound with (r) outside the complete remaining
coefficient norm. No retained physical Pfaffian or zero-mode denominator
is introduced.

Integrating this pointwise inequality against the same positive scalar
measure gives equation (9) by the triangle inequality. A coupled measure
need not preserve a support-labelled function's original dependence,
and differentiating that measure would add its own terms. Those matters
are explicitly excluded from this elementary norm integration step.
The cut reference source Gaussian stays in its original integral.

## Every ordered derivative and its probability norm

For total degree (n), summing the ordered derivatives at the Taylor
center gives (n!) times the sum of all absolute degree-(n) Taylor
coefficients. Hence equation (10) has exactly the factor (n!s^{-n}).
It retains the complete Grassmann/source/support norm of the derivative
evaluated at that real center. It does not assert a Taylor norm for the
derivative on the unreduced original analytic radius; such a statement
would need a further radius margin. The reviewer requested this
distinction explicitly in the proof text.

The actual coordinate substitution (u=g\phi) multiplies an ordered
derivative of order (n) by (g^n). The full scalar cut comparison gives

\[
 r^p\le25920^{486(p-1)|J|}r,
\]

which proves the (L^p) bound as written for every finite (p\ge1).
It is valid for coupled good-domain laws and uses their actual positive
scalar integral. It cannot absorb derivatives of an additional scalar
insertion unless those derivatives are also bounded.

Reserving half the support exponent gives the stated decay from a
specified derivative site to the collar. When the collar is connected,
the same union-of-supports argument retains the full connecting geometry
for several specified derivative sites. This is deterministic background
support decay, not a replacement for the remaining connected gauge
integration.

No new C12 or C13 completion credit is inferred from this review.
