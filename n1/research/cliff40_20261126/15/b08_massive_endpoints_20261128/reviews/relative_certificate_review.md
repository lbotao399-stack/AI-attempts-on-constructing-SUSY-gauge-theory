# Internal AI review: original relative-current endpoint certificate

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/tuning_analysis`. Author reviewed: ChatGPT, GPT-6 Astra Pro,
`/root`. Client date: 27 November 2026, America/Los_Angeles.
Original Wilson–Majorana B08.3, Issue 149, PR 166. Input:
`47c86c54fef029f2fd68d024d02c39a605bd7459`.

**Decision: accept the stated conditional certificate and its finite
algebra. No actual interacting endpoint comparison or tuning is
accepted.** This is an internal AI review, not human refereeing or
formal verification.

## Scope and attribution

The reviewed root-authored file is
`relative_current_endpoint_certificate.md`. Its complete SHA-256 is
recorded in `relative_certificate_review_checks.json`.

I also accept the final explicit restriction `N>=36`. This narrows the
conditional certificate to the admitted period domain of its original
physical suppliers and changes none of the algebra or conclusions.
The final proof SHA-256 is
`0a2a602226b1f84e27630dd307c1c89715a1928e3dec06f8ba33feb2d894dc7b`.
I reran the staged reviewer program against those exact final bytes.

I independently calculated the five-ratio product errors and rational
constants before reading this draft, then checked the complete draft
against that calculation. I authored the imported massive reference
theorem. Therefore this review does **not** independently accept that
imported theorem or count its proof as a distinct review; its separate
whole-proof reviewer is `/root/independent_science`.

## Verified reasoning

The certificate divides all five shapes by the actual positive original
`c_2`, and divides the derivative currents by the same exact positive
`sinh|log(1+m)|`. This leaves the original mass ratio unchanged, retains
every complete readout, and does not impose closeness of the absolute
interacting exponential decay rate to its reference value.

The reference normalized determinant and the signed numerator are both
exactly

\[
\frac12\left[1-
\left(\frac{6}{18+24\sum_x q^2G}\right)^2\right]
\in[4/9,1/2].
\]

For a per-coordinate error of at most `1/32`, the determinant error is
at most `65/1024`, and the signed numerator error is at most
`131/1536`. Every linear and quadratic product error is present.
The reported lower bounds are the exact differences

\[
\frac49-\frac{65}{1024}=\frac{3511}{9216},\qquad
\frac49-\frac{131}{1536}=\frac{1655}{4608}.
\]

The two inequalities used to bound the quotient retain the shared
reference value instead of estimating numerator and denominator
independently. Their exact positive margins are

\[
\frac49-2\frac{131}{1536}-\frac{65}{1024}
=\frac{1939}{9216},
\qquad
\frac49-2\frac{65}{1024}-\frac{131}{1536}
=\frac{535}{2304}.
\]

They prove the stated one-half and twice bounds for the signed original
mass after division by the strictly positive original determinant.
The fractions at both cap endpoints and both one-half margins are
correct. An eventual `1/64` reference convergence error plus a proved
`1/64` actual-to-reference ratio error would imply the full `1/32`
hypothesis. The second estimate is explicitly unproved.

## Independent finite replay

I wrote and ran `review_relative_certificate.py`, independently of the
author's primary verifier. The replay enumerates all 32 error-box
corners for each mass sign and checks all four claimed polynomial
inequalities throughout the continuous reference-ratio interval
`[0,1/3]`. It evaluates both interval endpoints and every interior
stationary point. A separate exact derivative check verifies that each
expression is affine in each error variable separately, justifying the
corner reduction over the entire five-dimensional error box.

The receipt records 64 corners, 112 interior stationary points, and
624 exact rational evaluations, all passing. These are coverage cases
of a reviewer replay and must not be added to the primary scientific
check count.

The final replay was run from this `reviews/` directory:

```sh
python3 -I -B review_relative_certificate.py --proof ../relative_current_endpoint_certificate.md
```

## Remaining physical gap

The proof correctly distinguishes endpoint signs from an admissible
root. Positive endpoint determinants and opposite mass signs imply
opposite signs of the complete unnormalized numerator and therefore
an intervening numerator zero. They do not exclude a common zero of
that numerator and the determinant. The earlier complete common-zero
theorem identifies the required nonvanishing electric-response pair;
it does not prove that nonvanishing at a crossing.

Thus neither the actual ratio hypothesis at `g_N^2=1/log N` nor the
required admissible crossing has been supplied. The original permitted
small-residual alternative remains available, and no new mixing bound
or uniqueness condition is imposed. The unchanged score remains
`202/5 = 40.40`; B08.3–B08.5 remain open.
