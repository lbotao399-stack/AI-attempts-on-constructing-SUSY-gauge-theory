# Analytic review of the original scalar residual certificate

28 November 2026, UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/current_conditioning_audit`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root`.
Original Wilson–Majorana B08.3; Issue 149, task `cliff40-15`, PR 166.
Input: `df6f09e3ff32dc5a3ad2d36af0fcc7d59beba6c5`.

**Decision: accept the exact scalar equivalence, complete error supplier,
strict-witness search, and stated limits. No actual original-family tuned
mass or additional score follows. The input score remains 202/5 = 40.40.**

This is an internal AI analytic review with a separately executed replay.
It is not external human refereeing or formal verification. I authored the
companion common-zero geometry and therefore do not represent its results
as independently reviewed here. That companion has a separate review by
`/root/current_strictness_audit`. I also suggested explicitly distinguishing
the final existence quantifiers from an effective precision schedule; the
root author added that clarification. I did not author the scalar search,
its error calculation, or its finite verifier.

## Analytic audit

1. The normalized original numerator and determinant both have the same
   divisor `Z_N^2`. The pinned conditioning theorem supplies `Z_N > 0`
   throughout the signed cap. Their quotient is consequently precisely
   the original physical mass, with the original independent integrations.
   For real amplitudes and positive rational precision, the exact identity
   is

   \[
   \widehat\delta\ne0,\quad N|P/\widehat\delta|<\eta
   \quad\Longleftrightarrow\quad
   P^2-(\eta/N)^2\widehat\delta^2<0.
   \]

   At a determinant zero the right-hand expression is `P^2`, so it cannot
   be negative, including at a common zero. Clearing the square therefore
   introduces no false admissible point. Eliminating the two graph
   coordinates changes no physical source or integration space.

2. The supplied numerator and determinant degrees differ by one. Their
   squares differ by two, so the leading scalar coefficient comes solely
   from `P^2`. Squaring the pinned bound gives exactly the coefficient
   `82944`, exponent `-96 beta N^4`, denominator power `4N/3`, and degree
   `24N^4-4N/3`. A positive leading coefficient of this even-degree
   polynomial provides neither a negative value in the cap nor a real
   tuned mass. The proof does not use it to infer existence.

3. The six canonical unweighted current polynomials have no explicit beta
   factor. The full signed Pfaffian coefficients, all clover leaves,
   thermal signs and original spinor outputs remain inside each complete
   integration. Their coefficient bound `M` bounds the integrands on
   `|m| <= 1`; the complete Wilson weight has modulus at most one.
   Differentiating that weight gives the raw beta bound `12N^4 M`.
   This argument does not declare the separate cubic defect or physically
   converted source factors beta independent.

4. The Taylor error is the Lagrange remainder for the exponential on a
   nonnegative real argument. Its factor at the intermediate point is
   at most one. The factorial denominator eventually dominates every
   fixed power of `48N^5`, so selecting the prescribed Taylor order is a
   terminating rational calculation. The exact normalized quaternion Haar
   moments integrate each finite polynomial over every original link.
   The remainder encloses every omitted exponential order.

5. The logarithm series and its positive tail enclose exactly `4 log N`.
   Intersecting with `[4,4N]` preserves that value. The midpoint distance is
   at most half the interval width, so width at most
   `epsilon/(12N^4 M)` contributes at most `epsilon/2` of raw error.
   Together with the Taylor allocation this gives error at most `epsilon`
   for each complete amplitude at the prescribed coupling. No rounded
   coupling or weakened running constant is substituted.

6. Two independently integrated factors each have bound `M` and error
   at most `epsilon`. The difference of their product has bound
   `2M epsilon + epsilon^2`. Thus each original two-product determinant
   has error at most

   \[
   4M\epsilon+2\epsilon^2\le6M\epsilon.
   \]

   Each exact determinant has modulus at most `2M^2`. The difference of
   its square is therefore bounded by

   \[
   6M\epsilon(4M^2+6M\epsilon).
   \]

   Summing with the original coefficient `(eta/N)^2` gives precisely
   equation (11). Forming products after the complete integrations is
   essential; the checker includes a negative control against replacing
   them by an integral of a product on one history.

7. Every stage constructs finitely many exact rational objects and
   evaluates a finite dyadic mass grid. A negative upper enclosure proves
   the original strict quotient bound and a nonzero original determinant.
   Conversely, any real strict witness has a relative open interval with
   a fixed negative margin. All sufficiently fine grids meet that
   interval, including one-sided endpoint intervals. The error in (11)
   tends to zero, so a sufficiently late stage accepts. The exact result
   is termination if and only if a strict witness exists for the supplied
   cutoff and precision. Nonexistence and equality at the threshold do
   not make this a terminating decision procedure.

8. Differentiating the complete unweighted mass polynomial gives bound
   `6N^4 M` for each raw amplitude. The four terms in each differentiated
   determinant give `24N^4 M^2`; differentiating the scalar then gives

   \[
   96N^4M^4\bigl(1+(\eta/N)^2\bigr).
   \]

   The displayed certificate radius divides the recorded positive
   negativity margin by twice this bound. On its intersection with the
   cap, at least half that strict margin remains. This interval is
   produced after success and is not an assumed tuning domain.

## Actual finite replay and negative controls

Executed from the workspace root:

```sh
python3 -I -B continuation40p45/tuning/verify_original_scalar_residual_certificate.py
```

The command exited with code zero. Its output, saved in
`scalar_reviewer_replay.json`, is byte-identical to the frozen certificate.
All **14 declared grouped exact checks** passed. The 4096 amplitude/error
corners are coverage inside one declared group, not 4096 extra checks.
The four immutable original source pins were separately checked against
their lengths, SHA256 values and Git blob identifiers; they are not added
to the 14.

The controls reject equality at the requested bound, a common numerator
and determinant zero, a noncommon determinant zero, and an unresolved
error enclosure. They retain an auxiliary in-cap nearby witness whose
mass quotient tends to zero while its finite mixing grows. Separate
fixtures check a mass pole, the insufficiency of positive highest
coefficient, and the actual finite dyadic acceptance arithmetic. These
tests do not establish the continuous error theorem by sampling; that
theorem is checked analytically above.

The dyadic fixture returns stage 9, mass `-1/2592`, and strict upper bound
`-13377871/53747712` after 519 grid evaluations. These are exact results
for the declared auxiliary amplitude tuple. They are not a computed
Wilson–Majorana integral or an actual physical tuned mass. The verifier
also labels its physical-integral list empty and its tuned-sequence claim
false.

## Scope retained

The search accepts nearby regular points even if an excluded common point
has a removable zero in the mass quotient. It requires finite mixing at
each accepted point, not a uniform mixing bound across cutoffs or along a
nearby sequence. The common point itself remains excluded. Further source
and interacting-trajectory conditions remain unchanged.

The final limiting quantifiers are an existence equivalence. Their truth
would not by itself supply a computable convergence modulus or a specified
effective precision schedule. The final proof states this distinction
explicitly; `eta_N = 1/N` is correctly described as a stronger sufficient
target. Neither these quantifiers nor an original-family witness at every
sufficiently large cutoff has been established here. The existing total
conditioning algorithm cannot supply that missing tuning existence.

The companion snapshot freezes the exact proof, verifier, certificate,
replay, attributed companion proof, source registry and original source
bytes used for this review. No proof or checker modification was made
during this replay.
