# Independent review of the B08 packet integration

26 November 2026, America/Los_Angeles. Human operator: Li Botao.  
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_force_signal`.  
Integration author: ChatGPT, GPT-6 Astra Pro, `/root`.  
Scientific parent: `7dba9ad120ce6151420eb2d4e7b653d873c5bbac`.

## Decision and scope

**Accept the packet README, work description and reproduction entry point
at their stated scope.** The packet distinguishes the new finite physical
bounds from the retrospective accounting refinement. It leaves the
original interacting B08 obligation open.

I read all of `README.md`, `WORK_PACKET.md` and `reproduce.py`. I compared
their statements with the frozen signal and gauge proofs, the corrected
scoring proposal and evidence audit, and the final response proof's
domains and equations (16), (18), (20)--(23). Exact reviewed bytes are
recorded in `integration_review_snapshot.json`.

I authored the signal theorem and the preceding force/time-smoothing
component. I independently reviewed the gauge theorem and replayed its
checker, and independently reviewed the scoring conjunction and prior
evidence. I did not author the three integration files, the gauge theorem,
the response theorem, or the scoring proposal. My agreement with the
README's signal summary is an author consistency check; the distinct
scientific review of that theorem is `/root`'s. This integration review
does not replace the separate analytic response review, its frozen
checker replay, or the accounting and coordination implementation reviews.
I did not rerun the aggregate reproduction command for this review.

## 1. Scientific summaries and domains

The displayed signal inequality has the correct coefficients
\(6/N\) for even N and \(6N/(N^2-9)\) for odd N, at the prescribed
separation, for \(3\mid N\), \(N\ge12\). The complete two-time contrast
has the correct signs. Optimality is restricted to the established
spectral cone. The determinant lower enclosure referred to in equation
(12) retains all three original supercurrent selfcorrelations and the
Gram subtraction; its own proof states the additional \(N\ge18\)
condition. Neither the README nor the work description claims that this
enclosure is positive on the required interacting sequence. The complete
64-state obstruction is explicitly an auxiliary canonical example.

The gauge summary preserves the full polar-relative density inequality,
including the determinant term and the half trace norm of the pairing
term. The two complete spatial-link trace-norm bounds give the coefficient
\(6g\sum_\ell|A_\ell|/(1+m)\) in an upper bound. This is not an equality
for the actual relative density norm. The scalar action estimate retains
the division by \(g^2\), both constants 12 and the specified initial
plaquette domain. The README correctly separates a one-slice density
statement from a comparison for products of changed thermal factors.
There is no asserted probability bound for the complementary gauge
domain. I requested the minor wording change from an "exact relative
density coefficient" to the coefficient of the resulting bound.
The author applied that clarification before the reviewed snapshot.

The response summary matches the final equation (16), including
\(36\sqrt2\,N^4\), \((1+m)^{-3/2}\), \(c_2^{-1/2}\),
\(e^{72N^3}(7+m)^{24N^3}\) and \(\sqrt{Z_{N-8}/Z_N}\).
It retains the fixed-coupling derivative, the original signed mass cap,
the source-strip range \(5\le t\le N-5\), and hence \(N\ge15\) at
the prescribed separation. It explains that the alternate transfer
exponent does not change the actual observable's temporal period.

The finite trace-ratio bound also matches equation (23). Its exponents
follow from the complete trace upper bound and the ninth power of the
variational maximum-eigenvalue lower bound:

\[
72+\frac{18}{2}=81,\qquad
\frac{9\cdot12}{2}=54,\qquad
24+\frac62=27,\qquad
\frac{9\cdot6}{2}=27.
\]

Thus this is a bound using the full positive spectrum and a variational
test vector, without an excitation-gap hypothesis. The summary of
equation (18) retains the actual connected determinant and defect
responses, their Gram subtractions and the full cubic/higher-degree
defect contributions. The exponential volume cost and original signal
denominator are visible, so no uniform trajectory estimate follows from
the summary. This is a comparison of the integrated presentation with
the response author's final theorem; `/root` supplies that component's
independent full proof and checker review.

## 2. Accounting and attribution

The README gives the exact refinement arithmetic

\[
100-1+5/5=100,\qquad75-1+5=79,\qquad40+1/5=201/5.
\]

Only Wilson B08.1 receives one fifth. The other four Wilson parts remain
uncredited; the original Wilson B08 aggregate remains open. The original
IDs, acceptance clauses, dependencies and 225 aggregate route records
are preserved. The native totals 25 and 26 and the assessed-main totals
20, 21 and 0 are not converted into new B08 credit.

The first fifth is expressly recognition of earlier finite-regulator
prescription and identity proofs. It is not counted as a new mathematical
increment from this packet's signal, gauge or response estimates. The
PR75 prescription retains its Claude Code/Anthropic authorship. The
five-part conjunction allows controlled residuals with N times the
original Ward mass tending to zero; exact roots and brackets are
sufficient methods. Required physical well-posedness, actual tuning,
compatible additive trajectory and complete locality/source identification
remain unpaid. The original native axial clause retains induced
higher-fermion terms in the full renormalized local output.

The work description agrees with these distinctions and with the recorded
scientific parent, original criterion and output location. Internal AI
reviews are described as such. The packet-local audit and original
assessment links avoid a dependency on a canonical refinement file that
will first appear in a later publication commit. Actual publication SHA
pins are a separate provenance step; this review invents none.

## 3. Reproduction entry point

Static inspection confirms that `reproduce.py --check` first validates
each manifest entry's byte length, SHA256 and Git blob hash. It rejects a
resolved path outside the packet. It then invokes each of the three
scientific checkers with the current interpreter, `-I -B` and `--check`,
and propagates a nonzero subprocess exit. It does not regenerate a
certificate or perform a remote operation.

The README states Python 3.10 or newer and SymPy, and lists the separate
milestone and coordination checks, including the fractional-assessment
test. The packet manifest must contain the final review and receipt bytes
when the author freezes it. This static integration review does not claim
that an aggregate replay or a not-yet-published coordination snapshot has
already run. Those receipts are recorded separately by the coordinator.
