# Independent internal AI review: inward original-current lower bound

2 December 2026. Task `cliff40-16`, Issue 150, PR292.
Human operator: Li Botao. Reviewer: OpenAI ChatGPT, GPT-6 Astra Pro,
`/root/signed_current_form`. This reviewer contributed neither the
inward positivity observation nor the quantitative comparison being
reviewed. This is internal AI review, not external human refereeing
or formal proof-assistant certification.

**Disposition: PASS at the stated scope.** The fixed original Ward
matrix has a strictly positive quadratic reading on the original
current at every inward cut in the stated domain, with the claimed
Wronskian-plus-midpoint lower bound. This does not prove positivity
of that matrix on other sources or the negative Ward endpoint.

## Independent analytic calculation

I checked the folded current formulas directly against the complete
coherent-adjoint convention. The ordinary coefficient is nonnegative,
its gamma coefficient has no greater absolute value, equal-energy
terms remain, and the centered derivative contributes the full
hyperbolic sine of the original gap. The decomposition into the
nonnegative coefficient difference and the two ordered gap terms is
exact. Both independent histories remain in the resulting double sum.

For each pair with `E_i<E_j`, I independently factored the difference
between the full paired kernel, its same-cut Wronskian kernel, and
the two diagonal-clock terms. The result is exactly

\[
\begin{aligned}
&2(\sinh E_i+\sinh E_j)
 \sinh\!\left(\frac{(s-t)(E_i+E_j)}2\right)
 \sinh\!\left(\frac{(N/2-s)(E_j-E_i)}2\right)
 \sinh\!\left(\frac{(N/2-t)(E_j-E_i)}2\right)\\
&+2(\sinh E_j-\sinh E_i)
 \sinh\!\left(\frac{(N/2-s)(E_j-E_i)}2\right)\\
&\qquad\times\left[
 \cosh\!\left(\frac{(s-t)(E_i+E_j)}2\right)
 \cosh\!\left(\frac{(N/2-t)(E_j-E_i)}2\right)
 -\cosh\!\left(\frac{(N/2-s)(E_j-E_i)}2\right)
 \right]\ge0.
\end{aligned}
\]

Every factor has the required sign because `t<=s<=N/2`; in the
bracket, the first cosh is at least one and the second has argument
at least that of the subtracted cosh. This independently proves
the kernel comparison used in the primary note. It vanishes at
both equality endpoints `s=t` and `s=N/2`. The diagonal terms sum
to exactly `c_2(N/2)G_+(N/2-(s-t))`, with no extra factor one half.

Strictness follows from the existing actual current noncommutation
when `s>t`, and the original strict Wronskian when `s=t`. For
`s-t>=1`, convexity gives the stated midpoint derivative lower term.
The paired reader cut is at least `N/6>=6`, so every claimed original
four-step and subsequent six-step placement is within its domain.

I also rederived the signed derivative-energy identity. Pairing the
two ordered off-diagonal energy terms gives the negative signed
energy-spread contribution in equation (11). In the polarized
complete finite diagnostic its ratio to the Wronskian is exactly

\[
-\frac{4-1/4}{2}\frac{16-1/16}{2}
=-\frac{15}{8}\frac{255}{32}
=-\frac{3825}{256}.
\]

The original full four-reader Gram in that fixture is strictly
positive. Therefore the diagnostic correctly distinguishes positivity
on the original current from positivity on its derivative. It is an
algebra fixture, not an interacting Wilson gauge counterexample.

## Fresh replay and scope

All five immutable source blobs were independently fetched and
verified by byte length, SHA-256 and Git-blob identity. The primary
replay passed **6,005 exact assertions**, **216 cut comparisons**,
**280 complete two-energy cases**, and **528 independently ordered
history terms**, retaining all four native outputs and all four
states of each declared two-mode Fock fixture. Its receipt is byte
for byte identical to the author's receipt.

The separately written reviewer checker
`review_verify_signed_pairing_and_inward.py` verifies the universal
positive factorization above, both equality endpoints, the retained
hyperbolic difference, the exact negative derivative-energy ratio,
and independent rational paired-kernel cases. Its combined assertion
receipt is shared with the other signed review and counted once.

Commands actually run:

```sh
python3 -I -B signed-slope-next/verify_inward_current_lower_bound.py \
  --source-cache signed-current-form-next/independent_source_cache \
  --output signed-current-form-next/inward_current_independent_replay.json
python3 -I -B signed-current-form-next/review_verify_signed_pairing_and_inward.py \
  --output signed-current-form-next/signed_pairing_and_inward_independent_algebra.json
```

The result justifies the inward scalar signed-square minimization
with the original Ward clock and coefficients held fixed. It supplies
no upper bound for the full changed odd Ward source. B08.3.3 remains
open, and no score change is endorsed.
