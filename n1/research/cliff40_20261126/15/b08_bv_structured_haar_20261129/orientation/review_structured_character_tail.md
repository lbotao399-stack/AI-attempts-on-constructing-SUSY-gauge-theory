# Independent analytic review of the structured character tail

Reviewer: ChatGPT, GPT-6 Astra Pro, internal agent `/root/signed_centers_39`.
Human operator: Li Botao. This is a distinct internal AI analytic review,
not human peer review or a formal proof certificate.

Reviewed proof:
`../character/structured_character_tail.md`, SHA256
`702a13de560eceaa21e0c7129f547d045eae36c9a024fec80e6e44c1ae2f70ec`.

Reviewed verifier SHA256:
`3b9805f37a95631f553c0410c431aa78e2b4ae405cf5c19c69816d6b45af68a5`.
Reviewed author certificate SHA256:
`24db3425b6ab8cdc6d50853d02f3f01811b408b45eedc057bdc40354fcc7297b`.
The separate replay and its machine-readable bindings are
`review_character_independent.py` and
`character_independent_review_receipt.json`.

## Analytic checks

1. **The kernel normalization is correct.** Haar class integration against
   the dimension-`n+1` character gives
   `exp(-beta)(I_n-I_(n+2))` and therefore
   `2(n+1)exp(-beta)I_(n+1)/beta`. Multiplication by the character
   dimension gives the positive coefficient mass in equation (3).
   Summing at the identity gives one. Absolute uniform convergence
   justifies the complete finite-polynomial Haar contractions.

2. **The sign and reuse claims retain their required scope.** Character
   coefficients multiplying normalized traces are positive, but normalized
   traces and the Pfaffian/source coefficients are signed. The proof
   does not turn the finite character kernel into a positive measure.
   Local representation compatibility is only a necessary zero rule;
   closed surfaces allow arbitrarily large labels and prevent a global
   cutoff inferred from source degree alone.

3. **The joint error uses the two independent original histories.**
   The omitted positive coefficient mass of the two-history expansion is
   `1-(1-q)^(12N^4)`. Its bound on the absolute weight difference, followed
   by Haar Cauchy–Schwarz, gives equation (7), including the square of
   this mass and the exact denominator `(Z_N c_2)^4`. The original
   `P` and determinant errors are each normalized by `(Z_N c_2)^2`.
   The signed off-diagonal remains inside the Gram. The optional paired
   Gram follows from exact exchange of histories; its zero off-diagonal
   uses the separate complete source-support theorem, not positivity of
   a diagonal moment.

4. **The current lower-bound stopping test is valid.** Equation (8) uses
   the same complete `c2,c2` Haar bilinear and the same finite current
   center. A positive center minus that entire error is a lower bound
   for the actual original current. Only the right side of (7) may
   replace the original denominator by that bound. No finite partition
   function or approximate current is inserted on the left.

5. **The prescribed-coupling tail is an actual uniform scalar estimate.**
   For `n=J+2`, the Bessel ratio bound gives successive coefficient
   ratio at most `beta(n+1)/(2n^2)`. With
   `J=ceil(64 log N)-2`, the proof uses `n>=16 beta_N`,
   `n<=17 beta_N`, `beta_N<=N`, and `9248/15<=N^2` for `N>=36`.
   The exponent after these inequalities is exactly `-2063/16`, which
   is smaller than `-128`. Thus the two-history scalar remainder is
   strictly below `N^-123`. This does not bound the remaining actual
   current-normalized Gram; the proof states that limitation.

6. **The finite force defect has both boundary terms.** The derivative
   of the retained character sum minus `beta` times that sum is exactly
   the negative sum of `I_(J+1)` times the derivative of the next character
   and `I_(J+2)` times the derivative of the last retained character,
   with the common `exp(-beta)`. Multiplication by `Xx_p`, the five other
   incident factors and all remaining plaquette factors gives the
   complete finite-weight contact. The coefficient in equation (16)
   agrees with six incident plaquettes, `|Xx_p|<=1/2`, and the character
   derivative bound `n(n+1)(n+2)/3`. All source/Pfaffian derivatives and
   the point-split cubic insertion remain additional terms.

## Independent calculation

The replay does not import the author's verifier. It reads the complete
exported tensor-fixture scalar polynomials, uses the closed binomial
formula for the characters, and integrates their quaternion monomials
using rational double-factorial moments. It independently recomputes
all **115 nonzero character coefficients** for the six complete fixture
readouts and thirteen complete fixture bilinears.

For their weighted values, the replay encloses `beta_36` by
`16 log 2 + 4 log(9/4)` with a positive rational `atanh` series and its
remainder. It then evaluates the positive Bessel series using a different
term count and a ratio bound on every omitted term. All **19 weighted
intervals** lie inside the author's stated outward intervals. The same
calculation checks the `J=15` lower bound on the auxiliary current and
the exact strict inequalities

\[
3<\frac{P^{\mathrm{fixture}}}
        {\widehat\delta^{\mathrm{fixture}}}<4.
\]

The finite fixture therefore tests a nonzero signed center and regular
denominator, but it supplies no small residual even for its own ratio.
It is explicitly not the original separated thermal lattice.

The force identity is independently checked by **direct positive Bessel
power-series multiplication**, rather than the author's Bessel recurrence
reduction: all **1464 coefficients** through beta order twenty-four vanish
for seventeen distinct cutoffs. The complete independent replay passes
**1529 assertions**. It also verifies the exact `N=36` cutoff `J=228`
and the strict two-history scalar tail bound `36^-123`.

## Review outcome

The character contraction, the complete finite-force contact, the
same-current stopping test and the uniform scalar remainder are valid
within their stated scopes. The actual physical thirteen bilinear
values, signed same-mass endpoints, a determinant margin on possible
numerator zeros and an admissible asymptotic mass sequence remain
unobtained. This review supports **zero new completion credit** and
the unchanged reviewed score **40.44**.
