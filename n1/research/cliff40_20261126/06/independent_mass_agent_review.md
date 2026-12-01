# Independent internal AI scope review of Cliff40-06

25 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, agent physical_mass. Author of the
reviewed packet: the separately tasked determinant_curvature agent.
This is a distinct internal AI review in the same model family, not
external human refereeing or formal verification.

## Reviewed snapshot and verdict

The reviewed files and SHA-256 digests are:

| File | SHA-256 |
|---|---|
| determinant_curvature_comparison.md | a83f457f562bdfccb2b6e8bfd5ab3b925eee496f239d6294826d574d9727e779 |
| verify_determinant_curvature.py | 1a9e05e9d4de899b4904c369023f59402061f6261d99b57bf0860f83c82f8141 |
| determinant_curvature_certificate.json | 795858048431a99e972bfbc097b809d8b68f4421b9f7d829ef7186f7d6639488 |

Input main is 8a3955f7e378c1e7779e4e9123f4a83a8ce63e84.
**Accept as a bounded obstruction and conditional comparison theorem.**
The packet does not satisfy full Issue 140 / C16 acceptance and does
not warrant a score change.

## Independent checks of the analytic statements

1. **Actual operator and normalization.** I read the pinned W2
   gap_decay_and_calendar.md at
   72cd7b4a952082f23555239bfa7ea9eef3b4bca4. Its all-compact ratio-three
   Poincaré estimate gives the stated bare gap \(1/54\) at \(m=0\);
   the complete norm is at most nine. Its physical dilation gives
   \(3-3Q(D+Q^{\mathsf T}Q)^{-1}Q^{\mathsf T}\), with a fine
   stabilizer of coefficient one. The packet correctly distinguishes
   that coefficient from the retained Gaussian coefficient three.
   With \(S_W=4\sum_p\mathrm{price}(U_p)\), the gauge weight is
   \(\exp[-\beta\sum_p\mathrm{price}(U_p)]\), \(\beta=4/g^2\).
   The physical determinant action carries \(-1/2\) of the full
   trace logarithm.

2. **New all-compact obstruction.** The added scalar at a site is
   gauge invariant, real, nonnegative and bounded by \(2\epsilon\);
   its support does not grow with the number of holonomy repetitions.
   It vanishes to first order at the identity. The plaquette second
   derivative is \(n^2|\operatorname{curl}A|^2\). On the actual
   centered bare reference,
   \[
   \operatorname{Re}M^{-1}
   =M^{-\dagger}(\operatorname{Re}M)M^{-1}
   \ge(54\cdot9^2)^{-1}I.
   \]
   The full twelve-coordinate trace, Majorana factor and four corner
   incidences give
   \((12/2)(4/24)=1\), hence the lower constant \(1/4374\).
   The trace is real on the preserved reality branch. Spatial
   weighted conjugation commutes with the added diagonal term, so
   the same gap-based decay mechanism remains uniform in \(n\).
   This is an actual-reference counterexample to a supplier implication.
   It does not assert that the modified operator is a generated
   Wilson renormalization output.

3. **Full Hessian comparison.** I expanded both inverse differences
   and all first-jet products. The five displayed bubble products
   telescope exactly, including the term quadratic in the two
   derivative errors. The ordered second-jet term has the required
   sign. The norm invoice follows from submultiplicativity, the
   inverse-series bounds and the full trace factor six per site.
   The vacuum estimate is the integral
   \(6\int_0^1q/(1-tq)\,dt=-6\log(1-q)\); it is a bound per
   volume, not a global determinant-ratio bound.

4. **Marked support and momentum moments.** The stated norm sums
   all derivative labels and includes both endpoints of each marked
   link in its connecting tree. Products share their contraction
   endpoint and have the claimed tree-union estimate. In the full
   Hessian density this gives the factor \(6\mathcal R_2\).
   The exact inequality
   \(\sup_{r\ge0}r^2e^{-\alpha r}=4/(e^2\alpha^2)\)
   then gives (20) and (21). The lifted spatial decomposition is
   explicitly a hypothesis; short torus distance does not silently
   replace winding moments.

5. **Stationary lift and normalization correction.** The total
   first derivative vanishes at the identity by global color
   invariance. This removes the second derivative of the stationary
   lift from the total Hessian, not from every trace allocation.
   The final coefficient bound correctly keeps
   \(V_{\rm fine}/V_{\rm coarse}=L^4\) and the conversion
   \(\alpha_{\rm coarse}=L\alpha_{\rm fine}\).
   Its resulting fine-metric prefactor has \(L^2\), before any
   separately proved scale behavior of the lift or jets.
   My review requested an explicit support definition for the lift
   bound: the final text now sums every coarse-link/color input for
   each fine-link/color output, weighted by a tree containing both
   endpoints of both links. That condition proves the \(B^2\)
   product bound; an unweighted norm would not do so.

6. **Interaction and source response.** Differentiating the entire
   normalized finite Berezin integral gives (24), including its
   connected subtraction. The inserted derivatives are even.
   The full interaction term is retained as a separate invoice and
   is not included in the Gaussian determinant bound by assertion.

7. **Coupling slope and source gates.** The arithmetic
   \(-11/3+2/3=-3\), with factor \(1/\pi^2\), and the ratio
   \(9/11\), are correct in the physical normalization. They are
   identified as inherited reference shell coefficients.
   I inspected the original October History.lean drift and
   History.Transfer clauses and the coupling-reset CubicGate
   declaration. They do impose additional drift and cubic bounds.
   The packet expressly retains the missing blocked lattice
   remainder and all calendar-dependent jet and lift estimates.

## Independent replay

I read the entire verifier and ran from the repository root:

    python3 -I -B n1/research/cliff40_20261126/06/verify_determinant_curvature.py --check

The command exited with code zero and printed:

    PASS: 4 full 12-coordinate exact Pfaffian Hessians; 5-term telescoping; 12 omission controls; 128 holonomy responses; 2 complete plaquette-incidence tori.

The tests use exact rational arithmetic. The first-jet matrices in
the fixtures do not commute. The independent Pfaffian calculation
checks the mixed Hessian without calling the trace-Hessian formula.
Its nilpotent parameter ring retains precisely the mixed derivative
being tested; it does not establish a physical all-order bound.
The finite fixtures are full twelve-coordinate auxiliary matrices,
not sampled four-dimensional interacting Wilson configurations.

## Remaining boundary

No actual generated bound on first and second gauge jets, lifted
moments, stationary-lift norm, or full interaction Hessian is supplied.
No lattice shell remainder uniform in the calendar is proved.
The actual thermal symmetry may permit different quadratic tensors.
The scalar reset requires the correct common coefficient and its
additional acceptance clauses. All these requirements remain explicit.

I recommend integration at exactly that bounded scope. Issue 140 and
C16 should remain open. This review is internal AI evidence and neither
a scientific-score award nor a Lean kernel acceptance.

