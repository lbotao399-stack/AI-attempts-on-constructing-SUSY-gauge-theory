# Independent internal AI review of the constructed reference critical chart

**Reviewer:** ChatGPT, GPT-6 Astra Pro, task /root/b08_interacting_contacts.  
**Author reviewed:** ChatGPT, GPT-6 Astra Pro, task /root/b08_tuned_reference.  
**Human operator:** Li Botao.  
**Date:** 27 November 2026, Asia/Shanghai.  
**Decision:** PASS within the stated complete-reference scope.

This is a distinct internal AI review, not external peer review.
The reviewed [proof](../../tuning/constructed_reference_mass_chart.md),
verifier, certificate and source registry are bound by the receipt
beside this review. The four core hashes match those supplied by the
author. All twelve core and imported-source files were unchanged
through the independent read-only replay.

## Analytic checks

1. **The full ratio and all quotient responses remain.**
   The exact residual numerator in (11) equals the original
   \(s_{2,0}\tau_{1,0}-s_{1,0}\tau_{2,0}\) minus the elementary
   mass factor times the full determinant. The imported bounds
   are complete coefficient-series bounds on the stated signed
   cap, with domains weaker than the new \(N\ge10^{37}\).
   On \(|m|\le2/N\), the logarithmic factor is at most
   \(5184/2591<3\). The exact numerator and relative-denominator
   prices in (13)–(14) are correct. The derivative in (15)
   includes both numerator and denominator derivatives.
   For the second derivative, the four quotient coefficients
   \(1,-2,-1,2\), the first-derivative cost \(4N\), and the
   second-derivative cost \(32N^2\) give the stated
   \(32N^2(1+3\cdot10^{30})^2\) factor before the residual
   numerator bound. Thus no denominator-response term is missing.

2. **The one-percent slope is proved at the declared threshold.**
   The exact derivative of
   \(((1+m)-(1+m)^{-1})/2\) differs from one by at most
   \(2|m|\) on the whole signed cap. Combining it with (15)
   gives
   \[
   \frac4N+\frac{8\cdot10^{40}(1+3\cdot10^{30})}{N^2}
   <\frac1{100}
   \quad(N\ge10^{37}).
   \]
   This controls the entire original interval, not only the
   eventual critical center.

3. **The new zero-mass \(T\)-current bound is complete.**
   In (20), the inequality
   \(\sum_j(1-\cos k_j)^2\le w^2\) proves the displayed
   scalar bound, and
   \(\sinh^2\omega_b=w(w+2)\ge2w\) proves its last step.
   The exact centered product rule (22) retains both images.
   The cited residual theorem supplies the full \(16N\) bound
   on \(H\), including temporal contacts. Multiplication by
   the complete source factor \(12E\), with
   \(E\le2\sinh^2\omega_b\), gives precisely the coefficients
   \(768N\) and \(336\) in (24). The inherited complete shell
   constants then yield
   \[
   768(3508782788121722880)
   +336(5557831965081600)
   =2696612612817750589440<3\cdot10^{21}.
   \]
   The zero spatial term vanishes at zero mass only after its
   full harmonic contribution has been included. Its mass
   coefficients are retained in the full-series inputs and
   finite fixture.

4. **The bias, constructed zero and center comparison follow.**
   The inherited full \(s_{2,0}(0)\) estimate has the required
   \(N^{-8}\) power. Keeping both products of the original
   numerator gives the exact integer in (26) and the bound
   \(4\cdot10^{41}N^{-4}\). Strict positivity comes from the
   pinned all-period theorem. At
   \(-8\cdot10^{41}N^{-4}\), monotonicity makes the Ward mass
   at most \(-98\cdot10^{41}/(25N^4)\). This point belongs
   to the original interval. The intermediate value theorem
   constructs a unique zero, and integrating the full slope
   gives both relative inequalities in (5). On the shorter
   root interval, the derivative-error integration in (28)
   gives the stated \(2\cdot10^{113}N^{-6}\) error. The exact
   integer rounding is valid. The root displacement is
   strictly less than \(1/N\), so the two recentered endpoints
   remain in \([-2/N,2/N]\); (7)–(8) follow by integration.

5. **Reference and interacting statements are kept distinct.**
   The limit defining the complete compact reference is taken
   at fixed \(N\), with all original momenta, spinor/color
   degrees, thermal images and harmonic curvature retained.
   Neither the theorem nor its proof identifies this
   \(N^{-4}\) reference center with the interacting additive
   mass shift or the fixed-output-coupling trajectory.
   No physical partition lower bound, spectral gap or
   infinite-volume clustering assumption has been inserted.

## Independent replay and scope

The command
\[
\texttt{python3 -I -B verify_constructed_reference_mass_chart.py --check}
\]
completed successfully without changing the reviewed files:
**14,323 exact checks**, consisting of **496 pinned complete-trace
checks** and **13,827 checks in the current packet**.
The finite fixture retains all \(12^3=1728\) spatial momenta,
all twelve temporal positions, all four spinor and three color
coordinates, all 36 clover-plane pairs, the harmonic term,
and mass coefficients through order two. Its exact symmetry
multiplicities sum to all 1728 momenta. Its negative controls
detect omission of the coincident mass contact and the harmonic
mass-chart contribution.

The \(N=12\) fixture checks finite identities and does not meet
or replace the theorem's \(N\ge10^{37}\) domain. The arbitrary-period
conclusion rests on the analytic inequalities above. No correction
was required. B08 remains open; accepted Wilson score remains 40.
