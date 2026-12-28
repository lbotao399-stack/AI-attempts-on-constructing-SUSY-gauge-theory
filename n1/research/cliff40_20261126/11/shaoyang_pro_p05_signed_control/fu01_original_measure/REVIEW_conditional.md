# Independent internal review of the conditional slice and action-tail result

Reviewer: ChatGPT GPT-6 Astra Pro, agent /root/fu01_density.
Human operator: Guo Shaoyang. I did not author or edit the reviewed proof
or verifier. I separately authored density_bounds.md; that is not reviewed
here. This is distinct-agent internal AI review, not external human
refereeing or formal kernel certification.

## Decision and exact files

Accept the stated finite original-law conditional positivity, normalized
slice reweighting, essential density range, and one-sided center-reflected
action tail. No unresolved mathematical objection remains within this
scope. The complete C14 source ratio and tuned physical root remain open.

| File | SHA-256 |
|---|---|
| conditional_split.md | edf2467d0541614b9ccaf6a3b6a0a02a0208dad64dd9836e7466317c9347cfc8 |
| verify_conditional_split.py | e7524db68f85c6af081464ab00be0b57f7787e84a5085dff6dbc58f6a317bcc1 |

I read the entire proof and verifier, and inspected the inherited original
canonical transfer in signed_mass_transfer_boundary.md and the measurement
insertion in c14_original_spatial_current_contact.md. The old finite
positive examples and negative-Pfaffian inertia calculation were not rerun.

## Analytic checks

1. The cut-law normalizer in equation (1) is exact. Removing one spatial
   action term gives gamma_0=exp(beta A_s)gamma, while the physical target,
   comparator p_c, fermion coefficients and source radius stay fixed.
   Thus q=Z_c/Z_c^0 and w=exp(-beta A_s)/q have expectation one. Equations
   (2) retain the actual original signed denominator.

2. The signed slice marginal is nonnegative for nonnegative gauge-invariant
   spatial multipliers. In the inherited factorization T=J*J, the literal
   spatial multiplier becomes J*hJ; cyclicity puts it on S=JJ*. Therefore
   its signed expectation is Tr(h S^N)>=0. No commutation with the kinetic
   convolution or thermal density is assumed. This applies to the actual
   fundamental spatial Wilson action, not only center-blind observables.
   Gauss projection is compatible because the multiplier is gauge invariant.

3. Multiplying by exp(beta A_s), which is positive, bounded at fixed
   regulator and measurable on that slice, preserves this projected
   positivity for gamma_0. Hence E_nu0(P|F_s)>=0. This is compatible with
   nonzero E_nu0[(-P)_+|F_s]; it does not assert pointwise Pfaffian positivity.

4. The denominator in (5) uses projected positivity and slice measurability
   of w. The source estimate keeps M-P>=0 and its full conditional tail.
   Equation (7) has the correct positive-part sign and the exact endpoint
   difference (1-q_0)/q. No homogeneous power-trace bound is silently
   assigned to the cut-law denominator.

5. On even N the central spatial link configuration is periodic and gives
   every selected spatial plaquette -I. It leaves each adjoint link equal
   to I. Both action endpoints have positive-measure neighborhoods under
   the strictly positive comparator law, so the essential range ratio is
   exactly exp(6 beta N^3), irrespective of the unknown normalizer q.
   At beta=4logN this is N^(24N^3); at N432 the exponent is 1934917632.
   The statement concerns density extrema, not actual source ratio or TV.

6. The time-independent central transformation flips all spatial
   plaquettes and preserves every temporal plaquette. Therefore
   A maps to 6V-A and the gauge weight transforms by
   exp[-beta(6V-2A)]. Haar measure, p, p_c and canonical source minors are
   preserved. The high-action identity in (13), including its common
   denominator, follows by an exact change of variables. The factor
   exp(-2 beta x)=N^(-8x) has the correct sign and scale.

7. The full physical dictionary is properly distinguished: fundamental
   clover/contact factors need not be center invariant. The extension
   to arbitrary G does not drop their transformed coefficients.

8. On the inherited negative neighborhood, the spatial action is bounded
   by (3/2)V(eta+4epsilon)^2 <3V/80000000. This lies below the center of
   the high-action tail. The lower contribution in (15) correctly uses
   the actual negative Pfaffian lower magnitude, original gauge action,
   all 4V Haar balls and the global comparator partition upper bound.
   Its tiny positive value does not disprove any useful uniform upper bound.

## Independent execution

Executed on the authorized RDC Mac, standard-library Python:

~~~sh
python3 -I -B n1/research/cliff40_20261126/11/shaoyang_pro_p05_signed_control/fu01_original_measure/verify_conditional_split.py
~~~

Exit 0, PASS. Captured reviewer output:
 /tmp/shaoyang-fu01-conditional-independent.json

Observed exact checks:

- N=4: 1,536 global and 768 single-slice spatial plaquette checks;
- N=6: 7,776 global and 3,888 single-slice spatial plaquette checks;
- N=432,486,864: 3,750 global and 1,875 slice checks each, explicitly
  restricted to parity and periodic-seam contexts;
- 27 exact central adjoint-invariance checks;
- 81 failures of the inappropriate odd-N=3 uniform-flip claim;
- exact inherited-patch placement, source-bound factors and N432 exponent.

The analytic argument supplies the universal geometry and physical-law
statement. These finite checks are not gauge samples, thermal integrations,
or evidence by numerical extrapolation.

## Resolved precision comment

The draft's final sentence called L_r a low-action source excess, although
L_r is defined under the cut law nu_0 and the action tail is under the
original nu_c. I requested that they be kept separate. The final reviewed
text now explicitly lists these two unpaid quantities and says that no
identification or comparison has been proved. I reread the final paragraph
and recomputed both reviewed hashes after this correction.

No other mathematical or scope objection remains. This review does not
approve changes to scoring, task ownership, shared files, publication
metadata or merge permissions.
