# Actual hard repair on the complete marked physical angle, all six sheets

This closes the missing H factor of E07_NATIVE_SIX_SHEETS_WHOLE_MARKED_ANGLE. The same actual nonflat fixed w is (644/725,0,0,333/725), i.e. Cayley parameter 9/37 along color3. It is the ninth indexed actual active port in the archived replay. The genuinely moved physical exterior e runs through **all** theta in [0,2π), color2, with q=w e because the other marked legs are fixed. Thus the physical marked word is exactly w on **every** angle at all six actual t0...t5 exteriors. Original Wilson and Wick covariances of e and q remain coupled; H can be applied afterwards only because this exact marked chart fixes w, not from a statistical factorization. No claim of full three-dimensional SU(2) Haar at e or integrating other held-fixed coordinates.

## Exact original H, not its retained n<=144 approximation

Writing u=acos(w0), t0=π/3 and f(t)=exp[8(cos t−1)] sin t, the true character coefficient of the original hard cut F is
    a_(m−1) = (2/π) ∫_(π/3)^π f(t) sin(m t) dt.
The actual hard repair is H(u)=Σ_m max(−a_(m−1),0) sin(m u)/sin u. The fixed w has cos u=644/725, sin u=333/725; the finite characters are evaluated by the exact rational U_l recurrence. For n=0..144 use the exact signed retained-bin interval archive, converting its normalized negative coefficients using the actual original exp(−8) I_1(8)/4 mass and n+1. No extrapolation of those finite signs.

In the true tail m>=146, integrate by parts 10 times. Boundary terms at π vanish (even derivatives of f vanish by oddness around π and odd derivatives multiply sin(mπ)); at t0 the coefficients are full ordered derivatives with factors cos(mπ/3) or sin(mπ/3). Differentiate the exact polynomial f=e^(8(cos−1))P(cos,sin) by P -> −sin d_cos P + cos d_sin P −8 sin P, and evaluate those derivatives at t0 with rational enclosures of sqrt(3), π and exp(−4). Full residual ∫|f^(10)| bounded using the absolute polynomial coefficient sum times exp(−4)π. Leading |f(t0) cos(m t0)| >=.007930904 and the combined remaining terms after removing 1/m are <.000716770 uniformly for m>=146. Hence no unknown tail sign: negative original bins are exactly the residues m mod6 = 2,3,4 on the entire tail.

Sum the explicit ten asymptotic terms through m=262144. For each residual class, summation by parts bounds the infinite Dirichlet tail by 2/|1−z^6| times the decreasing initial magnitude, where z=644/725+i333/725 and exact rational multiplication verifies |1−z^6|>1.9. Add the true original integrating-by-parts coefficient remainder in absolute summable form, and numerical unit recurrence rounding. In the final H value the respective radii are <2.64847e−7, 2.39219e−11 and 2.65101e−11. Since the spectral tail converges uniformly away from the phase resonances, the result is the continuous representative there of the true L² negative-frequency repair projection. All retained signs and tail normalization are independently machine checkable.

## Complete conditioned physical angles including H

H(w) is strictly positive in [0.0025779579586,0.0025784877533]. Replacing the actual common uncut marked Wilson factor exp[8(w0−1)] multiplies the raw angular numerator (not the positive denominator) by H/exp[8(w0−1)] in [0.0063015189031,0.0063028139247]. Thus with the original true uncut denominator, each complete marked angle corrected conditional ratio is:
* t0 [-7.88677e−14,−6.73635e−14]
* t1 [1.78065e−12,1.79298e−12]
* t2 [-9.47786e−12,−9.46352e−12]
* t3 [7.50078e−12,7.51471e−12]
* t4 [1.15302e−12,1.16564e−12]
* t5 [-2.35937e−12,−2.34696e−12].

The common physical homogeneous-Pf normalized six-sheet raw sum, all actual Wilson factors retained and using the true hard H, is strictly **[−1.37757e−22,−1.31051e−22]**. This is actual sign of the full angular subgroup at fixed nonflat surrounding variables, not the sign of the full original repaired AP integral. In particular the six backgrounds do not telescope even after this exact physical repair; unchanged-field insertion telescoping is a different identity.

Warning-strict CPU replay e07_marked_actual_H.py, receipt e07_marked_actual_H.{json,txt}. Local only, no production or Git.
