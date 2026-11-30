# A finite upper radius for an actual local commuting-source logarithm

Issue #143 / draft PR #208, parent W5 (Issue #119), C15. Human operator Renko6626, OpenAI ChatGPT Dot. Independent analytic derivation by proof_audit (AI); previous science head 42b6a249b3a3b2b3a58d07ca67a12e00f1f243f9. This is an obstruction to an unconditional arbitrary-radius interpretation of the complete-source coefficient norm, NOT a refutation of W5's conditional theorem or the exact activity identity.

Pins: lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory, 82be13a88f2fc0b8f30fa39f2201da0fc538b63f, n1/research/stage30_20261124/wilson/exact_blocking.md §§3–4 (original arbitrary ordered finite insertions, gauge-dependent rows), ward/current_and_ward.md §7; 8014eea95b68db9e201be6f1b2e8929e86e68a15, n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md eqs (2),(3),(4),(28),(29); PR208 cc9de6c00aef9ceda0131fc330165999f68d8f66, n1/research/cliff40_20261126/09/actual_finite_energy_gap.md §2. October kernel archive 3456e5e75cf8d4cd558955a5c7638fba2d68f464, YM/RG/Block.lean, YM/RG/Patch.lean, YM/Branch/Covariant.lean. Bare odd-ratio gap a901387556ac578738baa8c5e0c5360bcc865656, n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md.

## 1. Actual local spectator and actual positive law

Fix an allowed odd L, patch J, positive penalty p, β≥0, admitted |m|≤γ=2/[L³(L²−1)], actual tagged noise and bare positive Wilson–Majorana conditional law ν_V on all compact fine gauge fields, at an arbitrary fixed real coarse V. Set retained and odd original variables to zero. Choose a single elementary fine plaquette P with four distinct links and the bounded nonconstant smooth gauge-invariant commuting spectator

    O(U)=Re tr(U_P)/2 ∈ [-1,1].

Use one original commuting source z coupled as exp(z O) (or with a minus sign in the source action, which only replaces z by -z). This is an actual local gauge polynomial, with all its link endpoints included. It belongs to the general physical polynomial insertion interface, not an invented probability law or a change of the regulator. Its physical normalization is exactly as displayed. Under the same scalar normalizing law (zero source), the source output is

    G(z)=E_{ν_V}[exp(z O)],    G(0)=1.

Because O is bounded, G is entire and has |G(z)|≤exp(|z|). The complete numerator coefficient sum at ANY finite radius r is ≤exp(r); thus the obstruction below is specifically to the connected logarithm, not its unnormalized numerator.

## 2. Uniform local variance lower bound from actual finite energy

Choose one fine edge e of P and condition on all other fine links, summing the original finite tags. The actual finite-energy comparison in the pinned PR208 §2 applies to an arbitrary set of changed positive links. For A={e}, at most six Wilson faces and at most H=4(2J+15)^4 affected coarse pin bonds suffice (the previous length-L root path bound is conservative also for a single edge, by translating its first site collar). The actual independent site and bond tag sums are normalized before Haar; exterior unaffected factors are identical and all inside noise factors belong to [exp(-2βp),1]. The positive Pfaffian ratio costs at most (1+9/γ)^16 for a single changed link, including possible Q Gram variation. Thus the conditional normalized density of U_e relative to probability Haar is ≥

    A0=(1+9/γ)^(-16) exp[-2β(6+pH)] >0.

This is the SAME actual law at fixed V; it is not a product of posterior marginals or a replacement with Haar. For fixed exterior, the plaquette product is a left/right translate of U_e or U_e^-1, so it is probability Haar under that reference. Its trace-half is the first coordinate of the Haar unit quaternion on S³. Rotational invariance gives mean 0, second moment 1/4 (each of four coordinates has equal square expectation and their sum is 1). Therefore for any real c,

    E_{ν_V}[(O-c)² | exterior] ≥ A0 E_Haar[(O-c)²] ≥ A0/4.

Take c equal to the actual conditional mean, then use the law of total variance:

    v=Var_{ν_V}(O) ≥ A0/4 >0.

This lower bound is uniform in V and volume at the given geometry and β, including rough V. It can decay exponentially with β and does not prove a useful weak-coupling asymptotic variance.

## 3. An explicit finite zero radius

More generally a real bounded observable with |O|≤M and positive variance v has a complex zero of its generating function inside the closed disk |z|≤4M/v. Suppose G has no zero in |z|<R. On the simply connected disk define the unique analytic L(z)=log G(z), L(0)=0. For every 0<r<R, Re L≤Mr on the circle |z|=r by exponential type, and its angular mean is zero by the harmonic mean-value property. The n-th Taylor coefficient L_n, n≥1, satisfies

    L_n r^n=(1/π)∫_0^{2π} Re L(r e^{iθ}) e^{-inθ} dθ.

Subtracting the constant Mr inside the integral and using nonnegativity gives

    |L_n| r^n ≤ (1/π)∫(Mr−Re L) dθ = 2Mr.

For n=2, L''(0)=v, so v≤4M/r. Taking r arbitrarily close to R proves R≤4M/v. If no zero existed at distance ≤4M/v, compactness of that closed disk and isolated zeros would give a slightly larger zero-free disk, contradiction. This elementary Carathéodory coefficient argument avoids an appeal to a global factorization theorem.

There is simultaneously a universal lower zero-free strip: for |Im z|<π/(2M), Re G(z)=E[e^{Re z O} cos(Im z O)]>0. For a general range [a,b] center by (a+b)/2 (multiplying G by a zero-free exponential) to get |Im z|<π/(b−a). Thus the finite upper radius is not a zero-valued convergence radius. In particular the unit plaquette has no zero at any |z|<π/2.

For the actual plaquette source M=1 and v≥A0/4, hence some zero satisfies

    |z_*|≤16/A0.

If a prescribed source radius ρ_J exceeds |z_*| (in particular if ρ_J>16/A0), the exact formal connected logarithm at zero source cannot obey

    Σ_{n≥0} ρ_J^n |[z^n]log G| <∞.

Otherwise its series converges analytically on |z|<ρ_J, agrees with the local logarithm near zero, and its exponential equals the entire G on that disk by uniqueness. Exponentials have no zeros. This contradiction remains if the logarithm was initially defined as the complete formal coefficient log; no branch choice can fix it. A volume-uniform rooted connected log estimate would imply finite global coefficient norm at each finite volume, so the same obstruction applies.

## 4. A small-radius complete all-power result for a genuinely localized bounded source list

The preceding zero bound does not prohibit a complete all-power result at a sufficiently paid radius. For a fixed finite list of bounded even commuting gauge spectators O_i on the SAME actual law, with amplitude M_i and original radii ρ_i, set A=Σ_i ρ_i M_i. In the multivariate absolute coefficient algebra,

    ||G(J)−1||_ρ ≤ exp(A)−1.

Indeed each coefficient of E exp(Σ J_i O_i) is bounded by ∏ M_i^{n_i}/n_i!, using positivity of the same probability law. Consequently if A<log 2 the exact full logarithm (all degrees, not finite squarefree extraction) is absolutely convergent in that algebra and

    ||log G||_ρ ≤ −log(2−exp A).

This uses the ordinary geometric log expansion of a norm strictly below one; the analytic branch is fixed at G(0)=1. In particular for a single local plaquette at any V and finite volume, every original radius ρ<log 2 supplies this explicit full commuting coefficient bound, even deep rough. No pointwise smallness of the probability measure is required. For a fixed bounded localized insertion family one can keep the same global amplitude invoice uniformly in volume. This is NOT an extensive source norm or a spatially connected Hit estimate: a list with arbitrarily many translated independent marks generally makes A grow with volume even when every individual mark is small. The actual local connected cluster theorem is required to replace total amplitude by rooted activity budgets; any noncommuting/charged/odd baseline must still be treated by the earlier exact mixed source and interaction machinery. The statement uses only the commuting marginal at zero retained/odd sources.

## 5. Exact controls and scope

A deterministic constant spectator O=c is the essential negative control: G(z)=exp(cz), v=0, no complex zero, log linear at every radius. For a symmetric two-point bounded auxiliary probability O=±1, G(z)=cosh z, zeros at ±iπ/2, v=1 and the bound 4 is conservative. A mixture A0 times Haar plus an arbitrary exterior-dependent probability demonstrates the conditional variance lower estimate by the nonnegative variance minimization, not by independent posterior variables. These are mathematical controls; the actual SU2 variance was proved analytically above.

W5 defines the norm with the actual prescribed per-tag radii and makes its finite complete sum and geometric smallness explicit hypotheses. It does NOT state that every arbitrarily large radius is admitted. The source pins provide no universal numerical ρ_J, so this note does not show that a particular natural physical small radius fails, or that the chosen physical scale schedule fails. The upper bound 16/A0 can be exponentially large in β, and the theorem is only a bounded source-radius obstruction. It identifies why one cannot upgrade finite distinguished commuting-source extraction or even full numerator analyticity to unrestricted fixed-radius connected logarithm without an actual zero-free/smallness check. If one changes physical normalization O→cO the actual zeros rescale by 1/|c|; that is a different declared source and cannot be silently used to manufacture a failure at fixed prescription.

No conclusion about Issue #146 next-step contraction, regulator, criterion, or score. The exact projected source activity identity remains compatible with this result. No new global G guardrail is proposed: this is a source-radius technical restriction of the existing full-source admission.

Independent counterexample agent supplied a separate elementary Fourier argument, all-V finite-energy variance lower, zero-free strip, and the Lean reduction. Independent fresh_scope_audit re-read the actual finite-energy pin and W5 complete norm, checked actual six-face/Pf rank bound and normalized tag sum, harmonic coefficient constant and zero-free strip. PASS at stated scope. Same-family AI reviews, not external human refereeing.

Root exact replay: `python3 -I -B cliff40-09/verify_commuting_source_zero_radius.py`, exit 0, constant/cosh formal logs and 75 exact rational variance controls. `SourceZeroRadius.lean`: 5 declarations, genuine general Bochner deficit bound, weighted square and conditional variance lower, scalar variance/radius and physical radius inequality. Root additionally ran `python3 -I -B cliff40-09/verify_source_zero_radius.py`: 128 exact rational weighted variance checks, 256 exact discrete unit-phase checks, and 18 FLOATING residual controls of an explicit two-point zero formula (not physical posterior). Lean uses A0 parameter as LOG inverse oscillation, so written probability A0=exp(−A0Lean). The holomorphic log/harmonic Fourier identity and physical Haar density/geometry remain analytic proof, not a full Lean formalization.
