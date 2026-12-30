# Old fixed-ratio trace identity on the selected common physical hierarchy

Independent OpenAI Dot /root/944_ward_math, 27 December 2026 UTC. Source-scope proof, no grade. This note establishes the old-to-common transport of the trace-density identity along the exact selected family, not the remaining short-distance absolute bare-density benchmark.

## 1. Same target, cutoffs, denominator and selected periods

Exact repo source at b395e2c4c8bf5730de613af2549a4cb3ec85e109 unless stated: overlap_schedule_common_dec26.md c07cdcd69795530093b3566ba10ce8640ca61923 (1)–(4); overlap_schedule_older_fields_dec26.md 9619a59c52f07cfea9d24405b46bfa1a675e0575 §1, Thm2; overlap_division_target_dec24.md 6936a3f4221a396b3ca9ba879d862c113940fb99 §§1–2; overlap_antiperiodic_hierarchy_dec25.md d952bce1348f10fc89a440d6ccea41c82a26e0b8 §3; overlap_trace_action_dec26.md 284a9a4bed0cebab61dec2d7a4937ac08386d964 §§1,6.

Common(1) retains the EXACT same original fixed-ratio trajectory bare spacing and bare inverse coupling at every selected cutoff and period, with the original x_* as physical fit. The newer schedule is auxiliary, with its own terminal spacing and fitted coordinates, not an independent tuning. Older fields §1 explicitly identifies the one microscopic functional ω_{d,N}; ω_1 (old fixed L) and ω_2 (common schedule) are iterated N→∞ then d→∞ limits along one subsequence.

Target §1 chooses a common subsequence of depths and nonnegative analytic limits D_i on each fixed period. Target §2 selects t outside countably many zeros so D_i(t)>0 at EVERY fixed i, then chooses periods with bounded deficit by Fatou. In First boxes §1 parameter δ=R_x t with R_x=x/[8(1+log x)^30]=r_0/8, t∈(0,1/8), hence the chosen δ lies strictly in #880's |δ|<r_0/8 disk. Hierarchy §3 applies this same selection for all-axis AP spin. The subsequence transfer to Common does not change δ or the limit D_i(t), since the same original cutoff family is simply further restricted. Consequently the fixed-box condition D(δ^0)>0 of Trace action §1 holds on every retained original fixed period for the chosen δ. One need not choose a second generic reference coupling or redefine the physical branch.

Trace(30),(34) therefore give, at each fixed retained d, for all separated f,g
   lim_{N→∞} ω_{d,N}^c(P_N(f);P_N(g))
       = (π^4/9) ω_{1,d}(θ_d(f) θ_d(g)),            (1)
where P_N is the microscopic action density without coupling factor in Trace(1), and θ_d is the mean-zero normalized stress trace of that fixed box. The proof's constants can depend on d; (1) is an equality at each fixed d, not a uniform estimate. A further cutoff subsequence used in the proof leaves the given product limits unchanged; its coefficient x_N/β_N' has the unique limit −π²/3 by Trace §6.

## 2. Passage of the stress trace Gram without any general V4 fit inversion

Exact source pins: overlap_supercharge_algebra_dec25.md 5d6e73239bb2937d3225e85794f27910c7446791 Theorem2 (17)–(19); overlap_physical_current_line_dec26.md 033ce6d20691f5d7dcf0cb69eda3142b63755f15 §§3–4 (4)–(7); overlap_physical_current_normalization_dec26.md fde0603d4a872a79d59330396ea202445539385f §2–3 (3)–(6); overlap_current_comparison_matching_dec26.md 9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1 (7).

At each fixed box Trace §1's table gives Algebra Thm2 on the same fields, including normalized θ_d. Put T_{μ;αdotα,d}=bar q_{dotα,d}J_{μα,d}, T̃=q_{α,d}bar J_{μdotα,d}, and use the constant inverse of t^ν_{αdotα} to resolve T_{μν,d},T̃. By Algebra(17),
   θ_d = (tr T_d + tr T̃_d)/(2 a_d),                (2)
because the opposite C¹ terms cancel and C³ has zero trace. This identity does not involve choosing R_d or estimating its coefficient. The old normalization a_d is the mixed flux derivative coefficient of the *same* chosen current. It is positive in each fixed box by Trace §1 and Charges Thm1(a). The current choice may be taken to be the one from the exact conserved line selected along the same retained periods, as in Line(7). If the current is initially transported with the target normalization a∞^-1/2, its fixed-period scale need not already be one; Normalization §3 proves actual c_d→1. Equivalently the old a_d converges to a∞>0 by reading its fixed bilinear test, since the denominator tends to a nonzero value and all fixed separated current and bilinear correlations converge (Line(4) and Normalization(6)). No assumption about a kinetic mass parameter enters.

Equation (2) is a linear combination of TWO-current flux products on separated supports: for a test f choose a smooth cutoff F=1 near its support, with derivative supported away from it. Definition of bar q J in the old Action/Algebra gives the separated expectation of bar J(∂F) J(f) beside every distant spectator, using the charge/spin contraction specified by t inverse. The other order is analogous. For two fixed positive-distance profiles f,g choose disjoint cutoff hulls around their supports; all four current supports then have positive separation. Inserting first (2) against the two-current representation of the other θ and then replacing that second field proves that connected θ_d Gram is a finite linear combination of separated four-current expectations and corresponding disconnected two-current products, divided by (2a_d)^2. Signs are the original flux signs in each local order, no swap of unrelated spectator required. Means can be subtracted in each finite-box product; all are bounded fixed-profile low-field moments. The same representation is valid in the old four-space limit by Algebra Thm2. Hence
  lim_{d→∞} ω_{1,d}(θ_d(f) θ_d(g))
       = ω_1(θ(f) θ(g)).                             (3)
This proof neither inverts a singular V4 Gram matrix nor presupposes convergence of redundant coordinates of θ_d or uniform fixed-box constants. It uses the actual low-field current convergence and known normalization on the same selected family.

Older fields Thm2 gives r on all fields through dim9/2 preserving centered separated products; alternatively Matching(7) alone transports the four-current representation. Normalizing J^ph=a∞^-1/2 UJ and reflected phase as Line(5) gives the same trace field in the common hierarchy with coefficient one in the mixed normalized charges, because the common U image preserves the separated products and physical Ward normalization. Equation (3) therefore is also the common trace Gram with r(θ), not an independently matched composite product.

## 3. Consequence and limitation

For each fixed q and fixed separated compact physical-scale profiles f^{(q)},g^{(q)}, equations (1)–(3) give
  lim_{d→∞} lim_{N→∞} ω_{d,N}^c(P_N(f^{(q)});P_N(g^{(q)}))
       = (π^4/9) ω_2(r(θ)(f^{(q)}) r(θ)(g^{(q)})).
The order is cutoff, then selected period, then any q→∞. No exchange with q is claimed by the comparison itself. A NEW short-distance bare-density estimate must be uniform in retained d or give the correct ordered limit, and must respect the common physical family. It is enough to prove it using the older FIXED-ratio integration, because Common identifies the exact bare measures and the above trace equality transports the result. Thus the growing common ratios do not themselves obstruct absolute leading normalization.

This removes an ambiguity in earlier notes about the fixed-box trace identity not transferring to four-space: a direct uniform-in-d proof of Trace(30) is not needed for the separated trace Gram, given the exact common target and the low-current flux representation above. It does NOT prove absolute r_J rbar_J b=3/(16π^4) without the outstanding localized tangent/two-source Gram estimate. No beyond-one-loop correction or grading change is asserted.
