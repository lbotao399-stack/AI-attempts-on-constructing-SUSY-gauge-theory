# Sharper same-physical-law conditional angular restoration for native 18-odd fifth cycle

This changes no geometry, old files, cubature contraction, source shape, or released coordinate. On the same product u1 in [-3/5,3/5], u2 in [-4/5,-5/13], all p2 relative directions and arbitrary common source direction, u3/u4 spectators, 56 other left odds held, the old .350592932579 conditional-angular cost becomes **.173569470018**, and the outward true mixed upper becomes **-.317826356930**. This is 50.5% savings in the named transfer, not closure of full left or full orbit. Keep the separately certified inner-angular, upstream-U scalar-shape, and fifth path angular costs unchanged in this replay.

## Actual-g bound

For the three original h6 first edges incident on the shared g after conditioning Vb,Vd,p2, use x in [0,64] in the native F(x). Under F's nonnegative power-series weights, F'/F = E[1/(4(n+2))]. The radius representation F(r²)=∫exp(rT), |T|≤1, yields 2E n≤r≤8, so Jensen gives F'/F≥1/24. The power series also gives F''/F'≤1/12. By the already-proved angular integration by parts,
    ∂g H0=(12+2v) E[F']-2g(1-v²) E[(1-τ²)F''] >= (59/6) E[F'].
Thus each h6 monopole has a log slope >=59/144 in g for every fixed v, even before integrating the remaining positive arm profile. The actual conditional g law G(g)U0(p2,g)B0(g,Vb)B0(g,Vd) times radial Haar stochastically dominates exp((16/5)g)F7(g)^3 times radial Haar: subtract 6/5 from the sum of the three log slopes, which remains positive. This comparison is still valid on the fifth-cycle geometry, because its new positive Lambda0 depends only on a,c, fixed under this same disintegration. Integrate decreasing suffix majorants of the old reliable per-bin angular error and intrinsic k-error in this sharper reference law. The 16,384 directed cells enclose the full support, including the square-root Haar at both endpoints. An absolute 1e-18 tail comfortably covers exp degree 48 at |argument|≤16/5 and guarded F at x≤64.

## Actual score span

At fixed p2,Vb,Vd the conditional log-k derivative is the sum of G_k/G, U0_k/U0 and the two B0_k/B0. Each latter ratio is a weighted convex average of the paired Bernstein coefficient ratios (strict positive denominator coefficients); the overlap tapes yield conservative outward ranges [24.91555,27.34841] and [24.66296,28.65943], relative to the original uncentered score. Checker uses actual tighter directed endpoints plus the analytic 1e-7 allowance. G_k/G=2g+3R(50+14g), R(x)=2E_x n, nondecreasing by dE n/d log x=Var(n). Exact tails at x=36,64 give the total oscillation <20.358675935650 rather than 148. Differentiating the conditional averaged defect gives the average intrinsic k-error plus its covariance with this score; the latter magnitude is bounded by span times average |d|, since the score deviation from its mean cannot exceed span. Result |d_eff| <.000041801670 and |(d_eff)_k| <.001000066877.

## Original signed same-law transfer

Let P be the positive monopole law and Q the same law reweighted by 1+d_eff. L=e/(1-e) for |d_eff|≤e, and D=∂k log(1+d_eff) bounded as in prior proof. For |f|≤F, |ΔE f|≤ F L by Cauchy in P. For |h|≤H, the exact relation is
    ΔCov(f,h)=Cov_P((f-E_P f)(h-E_P h),d_eff)/(1+E_P d_eff) - ΔE f ΔE h.
For a variable bounded in [-1,1], its central fourth moment is bounded by the same-mean endpoint Bernoulli by convexity: (1-a²)(1+3a²)≤4/3. Thus Cauchy bounds the square moment of the product by 4F²H²/3, and the absolute covariance difference by FH[(2/sqrt(3))L+L²]. With exact rational upper 1.154700539 above 2/sqrt(3), this replaces only the conservative 2L+L² terms in the original mixed budget. Keep A,A_k,U,U_k=(1,5,5,257/8), centered outer E=390, and the unchanged direct D covariances. This argument permits arbitrary correlation, does not drop the shared-g density derivative, and does not use orientation sign guesses.

## Replay

From the native replay root, using existing immutable cycle4/5 references:
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-cycle5-score/shift.cpp -o ifleft74-cycle5-score/shift
    ifleft74-cycle5-score/shift > ifleft74-cycle5-score/shift.csv
    python3 ifleft74-cycle5-score/check.py
See receipt.txt and the product parent hash printed by the checker. The large contraction did not rerun.
