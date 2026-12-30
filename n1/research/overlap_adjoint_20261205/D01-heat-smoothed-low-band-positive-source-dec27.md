# Positive heat-filtered susceptibility and uniform physical-distance operator locality

27 December 2026 UTC. Research only, D01.2 held. Supersedes neither the original raw gauge-invariant current source nor its contact prescription. Uses the exact half-overlap spectral identity in D01-opposite-Weyl-low-band-mass-susceptibility-dec27.md and actual admitted exponentially local overlap (uniform gap of the underlying Wilson kernel). No new physical norm bound assumed established.

Let A=D*D, K=D^{-1}−1 on the invertible sector. For fixed physical cutoff tau>0 and lattice spacing a, set T=tau/a². The exact positive filtered inverse-square moment is

 M_tau(v)=E_0 ||K exp(−TA/2) v||².

One has K*K=A^{-1}−1. Hence the subtracted part K*K(1−exp(−TA)) is positive and its function of A extends continuously at A=0 (value T); the remainder is positive too. On 0<lambda≤a epsilon the remainder retains the ratio exp(−tau epsilon²) or larger. The argument of the arbitrary-sharp-band lemma therefore gives

 Var_[0,a epsilon](v,w) ≤ [a epsilon exp(tau epsilon²)/sqrt(1−a²epsilon²)] ||L||_∞ sqrt(M_tau(v) M_tau(w)).

The exact raw positive two-row mass derivative applied to the frozen heat-smoothed v gives a bound for b_N M_tau(v), if the actual frozen source is admitted. Alternatively a direct bound a M_tau(v)≤C would suffice for bare-energy physical low-window suppression. This differs from an arbitrary ultraviolet scalar counterterm.

## Physical-space operator localization of the filter

If A_xy has a uniform exponentially summable kernel on the admitted field class, take a real 1-Lipschitz bounded lattice function l(x), e.g. truncated distance to support Y. Put A_s=e^{s l} A e^{−s l}. Since A is selfadjoint, the Hermitian part of A_s−A has kernel [cosh(s(l(x)−l(y)))−1]A_xy; weighted Schur summation norms it by C s² for |s|≤s0 below the exponential-locality rate. Thus Re<u,A_s u> ≥−C s²||u||². Differentiating the squared norm of u(t)=exp(−t A_s)u(0) and using Gronwall gives ||exp(−TA_s)||≤exp(C T s²). With support distance d in lattice units, choose s=min(s0,d/(2 C T)), obtaining

 ||1_X exp(−TA)1_Y|| ≤ exp(−c min(d²/T,d)).

In physical distance r=a d this is exp(−c min(r²/tau,r/a)). The filter has a physical-distance tail rather than a blind polynomial length a^{-2}; it is not thereby an already-admitted raw marked insertion.

## Uniform analytic smooth *physical* gauge profiles, conditional on the uniform local resolvent

For smooth bounded fixed physical gauge-field profiles, vary each link by its prescribed complex analytic exponential with argument O(a z) at finite cutoff. On a fixed complex z disk inside the admissibility collar, the uniformly gapped Wilson functional calculus gives ||D(z)−D(0)||≤C a |z| and the same bound for the holomorphic adjoint D^sharp(z)−D(0)*, if all profile directions and local resolvent constants are fixed. With A(z)=D^sharp(z)D(z), write D(z)=D_0+E, D^sharp(z)=D_0*+F. Cross terms in Re<u,A(z)u> are bounded by C a|z| ||D_0u|| ||u|| plus C a²|z|²||u||². Young's inequality gives the lower bound −C' a²|z|² ||u||². Hence ||exp(−T A(z))||≤exp(C tau |z|²), uniform in cutoff. The same argument after conjugating D,D^sharp with e^{a sigma l} (locality bounds their changes by C a|sigma|) yields exp(C tau (|z|+|sigma|)²), with all complex parameters on fixed bounded disks. Because the finite-dimensional heat functional is holomorphic, Cauchy gives the corresponding bounded fixed-order smooth physical profile derivatives.

This argument does NOT bound arbitrary normalized microscopic gauge-coordinate derivatives, the full rooted path absolute/marked expansion or source transfer through all histories. It does not imply ultracontractivity/delocalization of low overlap modes; admissibility alone does not bound physical curvature potential or prohibit localized near-zero eigenmodes. The actual current row carries extra a^-2 per ordinary constituent, so the required bound a M_tau(v)≤C for the raw current remains genuinely open. A smooth physical-scale heat insertion supplies a possible precise new supplier: combine actual gauge-dependent source admissibility with its positive mass derivative, without subtracting the very low band. The direct spectral estimate E||E_[0,ar] f||²≤C a^4 r^alpha with alpha>1 (canonical f before a^-3/2 current row) would also suffice; earlier local moment bounds only provide roughly a² times subpower. No grade change.