# Actual 4^4 dense determinant bridge at mass 0.4 (diagnostic)
No continuum, stationary uncertainty, Ward-normalized coefficient, or score claim.
Source: existing distributed-toron archives at m=.8, all axes AP, periodic gauge, SU(2) adjoint, beta=6, same augmented collar. Two initial states are the last states of seeds 361,913, with independent new seeds 36104,91304. Three 1000-step gauge-only blocks each, toron probability .01, signed full angle range [-.5,.5], same reversible mixture as existing script. Dense determinant target rather than a pseudofermion approximation. Initial states not stationary. Actual floating operations not interval-certified.

For H Hermitian, P=1_(H>0), S=2P-I and Gamma=diag(+,+,-,-), D=(I+Gamma S)/2. Then D†D=(2I+Gamma S+S Gamma)/4, block diagonal with positive-chirality block P_++ and negative-chirality block I-P_--. D_m=m+(1-m)D satisfies D_m†D_m=m²+(1-m²)A. Under the pinned positive Majorana Pf orientation, log Pf(C D_m) = (1/4) sum log(m²+(1-m²)lambda(A)). Thus a fixed power of reversible gauge-only proposal K_g needs only outer determinant MH acceptance min(1, exp(logPf_new-logPf_old)), which targets G Pf_m in exact arithmetic. Diagonalize H, construct the positive projector's two blocks, diagonalize those blocks; spectra permit simultaneous evaluation at masses .8,.6,.4,.2,0. No stochastic determinant approximation. Finite float eigenvalues within [0,1] up to roundoff; implementation clips them after numerical range assertion. This is not a numerical interval proof. Archive exact seeds and each repeated state, including initial, rather than counting rejected proposals as actual transitions.

## Terminal source estimator (exact finite measure, singular-safe)
Let h be a gauge-only observable or an ordered even Grassmann word of row forms R_i lambda, under the convention of the earlier pilot; write its unnormalized source-ordered polynomial N_h(U) (includes actual centered contractions). For any positive m, define P_m=Pf(C D_m)>0. If the exact finite Gibbs law is mu_m=G P_m / Z_m, then
  E_m[N_h/P_m] = I_0(h)/Z_m,
  E_m[P_0/P_m] = Z_0/Z_m.
Their ratio is the massless normalized expectation when Z_0>0. The individual expectation identities are unbiased; ratio of finite sample averages is generally biased, and chain correlations matter.

For k even bare ordered rows the signed polynomial is (-1)^(k(k-1)/2) Pf([[A_skew,R^T],[-R,0]]) where A_skew=C D; this sign is fixed by the existing direct bordered Pf tests. For centered rows, sum over every partition into some contact pairs R_i C^-1 R_j^T and remaining raw insertion rows, with Grassmann shuffle signs; the empty remainder is Pf(A_skew). This polynomial is defined even when D is singular. For genuine kernel V0 dimension d>k, all terms vanish analytically. For d<=k, low/exterior and high/Pf factorization must retain each allocation and original det basis orientation; in particular cannot multiply an inverse diverging at a kernel by zero Pf. On nonsingular archived states, equivalent normalized raw centered propagator is -(D^-1-I)C^-1 and h can be evaluated by solving D, then multiplying weight P0/Pm. On high singular windows, use exact positive determinant-ratio product or previous unbiased conditional stochastic estimator; exact low-mode exterior polynomial must be retained rather than a regulated inverse.

The implemented readers.py evaluates the existing *bare* K–S eight-component row pair using one sparse CG solve of A x = D† C^-1 r^T and skew reflection. D and A via sign polynomial degree400 on the previous pinned [0.5,169] H² interval; r is the same highest K row, S the bare supercurrent rows. Record actual D residual, RHS and reader norms; this checks solver accuracy numerically, not physical Ward matching. It does not implement singular exterior polynomial for general random backgrounds; when min lambda(A)<1e-6 it skips rather than fabricating a result. Matching and extrapolation of physical coefficient kappa remains outside these files.

## Executed diagnostics
Commands:
    python -B ladder.py --seed 36104 --blocks 3 --input ../pilot_bridge_4444_distributed_m08_seed361.npz >run361.jsonl
    python -B ladder.py --seed 91304 --blocks 3 --input ../pilot_bridge_4444_distributed_m08_seed913.npz >run913.jsonl
Two .4 chains both completed 3/3 accepted full MH blocks, with 2/33 and 4/27 gauge-only provisional collective accepts. Total 6000 gauge-only moves; runtime 125 s and 210 s (concurrent load). Observed A_min≥.13886081, H gap≥1.017547, index zero in all retained states. Script's initial index field was twice convention index; all zero, output unchanged; fixed in retained source. Raw spectral weight overlap diagnostics include initial state (neither burn-in nor independent sampling):

| seed | adjoint holonomy spans | log Pf0/Pf.4 range | raw weight ESS/4 |
|--|--|--|--|
|36104|.040263,2.00e-6,.060832,1.89e-5|[-13.2820217,-13.2660954]|3.999808|
|91304|.070749,.042194,.003977,.015525|[-14.2365893,-14.2047310]|3.999430|

Pooled descriptive ESS=6.714/8; starts in different nonmixing regions. Relative factor ≈2.5 between massless weights of the two neighborhoods, despite similarly drifting plaquettes near .999998. This makes clear that high ESS on an immobile chain or high block acceptance does not demonstrate satisfactory gauge mixing. The spectra also permit exact conditional Gaussian relative variance predictions (formula from earlier memo) on these actual configurations, not a Monte Carlo estimate:

| (target, bridge) | across all recorded spectra |
|---|---|
| (.6,.8) | .4547–.55345 |
| (.4,.6) | .27855–.41763 |
| (.2,.4) | .11417–.23747 |
| (0,.2) | .01362–.03935 |
| (0,.4) | .21670–.51294 |

This is promising for terminal mass .2 high-side conditional noise in these nonsingular windows; not a uniform bound on gauge support or near zero modes. Tiny A values invalidate naive determinant-only insertion division. Only .4 native chains ran at this stage, not independently equilibrated ensembles at all five evaluated masses. Small-lattice independent reader comparison against previous dense actual 2³×6 archived fixture yielded abs1.0207e-22 on maximum reader1.60165e-10, CG info0, D residual8.15e-18; 2^4 diagnostic abs4.16e-29. This tests reader algebra against independent dense prior implementation, not exact interval rounding.

## Actual second rung m=.2
    python -B ladder.py --seed 36102 --blocks 1 --steps 1000 --mass .2 --toron-step .1 --input ladder_36104.npz >run361m02.jsonl
Started at last state of seed36104, with narrower signed angle fixed before run. Accepted 1/1 outer MH and 4/8 collective proposals at gauge-only stage. Adjoint holonomy changed third .978346→.988424, fourth .967782→.961941; first two nearly stationary. Minimum observed A=.500734, H gap1.32317; log Pf0/Pf.2 −3.393328→−3.393119. Again, no equilibrium inference, and comparison with .4 proposal counts confounds angle range and state neighborhood. Complete archived trajectories are actual finite volume, but deliberately short probes.

The sparse bare K–S empirical vectors vary markedly across initial neighborhoods. For seed36104 the 4-state descriptive reweighted first component is -8.0681e-8+6.0387e-8 i; seed91304 first three states yield +5.9530e-8−3.6149e-8 i. The signs and magnitude are not a physical signal; the two short nonmixing chains are entirely insufficient to determine a stationary bare, let alone normalized, coefficient. They expose the necessity of decorrelating slow gauge coordinates and full physical source normalization. All reader files retain respective block numbers and direct residuals.
