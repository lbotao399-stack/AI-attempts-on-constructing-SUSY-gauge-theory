# Exact center-orbit Ward integration, and a true equal-action cancellation example
Physical setting: #160 b8a7149566fab1068bc71aeb92610c329c9df02f pinned mixed original N36 full χ field, AP time, t=12, θ=0, fixed bare β_W, bare diagnostic |m|≤1/20155392. No sampling, GPU or Git. This is not an interacting full-ensemble sign or physical terminal β0 assertion.

## Algebraic target and a real center group
Native S0 electric part is −T0 by γ0γiγ0=−γi. Therefore in raw or normalized first moments, set R_i=s_i+tau_i, the original magnetic S0-divergence contraction with full χ. The numerator is P=R2*tau1−R1*tau2. The finite Ward identity retains Wilson/force/current-product/source terms; it does not set this magnetic contrast or its sign. For charge-normalized raw gauge weight w(U), unnormalized P is exactly
```
1/2 ∫dU dV w(U)w(V)[ R2(U)tau1(V)−R1(U)tau2(V)
                     +R2(V)tau1(U)−R1(V)tau2(U) ].
```
At a Pfaffian zero read each w·mark as the native undivided minor, never as a physical inverse. The double integral cannot in general be reduced to averaging per-field determinants.

For σ∈{±1}^36, multiply positive direction-2 bonds with odd x1 at time t by σ_t. This is a free finite group action on links, preserves normalized product Haar, and acts trivially on every adjoint link. Thus the full original D_W, Pf (including sign), and exact cofactor matrices are unchanged for ANY background. Every positively oriented 12 plaquette acquires σ_t; every 02 plaquette at odd x1 acquires σ_tσ_(t+1); all others acquire +1. Hence the actual θ=0 Wilson orbit law has exactly
```
S_g(σU)=K(U)−Σ_t H_t(U)σ_t−Σ_t J_t(U)σ_tσ_(t+1),
H_t=Σ_{x spatial} (Re Tr₂ P12(t,x))/2,
J_t=Σ_{x spatial; x1 odd} (Re Tr₂ P02(t,x))/2 .
```
Product-Haar invariance gives exact integration by averaging all the σ at each representative. Orbit gauge factor is a strictly positive one-dimensional periodic 2-state transfer trace with matrices T_t(s,s')=exp β_W[H_t s+J_t ss']; the residual outer measure still has the original signed Pf. Each local clover vector is a finite linear combination of ≤degree-two spin monomials (the same original four leaves with their actual signs). Each full unnormalized marked contraction is a linear combination of ≤degree-four monomials because the Majorana cofactor is independent of σ. Its exact orbit numerator uses insertions diag(+1,−1) at the monomial's sites in that 2×2 matrix product. The time support for the designated six marks is inherited from source t0 and sink t−1,t,t+1. Cost per distinct moment O(N) after gathering actual clover coefficients and base gauge/cofactor; no claim about obtaining those expensive coefficients or about the outer sign problem. The checker verified the trace insertion identity against exact enumeration on an auxiliary inhomogeneous 5-spin law separately from the physical fixture.

## Genuine finite native orbit: one cancellation and one signed answer
At the actual mixed field U2=r^x1, r=−iσ3 and r has period 4 compatible with N=36. The orbit gives F12^3(t)=2σ_t exactly, leaves E=F01^3(t0,11,12)=4/5 and E(t13)=−4/5 unchanged, and has no new F02: all its altered 02 plaquettes are central ±I. The action is S_g(original)+36^3 times the number of σ domain walls. Original Pf is constant and positive across the bare mass bracket even on all these backgrounds because the changes only multiply links by center and preserve D_W. The rule is not a generic probability-preserving sign-flip symmetry of original weighted links: H_t and J_t are generally nonzero.
 
Patterns with negative sites {11,13} and {21,23} both have four walls and identical Pf and gauge action; they are distinct legitimate native fields. Their c_i and tau_i (hence D) are identical because σ0σ12=+1. Their magnetic projected s+tau are exactly opposite. At m−, P is respectively −5.08052697e−7 and +5.08052697e−7; reciprocal signs at m+, identical D<0. Their equal-weight first-moment mixture has P=0 exactly, D unchanged. This is a native example that even equal-cell-cost/equal-Pf criteria do not establish a noncancellation property for selected marks.

Now integrate all 2^36 patterns with their actual restricted weight. Set u=exp(−β_W·46656) (single-wall fugacity), r_c=(1−u)/(1+u), C_d=(r_c^d+r_c^(36−d))/(1+r_c^36)=E[σ0σd]. For β_W≥4, u≤1/1000. It follows 0<C13≤C11, C12≥r_c^12≥1−24/1001. Let y0(t),y1(t) denote the native neutral AP kernel in b08_mixed; y1>49/100 throughout the bare bracket. The exact orbit means are the same c,tau,s formulas with magnetic factors at t12,11,13 multiplied by C12,C11,C13 respectively. In particular c2=4(M²C12−E²)y1(12)>0; c1*tau2≤0; uniform D≤−448281792/55859375<−8. To see the P sign, set X_j=y0(j)[y1(13)+y1(11)]+y1(j)[y0(13)+y0(11)]. Then
```
P_orbit = 4 M² E² [C13 X13−C11 X11]
        = C13 P_center + 4 M² E² (C13−C11) X11 .
```
X11 has sign(m). P_center has opposite sign(m) by its exact factorization, so the correction cannot erase it. Hence this *actual orbit-integrated restricted law* has the strict original ±endpoint signs and D-safe entire diagnostic bracket, with endpoint |P|≥C13|P_center| (and P=0 at m=0). Exact rational test at u=1/1000 is a conservative boundary formula check, not a declaration that this equals the physical u at β_W=4. The analytic inequalities apply to the actual physical u.

## Outer problem still unresolved
For arbitrary representatives H_t, J_t need not share signs, and native contractions need not separate into E/M times the one-dimensional free propagator. The center spin average is nevertheless exact for all representatives and can remove this finite orbit analytically before a bounded true signed outer calculation. The remaining target is a uniform or integrable signed bound on the orbit-averaged magnetic–electric cross contrast between distinct representatives, with the two outer Pf signs and true full source minors; no raw-sign cone covering that support follows here. A center sign flip on only chosen slices can reverse P on real configurations even with identical weight to another chosen field, identifying a failure mode for an unsigned complement approach rather than a global cancellation theorem.
 
Replay: `python3 -W error -B check.py > ising.json`; exact rationals CPU <1s. Pins includes the exact native prior checkout package.
