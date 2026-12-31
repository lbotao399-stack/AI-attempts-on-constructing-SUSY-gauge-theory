# Actual doubled target global hidden stationary gap and real nonlinear compact-Haar pressure asymptotic

A new first-stage result for the literal doubled target A/P geometry on the actual weak-coarse-curvature class of U13-actual-doubled-target-covariant-hidden-Hessian-gap-and-weak-stationary-first-step-A-P-dec31.md. The entire real compact hidden gauge integral is compared to its own actual Gaussian stationary contribution with relative **log pressure** error o(coarse volume), uniformly in retained V, lattice size and sector. No local connected remainder, complex β / full selected fit, or TwistCompared claim.

## 1. Global exact quadratic energy gap around actual hidden minimum

Keep every true coarse V fixed with max||Ξ U^c−I||≤δ≤δ_* sufficiently small. Use the actual root-fixed tree and hidden 45 links per coarse site. Write C*=C*(V) for the real stationary map above, with true relative displacement from Cref bounded O(δ). Consequently each base twisted fine plaquette ξ_p U_p(C*) is within O(δ) of I, including grounded faces (whose Cref values were I). All hidden coordinates arbitrary compact SU(2) in the following global comparison; kept/tree links remain held. Put d_j=||C_j C*_j^−1−I||, D*=Σ_j d_j².

For each hidden edge j use its exact tree/comparison loop filling inside one tile or adjacent two-tile rectangular box. At both C and C* this relative holonomy C_j Cref_j(V)^−1 is a product of finitely many grounded plaquettes or inverses with their actual conjugating transports. Comparing the two products by unitary telescoping, each plaquette term difference is bounded by

  ||U_p(C)−U_p(C*)|| + 2 ||U_p(C*)−I||·||transport(C)−transport(C*)||.

To see the second term, conjugate U_p(C*)−I rather than U_p(C*) and subtract; the identity is transport-independent. Inverses have the same difference norm. Each transport path is a fixed finite actual word; its difference is ≤sum d_l of its actual hidden links (kept/tree unchanged). Grounded base plaquette deviation O(δ), bounded box multiplicities. Consequently

  d_j ≤ C Σ_{p∈true grounded local box} ||U_p(C)−U_p(C*)|| + Cδ Σ_{l∈true local box}d_l.

Square and sum all hidden j using fixed finite incidence; choose δ_* sufficiently small to absorb the δ² D* term, yielding

  D* ≤ C Σ_{p grounded} ||U_p(C)−U_p(C*)||_HS².

This comparison is global in C; it is not differentiating a norm inequality. Conversely sum of all fine plaquette difference-squares ≤C D* by direct four-link telescoping with bounded incidence. The central signs do not change difference norms.

Take principal real Lie displacement Y_j with C_j=exp(Y_j)C*_j, choosing any principal axis at −I. Fixed Euclidean Lie norm has ||Y_j||≤C d_j globally (principal angle≤π, chord=2 sin(angle/2)≥2 angle/π), and d_j≤C||Y_j||. Along t↦exp(tY_j) C*_j, all real links unitary over t∈[0,1]. Set W_p(t)=ξ_p U_p(C(t)), W_0=W_p(0). Exact square identity gives

  s(W_p(1))−s(W_0)=¼||W_p(1)−W_0||_HS²
       +½ ReTr[(W_0−I)†(W_p(1)−W_0)].

The sum of the linearized cross terms ½ ReTr[(W_0−I)† W'_p(0)] vanishes exactly by stationarity of C* in all real hidden tangent directions (the local relative X coordinates are invertible at the small stationary point). Subtract this linear term in each actual plaquette. Taylor integral remainder W_p(1)−W_0−W'_p(0)=∫_0^1 (1−t) W''_p(t) dt has norm≤C Σ_{j incident p}||Y_j||² because derivative of every true link exponential is bounded by its tangent and product involves at most four links, unitary along the curve. Since ||W_0−I||≤Cδ and each hidden link incidence fixed, the total cross remainder ≤Cδ Σ||Y||² in absolute value. Therefore choose δ_* smaller and obtain

  c Σ_j||Y_j||² ≤ S_f^ξ(V,C)−S_f^ξ(V,C*) ≤ C Σ_j||Y_j||²

on the entire compact hidden domain, both A/P, arbitrary coarse holonomies on the stated curvature class. Equivalently comparable to D*. This gives global uniqueness of the hidden group minimum and a true uniform gap against nonlinear large hidden fields. No independent physical gauge/Pfaffian gap inferred.

Define the exact principal-coordinate action difference E(Y)=S(V,exp(Y)C*)−S_*, S_*=S(V,C*), and write E=Σ_p F_p(Y), where F_p is actual plaquette action difference minus its own linear term at zero. Stationarity makes the full subtracted linear sum exactly zero. Each F_p reads only its true incident hidden variables and retained V. Near zero, F_p=Q_p(Y)+O(r Σ_{j incident p}|Y_j|²) when all its arguments have norm≤r. This is true third-order Taylor with uniform local third derivatives (unitary base, fixed finite plaquette support). Q_p=(1/2)Y^T H_p Y the actual second-derivative form, not assumed positive per face. Q=Σ Q_p=(1/2)Y^T H_*Y, with H_* actual hidden Hessian in left principal coordinates at C*, finite range and spectrum [c,C] by the global gap and local upper bound. If using the preceding small additive X chart at X*, H transforms by the exact Jacobian congruence at stationary point and Haar density transforms with it; use the present left coordinates consistently for the Gaussian scalar.

## 2. Exact conditional real integral and preliminary Gaussian-order pressure

M=N⁴, h=45M hidden SU(2) links, d=3h. Fix the actual conjugation-invariant nonnegative cutoff c with c(1)>0, normalized q=c/c(1). In this note quantitative rate assumes log q is C¹ with bounded derivative on a fixed sufficiently small protected positive ball (true for the actual fixed smooth old regulator if registered for this target); for merely continuous positive q use its local modulus of continuity in place of Cr below. Choose δ_* small so all stationary twisted fine plaquettes in a strictly smaller positive ball, and define q_*(V)=∏_{p fine} q(ξ_p U_p(C*))>0. Exact hidden gauge integral after common fine startup scalar removed is

  W_β^ξ(V)=exp(−β S_*) c_H^h ∫_{principal chart} exp(−β E(Y)) ∏_j J(Y_j) ∏_p q(ξ U_p(exp(Y)C*)) dY.

This is exactly the original conditional hidden measure from the tree Haar reindex, using Haar right translation to C*. Principal SU(2) exponential coordinates have Lebesgue density c_H J(Y) with J(0)=1, 0≤J≤1, J≥exp(−C|Y|²) on a fixed small ball (radial sin²θ/θ² and normalization with the original angle convention); the point −I is null. No Gaussian approximation yet. The physical/auxiliary fermion read remains solely V and is unchanged. The previous pressure method now with the improved global gap and q_* bounded above/below by exp(±CM) yields

  W_β(V)=exp(−β S_*) β^{−d/2} exp(O(M))

with two-sided constants uniform for β≥1. In particular exact conditional moment E_{β,V} exp[β E/2] = exp(−β S_*/2) W_{β/2}(V)/W_β(V) ≤exp(CM), for β≥2, so E E≤CM/β and E D*≤CM/β independent of δ (not just O(S_c+M/β)). This is a positive hidden conditional law even when the outer fermion read is signed. We next identify its Gaussian coefficient to relative log error o(M), rather than the mere O(M) envelope.

## 3. Uniform global actual nonlinear pressure: upper estimate by one large-field decomposition

Let r=β^−1/8 and integer L=ceil(β^1/16). For β sufficiently large these obey r≪1, L≫1, L⁴≪βr². In each actual principal configuration let B={hidden j: ||Y_j||>r}. The full hidden interaction graph joins any two true hidden variables in a common fine plaquette; its balls have polynomial growth≤C(1+L)^4 uniformly torus size by true bounded-range tile geometry and finite 45 variables per tile. Define θ_j=(π/2) min(1,max(0,dist(j,B)−1)/L), χ_A=cos θ, χ_F=sin θ. When B empty set χ_A=0,χ_F=1. Any p touching B has θ=0 on all its incident variables, so χ_A=1,χ_F=0 there. Let A={j:χ_A(j)>0}, F its complement; |A|≤C(L+2)^4 |B|. These are deterministic given the exact bad set B, no adaptive integration denominator. For a general configuration in this B-region, let Y^A=χ_A Y and Y^F=χ_F Y. They remain in the principal chart and Y^F is uniformly small ≤r.

For a plaquette touching B, F_p(Y)=F_p(Y^A)+F_p(Y^F) exactly (Y^F=0 on that p). For other p all incident values≤r, use its stated actual third-order Taylor for each of the three vectors. The quadratic difference is

  Q_p(Y)−Q_p(Y^A)−Q_p(Y^F)
  =½ Σ_{i,j incident p} H_{p,ij}[Y_i,Y_j] [1−cos(θ_i−θ_j)],

where H_{p,ij}[Y_i,Y_j] denotes the actual bilinear Hessian contribution. The bracket≤C L^−2 since adjacent graph coordinates have θ difference≤C/L; all actual local Hessian entries bounded. Summing with bounded incidence and true Taylor remainders yields

  E(Y)≥E(Y^A)+E(Y^F)−C(r+L^−2)Σ_j||Y_j||².

No Taylor expansion at a large p used, and the local linear terms already removed by exact stationarity. Apply global gap to Y^A and small-field Taylor to Y^F, using χ_A²+χ_F²=1 and H_* gap to absorb the error. For some c>0 and λ=1−C(r+L^−2)>0,

  E(Y)≥ c Σ||χ_A Y||² + λ Q(χ_F Y).

On a fixed B integrate this upper majorant of exp(−β E). Actual J≤1. For every p not touching B, q/q_{*,p}≤exp(Cr) because actual W_p perturbed by ≤Cr from its stationary base in protected positive ball; for p touching B use the fixed global q upper and fixed positive base to give q/q_*≤C. There are ≤6|B| such true plaquettes. Thus the full ratio of q products ≤exp(C r M+C|B|), no independent physical measure or per-chart sign divide.

On F, χ_F=1, and on A the value χ_F Y_A is held in Gaussian integration. Drop restrictions on Y_F and integrate the actual block Q of H_* over all R^{3|F|}. Gaussian completion is exact, giving the factor (2π/(βλ))^{3|F|/2}(det H_{FF})^−1/2 times exp(−βλ/2 (χ_FY_A)^T S_A(χ_FY_A)), where S_A is the Schur complement (if F empty use H_*). Since H_* spectrum in [c,C], S_A in [c,C] by minimizing the full quadratic over Y_F and testing Y_F=0. Combine this term with c Σ||χ_A Y_A||² to leave ≥c' Σ_{A}||Y_A||² in the exponent, because χ_A²+χ_F²=1. Split half this penalty to obtain exp(−c'' β r² |B|) (B⊂A) and integrate all Y_A over R^{3|A|} with the other half. This contributes (C/β)^{3|A|/2}. The determinant identity det H_*=det H_FF det S_A and uniform bounds on S_A compare the resulting prefactor to the actual full Gaussian

  G_β(V)=(2π/β)^{d/2}(det H_*)^−1/2

by at most exp(C(r+L^−2)M+C|A|): all β powers cancel, λ factor over F costs exp(C(1−λ)M), and determinant/constant ratio over A costs exp(C|A|), not β-dependent polynomial per defect. This applies also A empty or whole domain. Hence normalized by exp(−β S_*) c_H^h q_* G_β, the contribution for this B is ≤exp(C(r+L^−2)M) exp[(C (L+2)^4−c''β r²)|B|].

Now sum over all exact bad sets B of the true hidden link roster (every configuration belongs to one). No loss from atlas/centers: the B-subsets are counted once by the direct finite binomial product. The positive sum is ≤exp(C(r+L^−2)M)(1+exp(C(L+2)^4−c''βr²))^h. With chosen exponents, L⁴=O(β^1/4), β r²=β^3/4, so its extra log is O(M exp(−c β^3/4)). Thus uniform upper log pressure O(M β^−1/8).

## 4. Uniform lower estimate: no volume union on Gaussian cap

On the exact all-small field region ||Y_j||≤r, local Taylor gives E(Y)≤(1+Cr)Q(Y) by uniform H_* lower bound. Actual product J≥exp(−C r² h), full q/q_*≥exp(−Cr M) in protected stationary ball. Thus lower integral ≥exp(−C r M) times full Gaussian with coefficient β(1+Cr), restricted to this all-small region. Its full normalizer is G_β·(1+Cr)^−d/2≥exp(−Cr M)G_β.

The normalized Gaussian restricted probability is bounded below without a volume union: write Y=[β(1+Cr)]^−1/2 H_*^−1/2 Z where Z has independent standard real normal coordinates. H_* is actual real finite-range matrix in hidden coordinate indices even though evaluated at the possibly nonlocal stationary map (plaquette derivative indices are local); positive spectrum [c,C] uniformly. Its inverse square root has uniform row absolute sum by binomial expansion in I−H_*/M0, grouped k powers have entries ≤C q^k and finite endpoint distance O(k), number O(k^4) at each row (here need only matrix row norm, not full connected read support). Thus ||H_*^-1/2||∞→∞≤K uniformly. If every scalar Z coordinate satisfies |Z_i|≤c r√β for suitably small fixed c accounting for 3 coordinates per link, then every ||Y_j||≤r. The independent normal probability of this event is ≥(1−C exp(−c' βr²))^d≥exp(−C M exp(−c' βr²)) at large β. This is an exact lower product probability, not a union bound requiring M small. Combine lower cutoff, Jacobian and Gaussian factors to get uniform lower log pressure ≥−Cr M.

The final actual real integral result, for β→∞ uniformly over all named weak coarse V and both ξ, is

  log W_β^ξ(V) = −β S_f^ξ(V,C*) + h log c_H
        + Σ_{p fine} log q(ξ_p U_p(C*))
        + (d/2) log(2π/β) − (1/2) log det H_*
        + O(M β^−1/8),   d=135 M.

For a merely continuous fixed q positive around the stationary base, replace β^−1/8 by β^−1/8+ω(Cβ^−1/8) with its uniform log modulus there. Actual fixed smooth regulator has the displayed power. This uses the exact full real compact conditional hidden integral, not an auxiliary Gaussian equality. The scalar leading Gaussian Hessian and stationary action are the real local rooted sources previously constructed, including their true target-specific normalization. The error is only a uniform scalar log pressure estimate per coarse site. Physical M diverges in the target limit; exp(O(M β^−1/8)) is not a scalar-normalized convergence claim. The proof gives a global weighted tail for a positive fraction of large hidden cells by inserting a counting factor in the same B-sum, but its denominator has the extensive pressure slack; no localized rare flag estimate or analytic complex remainder follows. To propagate actual Local/Components and fit, the same nonlinear remainder must be resolved into connected local coefficients with actual marked bounds and complete rare/rough chart handling. Coarse V weak occurrence under signed or physical outer law still separate. No U1 score or native replay.


B7 independent FINAL NARROW ACCEPT §§1–4: exact global stationary subtraction, loop comparison, good-face-only IMS, actual Gaussian Schur determinant and large-set product sum, conditional q/J and independent-normal lower bound. Full real uniform per-volume log pressure error as stated; no local/complex fit or normalized TV.
