# Actual projected author nonlinear noise versus exact quadratic-matched old single-link law

Companion to the exact projected-density source T12-actual-author-projected-hard-link-noise-exact-potential-no-retuning.md (ba701e14…). Same physical original fixed tag, same whole retained-link pushforward and same Haar measure. This is a genuine one-link local comparative price, not a full original old RG law equality. No universal β-dependent effective κ may give exact equality, but matching the quadratic derivative gives an explicit weak-field correction.

## 1. Exact one-link normalization and moment bounds

Write x=t(z)=ReTr(z)/2, s=1−x∈[0,2]. Uniform probability on S³ induces Haar scalar density p(s)=C sqrt{s(2−s)} ds. Therefore Z(r)=e^r ∫_0^2 e^{-rs} p(s)ds. For r≥1, positive constants independent of r give
  c0 r^{-3/2} ≤ e^{-r}Z(r) ≤ C0 r^{-3/2},
  ⟨s^k⟩_r ≤ C_k r^{-k} (fixed integer k≥1).
The lower bound integrates 0≤s≤1/r where sqrt(2−s)≥1 and exp(−rs)≥exp(−1); upper and kth numerator integrate s^{k+1/2}exp(−rs) on [0,∞). This derives all required constants directly from actual scalar law. In particular a(r)=(log Z)'(r)=1−⟨s⟩_r, 0<a(r)<1, a'(r)=Var_r(s)≤C_2/r². For r≥1 a(r)≥a(1)>0 by nonnegative variance. No Bessel asymptotic or complex continuation needed.

## 2. Exact quadratic matching and local signed potential difference

For c=βκ≥1 define r(x)=c sqrt(2+2x), F_c(x)=log Z(r(x)), V_c(s)=F_c(1)−F_c(1−s). Exact normalized projected density is h_c(z)= e^{-V_c(s(z))}/I_V, I_V=∫e^{-V_c(s)} dHaar; equivalently I_V=Z(c)^2/Z(2c). Define a genuinely new comparison parameter d(c)= F_c'(1) = (c/2)a(2c), and single-link potential W_c(s)=d(c)s; associated old-form normalized density k_c=e^{-W_c}/I_W, I_W=e^{-d}Z(d). This is not an assertion that d(c)=β times a fixed physical κ; it is the uniquely local quadratic-matched comparison at one given c. The correction P_c(s)=V_c(s)−W_c(s) has P_c(0)=P'_c(0)=0.

On 0≤x≤1, √2 c≤r≤2c,
 F_c'(x)=a(r)c²/r ≥ (a(1)/2)c,
 F_c''(x)=a'(r)c⁴/r²−a(r)c⁴/r³.
The moment bounds give |F_c''(x)|≤C c for c≥1. Consequently |P_c(s)|≤C c s² on 0≤s≤1 and both V_c(s),W_c(s) are ≥c1 c s there. Moreover V_c and W_c are nondecreasing on whole [0,2]: r increasing, Z increasing for r≥0 by symmetry/sinh, and d>0. Therefore for 1≤s≤2 both are ≥c1 c. Also V_c(s),W_c(s)≤2c (a(r)≤1 and r≤2c, d≤c/2). All inequalities true even under actual unit period, each physical residual link independent conditional on original selected tag. On actual weak normalized link exp(iPauli θ), s=1−cos|θ|≤|θ|²/2, hence relative potential difference O(c |θ|⁴). For c∼g^{-2} and |θ|≤CgS this is O(g² S⁴), no volume factor and only after matching d(c).

## 3. Normalization/pressure comparison per actual retained link

Using the triangle bound for real exponentials,
 |e^{-V}-e^{-W}|≤|V−W|(e^{-V}+e^{-W}),
 the short region integral of the difference is ≤C c ∫_0^1 s² e^{-c1 c s}√s ds≤C c^{-5/2}. On the remaining region both exponentials are ≤e^{-c1 c}, so the integral difference there ≤2e^{-c1 c}≤C c^{-5/2}. Both normalization integrals are ≥c2 c^{-3/2}: for 0≤s≤1/c, W≤c s/2, V≤c s (by derivative upper on x∈[0,1]); integrate the same positive sphere lower bound. Hence
  |I_V−I_W|≤C c^{-5/2},    |log I_V−log I_W|≤C/c,
by the real mean-value logarithm using min(I_V,I_W). In the short region the exact normalized log-density ratio
  log(h_c/k_c)(z)=−P_c(s(z))+log I_W−log I_V
has |log(h_c/k_c)|≤C(c s²+c^{-1}). At θ=O(gS) this is ≤C(g²S⁴+g²); hence the single physical scalar pressure correction must be carried separately, not deleted by matching quadratic. The full two-link projected density normalization has exactly one multiplicative scalar per retained link, no hidden two-link or color-factor count.

There is also literal TV control of one conditional relative link: ∫|h_c−k_c|≤C/c, by normalizing the unnormalized difference and applying the above relative normalization bound. This is not TV control of the full lattice/history; product volume and selected-tag dependence forbid such inference without additional estimates.

## 4. U03/U04 source scope

This is an explicit allowed comparative local scalar primitive for the *same original fixed-tag gauge projection*, with normalized pressure bound. The old original StepData uses a prescribed κ and exact generated fields; the new comparison d(c) is not automatically admitted by that chronology or its chosen scalar u_f, and P_c not identically zero. To charge it to the old full original U03 requires an exact chronological parameter change, inclusion of this actual pressure correction in the physical E/scalar role and complete regular/forced support/seed prices for all admitted stages. U04 would additionally require the same actual Fock/source and ratio/dependence replacement in the joint conditional law; single-link gauge TV does not prove any all-rank closure. The exact author Prepared same-H bank remains only its own-law receipt. Mathematical local comparator derived from actual normalized physical product; no native replay or score.

## 5. Fixed before-stage half-penalty comparison and obstruction at equal κ

A different exact comparison avoids choosing a β-dependent κ': set d₀=c/2=β(κ/2), so κ/2 is fixed before L and independent of the physical β. This requires that the old original admissible parameter interval actually contains this choice; not asserted here. From the exact moment bound, |d(c)−d₀|=(c/2)⟨s⟩_{2c}≤C. Thus the difference against W₀(s)=d₀s is |V_c−W₀|≤C(c s²+s) for s≤1. The extra term has integral ≤C∫ s^{3/2}e^{-c1 c s}ds≤C c^{-5/2}; every relative pressure and TV estimate of §3 remains unchanged. Weak-field price now O(g²(S⁴+S²+1)). This is a fixed-ratio before-stage candidate local link correction, not exact equality. It still requires genuine old parameter admission, joint density and source reentry, and original chronological budget.

The equal-κ choice d₀=c cannot even be a vanishing local TV correction as c→∞. For a single old-form μ_c, true scaled scalar y=c s converges in law to Gamma(shape 3/2, rate 1), by the explicit density sqrt{s(2−s)} e^{-c s} and dominated convergence after change of variable. For the actual projected author density, V_c(y/c)=d(c)y/c+O(y²/c) for fixed y≥0, and d(c)/c=a(2c)/2→1/2 by the above moment bound. The same normalization rescale and bound V_c(s)≥c1 c s on s≤1, V_c(s)≥c1 c on s≥1 (hence ≥(c1/2)c s on [1,2]) give an integrable dominating function C√y exp(−c1 y/2) on 0≤y≤2c. Limit of y-density is Gamma(shape 3/2, rate 1/2). The two gamma probabilities on 0≤y≤1 differ strictly; this follows by scaling a Gamma(rate1) variable by2 and positivity on (1/2,1). Since for each c the same measurable test event {c(1−t)≤1} is permitted, the liminf of the single-link TV distance is bounded below by that positive difference. No matter law assumptions enter. Thus retaining the *same* prescribed positive κ while relying solely on weak coupling is mathematically insufficient even for this local conditional retained transition; the fixed half-penalty comparison removes that leading quadratic mismatch, with the explicit small but nonzero scalar correction above.
