# R130 — literal propagated mass-score energies survive removing the all-positive plaquette gate of rare failure, at the physical W² budget

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only, native Dot Astra lane, human operator Renko6626, no Codex. Input `b835013528a4142b43483464586e2182f50dd30b`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Actual strict inner subpole, original equal-even all-AP, beta=4 log N, W~a≥2pi/N; selected mass or permitted average of per-mass centered kernels. No route/score/credit/G changes, no tuned or D10 claim.

**Result.** For the literal normalized four-run mass packet of R127, and **any fixed observation of the original compact gauge field**, its exact conditional score energies differ by O(poly(beta) N^(−2.8653125)); the integrated **squared** L² difference between the gated/ungated predictors on common support has the same bound. This is o(W²), uniformly in the number/placement of observed collars, and does not require a lower bound on the probability of the good gate inside any conditional fiber. Thus the whole R127 actual soft-band strategy can be attacked in the ungated strictly positive compact law, where a hard gate cannot kill a reflected orientation. Cumulative actual logarithmic losses across an entire chain transfer at only the endpoint error; individual weak rates, fitted arbitrary eigenmodes and arbitrary inverse-channel multipliers do not transfer. The missing physical source response remains unpaid.

## 1. Pinned actual probability and high moment

Use R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2, the actual real compact density mu_r and local scalar mass jet q_r. R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1 Eq.(6) gives its actual scalar *direct* constrained MGF with B'_m≥1, O(poly(beta)) at selected mass or AFTER integrating B'_m over the permitted mass interval; not an exponential moment transferred by TV. R126 `soft_center126.md` 9c1f42ff94315a723d67aa61c525a71352a70ed0 and review ef770ac75cd30436987ce7f7ab1c2b38d7b49751 §1 provide the actual ungated rare event bound, not a twisted comparison. Let G be the event all fundamental half-plaquette traces are strictly positive, and mu+=mu_r(.|G). At each allowed mass

```
 p_m=mu_r(G^c) ≤ C N^4 exp(−kappa beta)=p_N,
 kappa=109845/64000, beta=4 log N,
 h*=4 kappa−4=45845/16000=2.8653125,
 p_N=C N^(−h*).
```

Co-finally p_N<1/2. This is only the actual supplied upper bound; no two-sided price or lower bound on p_m and no `log(1/p_m)=O(beta)` assumed.

Use precisely R127 `soft127.md` 8befc7180a636b7208879086355386cc75bf18de §§1–2: F=F0−sigma F0, and, if desired, both real Fourier profiles or their complex F_c+i F_s. F has a real spatial-time source coefficient alpha for each real profile, with ||alpha||₂²≤C, ||alpha||∞≤C N^(-3/2) b^(-1/2), b=floor(k/W) as in that packet. Complete signed time coefficients have zero sum (also at p=0), and original uncentered local mark differs from its translation-invariant expectation only by a constant. Both mu_r and mu+ preserve the complete translations and sigma symmetry, so **the same F** is centered at each mass under both laws, not at a global unobserved mass mixture. In particular no extra fitted score offset appears upon conditioning the gate.

Choose integer q≥8, q=ceil(beta)+8 for definiteness, and lambda=sqrt(q/B'_m) after absorbing the fixed profile norm into B'_m. Since B'_m≥1 and lambda||alpha||∞≤C sqrt(q) N^(-3/2)b^(-1/2)=o(1/beta), this is an actual admitted pair of signs h=±lambda alpha in R87 Eq.(6). The tiny additive MGF intercept is uniform in the admitted h. That equation and e^(lambda |x|)≤e^(lambda x)+e^(−lambda x) imply

```
 E_m exp(lambda |F_real|) ≤ 2 exp(C q+eps_N).
```

For x≥0, x^q exp(−lambda x)≤(q/(e lambda))^q by maximizing this scalar function; integrate and obtain

```
 ||F||_(q,m)² ≤ C q B'_m .                                    (1)
```

For the complex packet apply this separately to its actual two real components and use Minkowski. This proof uses a q-growing moment on the **real direct compact MGF**; it does not apply a growing-order signed-to-compact jet comparison or assume a uniform analytic source tube. It works at each m with its own lambda/B'_m and integrates B'_m linearly afterward; no high moments of B'_m or MGF of a random-mass mixture required.

## 2. Event-gate comparison at actual conditional projections

At a fixed m write mu=mu_r and p=mu(G^c). Let A be **any fixed sigma-field / raw observation** of the compact field, or a common externally randomized observation kernel (include identical ancillary randomness on both laws). Let

```
  g(A)=P_mu(G|A), f=E_mu[F|A],
  f_+=E_mu[F 1_G|A]/g, f_-=E_mu[F 1_(G^c)|A]/(1−g).
```

Define the last two arbitrarily, e.g. zero, at vanishing respective denominator; they are the conditional scores under mu+, mu(.|G^c) on their own supports. The decomposition f=g f_++(1−g)f_- holds mu-almost surely even at g=0,1, by conditional linearity. It is essential that we never estimate 1/g or 1/(1−g). For M_q=||F||_(q,mu), q>2, write alpha_q=1−2/q. Conditional Jensen with the subprobability measures implies

```
 E_mu[g |f_+|^q]≤E_mu[1_G |F|^q] ≤ M_q^q,
 E_mu[(1−g)|f_-|²] ≤ E_mu[1_(G^c)|F|²] ≤ M_q² p^alpha_q .
```

Hölder with respect to the subprobability g dmu gives

```
 E_mu[g(1−g)|f_+|²]
 ≤ (E_mu[g|f_+|^q])^(2/q)
    (E_mu[g(1−g)^(q/(q−2))])^(1−2/q)
 ≤ M_q² p^alpha_q .
```

The last step uses 0≤g≤1 and q/(q−2)>1 so g(1−g)^(q/(q−2))≤1−g. Thus

```
 E_mu[g(1−g)|f_+−f_-|²] ≤ 4 M_q² p^alpha_q,
 E_mu[1_G |f−f_+|²]=E_mu[g(1−g)²|f_+−f_-|²] ≤ 4 M_q² p^alpha_q . (2)
```

The identity for two-point conditional weighted variance is valid for real or complex marks. For e=E_mu|f|² and e_+=E_mu+|f_+|² it yields

```
 e = (1−p)e_+ + E_mu[(1−g)|f_-|²]
                    − E_mu[g(1−g)|f_+−f_-|²] .
```

Consequently |e−(1−p)e_+|≤5 M_q² p^alpha_q. With p≤1/2 and conditional contraction e_+≤M_q²/(1−p), restoring the denominator gives

```
 |e−e_+| ≤ 7 M_q² p^alpha_q .                              (3)
```

Similarly the bad-side ordinary score-square mass E_mu[1_(G^c)|f|²]≤M_q² p^alpha_q by conditional L^q contraction of f and Hölder. No entire conditional law or inverse operator is compared; (2),(3) are special to the original same L^q-bounded F. They remain true for a zero-probability bad stratum (p=0, all discrepancies vanish).

For the actual q in (1), replace p_m by upper bound p_N in the above powers monotonic in p. Since p_N=C exp(−h* beta/4),

```
   p_N^alpha_q = p_N exp[(2/q) log(1/p_N)] ≤ C' p_N
```

as q≥beta grows. Therefore at the common selected mass, or averaged over the correctly observed mass (integrate each L²/energy estimate before normalizing), all errors above are bounded by

```
    E_N = C q [B'_m or E_m B'_m] p_N
        = O(poly(beta) N^(−45845/16000))
        = o(W²).                                           (4)
```

No statement of `E_m p_m` times `E_m B'_m` when the two vary; the uniform p_N was used *inside* the integral. A fixed q=8 would pay o(W²) too, but the q-growth recovers the complete probability exponent up to poly(beta), which is useful for sharper layer stability.

## 3. Consequences for the literal physical soft source

The observation can be each actual Y_j of R127, or either of the thin raw strips B_j,C_j proved in R130, or a fixed observed orbit of active mesoscopic re-pairings (not an arbitrary data-dependent spectral subspace). The original Markov factorization itself holds separately in mu_r (strictly positive smooth entire compact action) and mu+ (additional local hard gates). Formula (4) applies to every such fixed observation uniformly, and the source F is the same on both. In particular the R127 terminal e_L+ can be replaced by the exact ungated e_L with one error E_N and no cumulative price of O(L) times E_N:

```
 V_p([cW,CW])/W ≤ C e_L^+ + o(W²) ≤ C e_L^ungated + o(W²).   (5)
```

This is a true physical band inequality on the same original signed packet comparison. The ungated analysis need not pay a hard zero of a mixed orientation; `mu_r` is strictly positive against product Haar at each finite N, so every mixed raw collar history has a positive conditional density. This does not imply a favorable quantitative ratio (can be extremely small). The exact relative-winding orbit classification of R126/R127 is specific to mu+ and does not become an exact ungated theorem.

Let e_j^u,e_j^+ be the respective chains of literal conditional energies. On any fixed surviving subsequence with e_L^+≥c W², (3),(4) put both chains ≥(c/2)W² uniformly at every j (since contraction in the same law makes each nonincreasing). If e_L^+ below the needed smallness then this assumption is unnecessary. For the positive surviving energies,

```
  | log(e_0^u/e_L^u) − log(e_0^+/e_L^+) | ≤ C_c E_N/W² = o(1).
```

In either law the exact sum of negative logarithms of retained ratios is log(e_0/e_L); hence its difference is only the two endpoint corrections, NOT L times E_N/W². One may establish a cumulative logarithmic loss in the ungated law to pay (5), without transferring each conditional kernel or summing their discrepancies. For an individual common observation loss e_j−e'_j, where e'_j uses a fixed sub-observation after conditional prediction, the absolute discrepancy is at most 2E_N. If both e_j≥cW², after normalizing by their own energies the discrepancy of relative losses is ≤C_c E_N/W². In the fixed P or W≥c/N regime this is O(poly(beta) W^(h*−2)), using N^(−h*)≤C W^h*. A source-specific lower innovation of order W^(1−eta) with fixed 3−h*=2155/16000=.1346875<eta<1 can therefore transfer robustly between the laws on surviving layers. For smaller eta this per-layer comparison alone need not suffice; use the whole-chain endpoint statement instead. No unnecessary assumption of exact equality of normalized losses.

There is also genuine uniform **literal score-tilted** measure stability on a surviving layer: nu_u=|f^u|² mu_r/e^u and nu_+=|f^+|² mu_+/e^+. By (2) and Cauchy–Schwarz,

```
 int_G ||f^u|²−|f^+|²| dmu_r
 ≤ [int_G |f^u−f^+|² dmu_r]^(1/2)
    [(int_G |f^u|² dmu_r)^(1/2)+(int_G |f^+|² dmu_r)^(1/2)]
 ≤ C sqrt(E_N e^u),
 nu_u(G^c) ≤ E_N/e^u.
```

Also |e^u−(1−p)e^+|≤E_N, so after normalizing the unnormalized score-square densities, total variation norm ≤C_c [sqrt(E_N/W²)+E_N/W²]=o(1). For the per-mass joint experiment integrate the square bounds first and apply global Cauchy–Schwarz; use the single common averaged e_j, not average inverse energies. This licenses bounded observable comparisons of the literal size-biased packet, not transfer of exponential tails of arbitrary fitted functions or arbitrary high-energy projectors. The gate selection changes the marginal mass law if the external prior is not observed: here define the gated joint experiment as original prior measure pi(dm) times each mu_r,m(.|G), exactly R127. The preceding bounds apply fiberwise with p_m and then integrate; in the total variation estimate use the densities mu+_m = 1_G mu_m/(1−p_m), whose factors differ from 1 by O(p_N). Thus no tilt of the mass prior is introduced. Further, for per-mass averaging and common observed mass, the same packet means zero at every m by symmetry.

**Remaining physical estimate.** A weighted actual odd source covariance/phase-overlap in the source-facing raw strip across physical separation still unproved. Removing the gate deactivates one hard support obstacle and preserves total energy, but not all gate-dependent conditional orbit algebra and not a uniform transfer gap. No W³ closure, tuned mass or full Spin(4). Strict Lean checks finite weighted variance, score difference and exponent/rate arithmetic; exact Python checks actual source pins plus finite rational probability fixtures with vanishing good/bad fibers, mass-specific centering and arbitrary source magnitudes. These are not a Lean formalization of the full Wilson analytic cutoff estimates.

**Execution receipt (native Dot).** Strict Lean 4.36/mathlib, `lake env lean -t0 -DwarningAsError=true SoftGate130.lean` returned 0; 13 displayed declarations, only standard axioms (no sorryAx). `python -I -B verify_soft_gate130.py` returned 0: five immutable actual inputs, 180 complex conditional gate/score fixtures including 705 exact zero/one gate fibers, 5760 powered rational q-moment/variance inequalities (q=4,8,16,32), 30 positive nested chain endpoint/relative-loss checks, 40 joint observed-mass prior/score-tilt checks and exact rational rare exponent/robust-rate threshold. The actual growing-q direct R87 MGF use, probability disintegration, Hölder and asymptotic estimate are analytic above; the finite checks are not a Wilson Monte Carlo or a Lean certificate of the continuum construction.
