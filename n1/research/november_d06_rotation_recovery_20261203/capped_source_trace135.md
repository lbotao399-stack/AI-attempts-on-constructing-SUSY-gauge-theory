# R135 — actual clipped entropy + native rooted high-moment control of the observed scalar trace

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only; human Renko6626, native Dot root and separate native AI mathematical/source review. Input `ddd667919c9a2d205a71f77ab8ef883f2dd2ddf3`, frozen acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`. Strict original negative inner subpole, equal even all-AP, beta=4 log N/K, V=N⁴, a=P/N. Same selected or separately centered mass averages. This is not a proof of the H3 far angular kernel or a global mixing theorem. No Codex, route, G or score change.

Actual source dependencies: R96 `actual_variance_endpoint.md` (author scratch `variance_endpoint_candidate.md`) fe2de8ad9142b770af4af3c92f6054351554e8e0 (4), including uniform rooted L^p for p<3 and p=2 variance; R129 `lift_score129.md` ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671 §3, native R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1 §1 (1)–(2), actual refined weak-(1,1) maximal selection; R134 `collective134.md` 97ad7d945335f44be0571344c4142ff9559f9e96 §§2–3 and `clip_entropy134.md` 910b34a068585baa255d1135b4571d86ac7204f4 §§1,3, especially (6)–(7), reviewed by `clipped_review134.md` 3d2afd859b6965f711ce96196d5779229464fe05. For true gauge-invariant observation and bounded projection comparison use R134 `observation134.md` 85075931978ed840c8ded1a6905d6971b9dc17e0 §1 and R87 §6. Companion R135 actual fixed-small-time orbit information is derived in `orbit_middle135.md`, not assumed from an artificial uniform scalar prior.

## 1. Native scalar moment input is uniform, not just a pressure-selected mass

Write μ_c,m for R134 genuinely positive gap-matched compact auxiliary law with the original physical signed normalized scalar marks, q_c,x=∂_{v_x} F_c. R134 proves **all-field** |q_c,x|≤C, uniform same real inner strip. R96 (4) gives on actual μ_r,m, uniformly EVERY strict mass and site, for fixed 2≤p<3,

    ||q_r,x − s_0(m)||_Lp ≤ C_p β^{−(2/5+3/(10p))},
    Var(q_r,x) ≤ C β^-11/10.                                    (1)

Here s_0(m) is the actual same-AP free rooted scalar, not a selected fitting parameter. Its proof uses the mixed-sided true Dirac low singular band and true Rumin input; no full unlifted inverse averaged outside its protected event. On R134 common good event the two compact marks agree to superpolynomial precision, and μ_r and μ_c both have superpoly bad probability under the original signed comparison. With both marks polynomially bounded, differences of |q−s_0|^p are superpoly even for real p (Lipschitz on a bounded interval for p≥1, with at most polyβ factor). Thus (1) holds for q_c,m. Center at that same mass, by Minkowski and Jensen (factor at most 2), which gives on the genuine new law

    (1/V) Σ_x E_m |q_c,x−E_m q_c,x|^p ≤ C_p β^-b_p,    b_p=2p/5+3/10. (2)

All constants uniform in N. No extra convexity, independence, lower local variance or arbitrary critical mass claimed. This transfers only bounded pointwise powers, not an extensive exponential tilt.

## 2. True posterior cap entropy with the high-moment tail kept

Let J be any observation of hidden μ_c,m, with finite information I_m=I(U;J) for the *actual* observation experiment; for the gauge-invariant q and the true noisy gauge observation, choose the gauge-averaged input channel as R134 §1, so I_m=I([U];J). Because μ_c,m is gauge invariant, this produces the same joint law of the orbit and output and hence the same conditional q means as literal R85. For any other observation use its actual I, not orbit information of a raw gauge frame. Regular conditional hidden law ν_J is absolutely continuous relative to μ_c,m, a.s. when information is finite, with E_J D(ν_J||μ_c,m)=I_m. Put Δ_x(J)=E[q_c,x|J]−E q_c,x. We want the actual total projection trace T_m=Σ_x E_J |Δ_x|², not a signed measure variance or a covariance of an uncentered mass mixture. Jensen gives

    Σ_x E_J |Δ_x|^p ≤ C_p V β^-b_p,   T_m ≤ C V β^-11/10       (3)

by (2),(1). Direct R134 entropy (6),(7), using actual arbitrary-real-profile comass/double chessboard on μ_c,m, says with B0_m=C[1+A_m+(1+logβ)²], c=κ/β,

    Σ_x min(|Δ_x|²/(4 B0_m), c |Δ_x|/2) ≤ D(ν_J||μ_c,m)+ε_N.   (4)

ε_N is superpoly at all fixed N/β prices. Crucially keep the cap and do not replace the small-response price by the all-vector worst-case price β. Here A_m is the actual 1d homogeneous pressure maximal function on the enlarged strict strip, with R96/R129 refined selected A_m≤Cβ^(1/3), and Pr_m(A_m>u)≤min(1,Cβ^(1/3)/u); finite upper C V β², hence separately E_m A_m=O(β^(4/3)).

Split the literal posterior response at |Δ_x|=2B0_m c (depends on m but deterministic at that mass). Taking expectations in (4),

    Σ_x E |Δ_x|² 1_{small} ≤4 B0_m (I_m+ε_N),
    Σ_x E |Δ_x| 1_{large}  ≤2 (I_m+ε_N)/c.                    (5)

This is a true L1 tail bound on the large branch, not a probabilistic bound presuming the observed mean is small. For fixed 2<p<3 set θ=(p−2)/(p−1), so 0<θ<1 and 2=θ+p(1−θ). Integrate on the product of counting measure on sites and actual output probability; Hölder applied to |Δ|^θ and |Δ|^{p(1−θ)} times the large-branch indicator gives

    Σ_x E |Δ_x|² 1_large
       ≤ (Σ_x E |Δ_x| 1_large)^θ (Σ_x E |Δ_x|^p 1_large)^(1−θ)
       ≤ C_p [β (I_m+ε_N)]^θ (V β^-b_p)^(1−θ).

No factoring of correlated outputs, no extra factor V beyond the rooted moment, and both branch parts are integrated before mass averaging. Set i_m=(I_m+ε_N)/V. Combining (3),(5) with the ordinary global entropy bound from R134 strengthened rooted amplitude gives the actual dimensionless bound

    T_m/V ≤ C_p min{ β^-11/10, (β+B0_m)i_m,
                    B0_m i_m + (β i_m)^θ β^(-b_p/(p−1)) }.      (6)

Only the last term is new: it uses the entire real amplitude constraint and actual high moments of the native source, so it improves the response without requiring uniform small Δ on the posterior. The uniform β^-11/10 stays as unconditional true variance upper. A single deterministic bound i≥sup_m i_m can be substituted in (6). Epsilon can be absorbed in sp after Hölder because θ fixed positive and all other costs polynomial in N; do not assert a sp relative error when I is arbitrarily tiny.

## 3. Recover the same improvement in the separate mass average without assuming bounded maximal function at all masses

For M≥Cβ^(1/3), use the actual weak tail for A_m. For the high A_m set use only the unconditional true variance bound in (3). On the complement average (6), using layer cake and the uniform deterministic i upper:

    E_m[A_m 1_{A_m≤M}] ≤ ∫_0^M min(1,C β^(1/3)/u) du
                          ≤ C β^(1/3)[1+log(1+M/β^(1/3))].

Thus, writing bar T for the separately centered expected trace, not the variance of a mass-mixture conditional expectation,

    bar T/V ≤ C_p { i[(1+logβ)²+β^(1/3)(1+log(1+M/β^(1/3)))]
                 + (β i)^θ β^(-b_p/(p−1)) + β^-11/10 min(1,Cβ^(1/3)/M) }.  (7)

Keep also the previous bar T/V ≤ min(C β^-11/10, C β^(4/3) i). This truncated average is legitimate even though the optimizing cap profile is observation- and mass-dependent: no average of a different profile MGF was interchanged; instead each actual (4) was integrated first. Choosing M=β^L for fixed L≥1 makes the first coefficient O_L(β^(1/3) logβ), last O(β^(-23/30−L)); arbitrary prescribed β-polynomial precision in the tail, NOT superpoly in N. At very small information i, the original linear estimate can be stronger and must be kept.

## 4. Application to the actual intermediate weak observation at constant t

For the new native positive μ_c, the companion R135 orbit theorem bounds the actual gauge-orbit info on arbitrary S, |S|=s, at all 0<t≤t0 fixed small numerical:

    I_m ≤ C s t²(β^-2+exp(-cN)).                               (8)

It uses the actual independent observation radii, positive reveal flags, tree/short-cycle gauge invariance and authentic R84 weak plaquette second moments; its scope is the true orbit, not the raw frame. The bound on those actual moments transfers to μ_c by R134's bounded spectator comparison; identical proof for new μ_c. The previous R134 early info I≤Cs(t⁴/β²+t⁴e^-cN+e^-c/t) remains better in very small t, so take the smaller valid bound.

Then i≤C (s/V)t² β^-2 +sp. At selected common mass B0_m=O(β^(1/3)) gives from (6)

    T_m/V ≤ C_p [ (s/V)t² β^-5/3
                   + ((s/V)t²)^θ β^-η_p ] +sp,
    η_p=θ+b_p/(p−1)=(7p/5−17/10)/(p−1).                      (9)

The old R129/R134 all-vector cost gave C(s/V)t² β^-1. For example choose p=5/2: θ=1/3, b_p=13/10, η_p=6/5. At fixed t≤t0 and full observed lattice, (9) gives O(β^-6/5), compared to the actual unconditional point variance envelope O(β^-11/10) and old projection envelope O(β^-1). Let p<3 sufficiently close to 3 to reach every exponent less than 5/4, not its endpoint (R96 constants not uniform as p→3). Precisely a proved O(β^(-5/4+ε)) at fixed t for every ε>0 (choose fixed p). This is an actual small explained-trace envelope, not a ratio lower/upper to unknown true variance.

Mass-average (7) with M=β^L, L≥1, yields the same second term in (9) and replaces first by C_L(s/V)t² β^-5/3 logβ plus β^(-23/30−L). At constant t and full S the latter two are smaller than β^-η_p, hence same β^(-5/4+ε) trace in averaged per-mass law. This pays the actual high-maximal-mass issue without the prior mean A_m=O(β^(4/3)) costing an entire β power. On the truly sparse physical collar s≪V, the nonlinear interpolation can be weaker than the original small info linear estimate; no enlargement of the old physical a-exponent or sparse early endpoint is claimed here. The needed signed far angular cancellation after actual H3 normalization price a^-2 is not obtained merely from (9). But this is a genuine native middle weak-time estimate and quantitatively less than the original local variance envelope, with no assumptions on an unknown collective lower response.

All finite algebra checks accompanying this note are of the entropy split and exact moment interpolation/β arithmetic, NOT a formal proof of R96's interacting estimates, posterior disintegration or actual physical continuum. The original signed scalar covariance and bounded conditional projection trace comparison from R134 still holds under the same observation kernel. These directly proven μ_c,m entropy tails apply to the new law only; no arbitrary-rare-event comparison or claimed matching conditional MH kernel of μ_r.

**Actual native replay.** `python -I -B r135_research/verify_capped_source_trace135.py` exit 0: seven authentic source pins, 1,890 exact scalar cap/threshold guards, 405 finite weighted Hölder/cap traces (p=5/2 cubed rational inequality), 250 exact truncated layer-cake checks and 27 rational exponent controls. `lake env lean -t0 -DwarningAsError=true CappedTrace135.lean` with Lean 4.36/mathlib exit 0, five declarations standard axioms only, no sorryAx; fixed initial sum-distribution rewrite and inequality direction before final strict replay. Lean proves cap branches, the genuine finite weighted bound using x²≤R x+x^(5/2)/√R, which gives the p=5/2 tradeoff when optimizing R, not the analytic R96 proof or continuum. Independent native mathematical and authentic-source review in `source_response_review135.md` covers §§1–4; reviewed proof unchanged by this receipt.
