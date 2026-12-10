# R115: actual signed V/E Ward lock is a quadratic-zero test of the compact-score residual tensor

**Scope.** D06 Issue #300 / PR #303, input f6aef65453f058ba6bd13be7d7635077ca9ffb8d, human Renko6626; native Dot research lane (independent review requested), original Wilson–Majorana only. Same even equal-period all-AP strict inner negative subpole / logarithmic cutoff calendar as R111–114, (W\asymp a), and fixed or admitted joint physical box. R111 original signed lock, original E14 full stress/displacement, **not** a new metric source or assumed conserved tensor. This proof pays all compact V/E pieces in the *combined signed low-bin lock*, and reduces its unpaid part to one explicit signed test of the actual R113 score-removed residual stress covariance. It does not prove that last covariance bound.

## 1. Actual vector/tensor mixed kernel

Use R111 `native_stress_candidate111.md` (blob 4bdf72ddcc85b10cab6873270fa63bec573754a5), exact original E14 (4),(5),(8),(19),(21),(23),(29)–(31) (blob c0622959cf28b586e86b71bf18abdea4ca146998), and `spectral_stress_candidate.md` (9860c490d9bef8ee1f227e0c0df65e2b463c5a9b). Write (S_{ab}) for the exact complete common-cell symmetric stress, (E_{ab}) for its antisymmetric partner, (V_\nu) for the complete breaking and (H=\prod_\ell(1+\tau^+_\ell)/2), (D_\mu=(\tau^+_\mu-\tau^-_\mu)/2). Define the actual local vector

    B_ν = H V_ν − Σ_μ D_μ E_μν.

By the original R111 (1)–(3), (B_\nu=\sum_\mu D_\mu S_{\mu\nu}+HJ_\nu), with (J) the exact microscopic displacement score (not pointwise zero). For each (
u,a,b) put

    M_{ν;ab}(h) = −Re <B_ν(h) S_ab(0)>_{orig,c},
    C_{μν;ab}(h) = Re <S_μν(h) S_ab(0)>_{orig,c}, 
    K_{ν;ab}(k) = Re Odd Q_{Bν,Sab}(k)
                = Σ_h sin(k·h) M_{ν;ab}(h).

This is the noncontact V/E contribution to the real symmetric divergence in R111 (3): the separate true displacement contact is not included. The name 'noncontact contribution' does not assume M vanishes on overlaps. Translation covariance uses periodic labels of even gauge-invariant sources; underlying fermions retain their all-AP seam. No division by a held Pfaffian.

R111 exact centered-stress parity and R112 `ward_contact_clearing_candidate112.md` (66607de84cff9c49eacc43a35ce1d7aea2af2f3c) prove hypercubic change-of-variables symmetry at the actual common-cell centers with the correct charge-preserving Pin congruence. Here (B_\nu) is likewise the ordinary vector representation: (HV_\nu) is a vector by the *actual* displacement derivation and breaking in (23), (\sum D_\mu E_{\mu\nu}) a vector by centered-difference covariance and tensor parity (one can also get this from (B=\sum DS+HJ) and the intertwinement of the microscopic displacement (H\delta) in R112). Thus for each reflection of coordinate ℓ, M acquires the sign ((-1)^{[\nu=\ell]+[a=\ell]+[b=\ell]}); coordinate permutations relabel all three indices and separations, and (M_{\nu;ab}=M_{\nu;ba}). No continuum or joint diagonal RP assumption. Both K and M are real by definition.

All M entries have uniform polyβ pointwise bound at all separations by the same R78/R111 genuine fixed-compatible-source bounds: (HV) is an actual finite sum of compact Wilson force, curvature/product-increment marks with bounded polyβ coefficients, and finite-support real compatible affine Wilson kernels from the displayed (\{\epsilon,\delta_{1,\nu}D_W-[\nabla_\nu^c,D_W]\}); their fixed rank and norm are bounded. Compatibility follows from differentiating the unchanged Wilson charge symmetry and gamma5 relation, including the anti-Hermitian, charge-skew spin generator commuting with gamma5. The source tori and denominator are the same; no uniform bound on extensive summed sources has been invoked.

Outside the fixed displacement contact set, the true exact Ward law says

    M_{ν;ab}(h) = − Σ_μ D_μ C_{μν;ab}(h).                       (1)

Equation (1) is position-space, follows from R111's true displacement derivative acting on the second source and has no interpretation as a pointwise microscopic conservation law.

## 2. Remove every linear soft Ward tensor exactly inside the signed lock

Fix native axis i, nonzero native (u_*\asymp W>0) small, (k_*=\sin u_*), (\kappa=\sin^2(2u_*)/k_*^2\to4). At bin (x=(u_*,p)) and (y=(2u_*,p)) the actual transverse Fourier frequencies p are the same, (|p_j|\le C W), symbols (v_j=\sin p_j); (v_i=\sin u) at the chosen u. Denote (\lambda=v_i^2/k_*^2), equal to 1 or κ at x,y. Reuse R111's normalized defects, now for the sole K tensor above:

    d_B(k) = [Σ_j v_j K_{i;ji}(k) − v_i K_{i;ii}(k)]/k_*²,
    d_C(k) = [Σ_{j,a,b} v_j v_a v_b K_{j;ab}(k)
                   − v_i Σ_{j,a} v_j v_a K_{a;ji}(k)]/k_*⁴,

where j,a,b are transverse. The **only** combination of these in the upper bound of R111 Eq.(4) is

    Ω = −κ d_B(x) + d_B(y) + d_C(x) − d_C(y).                   (2)

The true displacement contacts can be handled by R112's already proved counterterms, but **the raw signed lock needs no such counterterm** for this purpose: the very same argument below applies to the actual fixed-support contact kernel with its correct minus sign in R111 (3). Its vector–tensor parity and axis exchange were established by R112; all coefficients are polyβ, so its separate signed contribution to (2) costs W² polyβ directly, without changing A,B,C or their raw hard references. R112 remains useful when the individual bin defects must be cleared. Here we prove the cancellation for K itself, i.e. both actual V and E retained.

Let χ be any invariant bounded scalar cutoff in the separation (in particular a hypercube-invariant distance cutoff or its complement). Choose the **periodic** odd coordinate function

    ℓ_l(h) = sin(u_* h_l)/k_*,

on the full native torus. It is permutation-covariant, odd in axis l, even under all other coordinate reflections; it does not use a nonperiodic representative at the seam. Define the moment of the original M restricted by χ:

    m_{ν;ab,l} = Σ_h χ(h) ℓ_l(h) M_{ν;ab}(h).

Only (l) matching the unique odd coordinate of the index triple ((ν,a,b)) survives by exact reflection symmetry; if three distinct axes occur, every m vanishes. This includes the torus reflection fixed points (the odd periodic function vanishes there). Axis exchange i↔j gives (m_{i;ji,j}=m_{j;ji,i}), since S is symmetric inside its pair, and no choice of continuum renormalization is involved. Replace K by the linear tensor (K^{lin}_{\nu;ab}(k)=\sum_l v_l m_{\nu;ab,l}). Then the normalized defects have exactly the form

    d_B^lin(k) = A − λ C,
    d_C^lin(k) = D − λ A,

where (A=\sum_j v_j² m_{i;ji,j}/k_*²), (C=m_{i;ii,i}), and (D) is the transverse homogeneous degree-four sum (\sum_{j,a,b,l\ne i} v_jv_av_bv_l m_{j;ab,l}/k_*⁴). All independent of u. In the second part of d_C only j=a survives, because distinct j,a give a triple of distinct axes; the matched moment equality uses the actual exchange i↔j before transverse weighting. Therefore

    −κ(A−C)+(A−κC)+(D−A)−(D−κA) = 0.                         (3)

This is exact for every finite cutoff and every invariant χ, with no bound on the moments, and does not require individual d_B,d_C small. It also applies to HV and the centered divergence of E separately by their vector parity. In particular at fixed (p) we may replace the sine kernel **in the signed combination** by

    ρ(k,h) = sin(k·h) − Σ_l v_l sin(u_* h_l)/k_*.                 (4)

It is not an allowed replacement in an individual e_j. The replacement is exact also for the far tail without requiring absolute summability of a limiting first moment; all sums are finite before taking limits. This generalizes the earlier fixed-support contact bookkeeping to actual growing portions of the V/E breaking, without interpolating any new hard nodes.

To spell out the weights, write (c^{B}_{ν;ab}(k)) and (c^{C}_{ν;ab}(k)) for the respective coefficients of K in the displayed d_B,d_C sums (if an index term occurs repeatedly add its coefficients). Let

    γ_{ν;ab}(x)=−κ c^B_{ν;ab}(x)+c^C_{ν;ab}(x),
    γ_{ν;ab}(y)= c^B_{ν;ab}(y)−c^C_{ν;ab}(y).

There are finitely many of them; (|γ|\le C/W) uniformly since every numerator term of c^B has one soft sine, every c^C three sines, and denominators comparable to W², W⁴. These gamma coefficients include no omitted physical volume factor, because the normalized translation-invariant symbol is the raw displacement sum (\sum_h\) of centered pair correlations as in R111. Equations (2)–(4) give exactly

    Ω[χM] = Σ_{k=x,y} Σ_{ν;ab} γ_{ν;ab}(k) Σ_h χ(h) ρ(k,h) M_{ν;ab}(h).  (5)

## 3. Uniform near price and an exact derivative kernel, on the genuine torus

Write (r(h)=d_\infty(h,0)), with centered shortest-coordinate representatives used **only** to prove bounds. As (k_l,u_*=O(W)) and (k_*\asymp W), the elementary bound (|\sin t-t|\le |t|³/6) and (|\sin u_*-u_*|\le C W³) imply

    |ρ(k,h)| ≤ C min{ W³ (1+r(h))³, 1}.                        (6)

The bounded part follows directly from (4), (|v_l/k_*|\le C). The expansion costs (O(W³(r+r³))): first expand (sin(k\cdot h)), then (sin(u_*h_l)/k_* = h_l+O(W²(|h_l|+|h_l|³))), then (v_l=k_l+O(W³)). All evaluations are periodic, including at wraparound, and the estimates using representatives remain valid at ties. Centered difference in the **separation coordinate** gives the exact identity

    D_μ ρ(k,h) = v_μ [cos(k·h) − cos(u_* h_μ)].                  (7)

Here (D_μ[\sin(u_* h_μ)/k_*]=\cos(u_*h_μ)) exactly; all other coordinate subtraction terms have zero derivative. Thus (|D_μρ|\le C W\min\{W²(1+r)^2,1\}) everywhere on the torus, using (|1-\cos t|\le t²/2) and the bounded cosine difference. This avoids any boundary jump of a nonperiodic linear coordinate or replacing the true sine lattice derivative by continuum k.

Take (R=\lceil C\beta^4\rceil) so it exceeds the whole R113 complete read and fixed original displacement radius by several sites, (2R<N/4) and (WR\to0). Let χ=χ_R depend only on r, equal one for r≤R and zero for r≥2R, values in [0,1], nearest-neighbor Lipschitz ≤C/R. The entire near contribution Ω[χ_R M] is (≤ W²\operatorname{poly}\beta) in absolute value, using (5)–(6), gamma≤C/W, the uniform original fixed-source M bound, and at most (O(R^4)) sites with r≤2R. For example its bound is (C W² (1+R)^7\max_{r≤2R}|M|), finite polynomial price. This covers all compact microscopic Ward contacts if one chooses to include them in M, plus all genuine short V/E correlations. No separate smallness of the individual low-bin errors is needed; an O(1) or polyβ linear term may be present in each.

## 4. Far tail is a differentiated signed residual-pair test

Use exact (1) and R113 `residual_candidate113.md` blob d121122eff74b1e0e381075c6826e2d572991795: at distance past the full read, the original centered S–S equals

    C_{μν;ab}(h) = C^res_{μν;ab}(h) + L_{μν;ab}(h) + sp,
    C^res_{μν;ab}(h) = Cov_{μ_r}( b̃_{μν}(h), b̃_ab(0) ),

where actual compact smooth score-removed centered first residuals (	ilde b) have (L²=O_η(β^{-1/8+η})), uniform fixed polyβ sup and complete read (O(β²\logβ)), the crossed true fermionic loop is bounded by polyβ (\exp(-c r/β)), and sp is the actual original compatible signed-source comparison error. The chart residual itself need not transform under reflection. This use is legitimate on the far support of ((1-χ_R)\rho) and its ±1 neighbors since R exceeds complete reads with margin. The original loop and sp contribute O_A(a^A) for any fixed A after polynomial lattice volume and gamma price: R≫β² on the stated logarithmic admitted calendars, so exp(−cR/β) beats every fixed inverse cutoff power. Pointwise original Ward contact is truly zero here. Discrete summation by parts of the periodic centered difference is exact, so (5) becomes

    Ω = Ω[χ_R M]
        + Σ_{k=x,y} Σ_{ν,ab,μ} γ_{ν;ab}(k)
          Σ_h D_μ[(1−χ_R(h))ρ(k,h)] C^res_{μν;ab}(h)
        + sp.                                                     (8)

The plus sign follows from M=−ΣD C outside contact. The only derivative on the residual was the *actual* exact Ward derivative in (1); summation by parts moves it to the known periodic test. This is not a new Ward assumption for the compressed residue and no physical transfer is asserted for μ_r.

By (6)–(7), the known kernel in (8) has the pointwise envelope

    |γ_{ν;ab}(k) D_μ[(1−χ_R)ρ](k,h)|
      ≤ C 1_{r(h)≥R−1} min{ W²(1+r(h))², 1}.                    (9)

Indeed the difference away from the transition collar uses (7); at a collar edge the additional cutoff difference is ≤C/R times the supremum of (6) on ±1 neighbors, hence ≤C W³ R² before gamma. The centered product rule can either be expanded on both endpoints or bounded by this same two-shift split; no derivative on an unbounded coordinate, lost seam term, or (W^{-1}) price remains. All bounds hold uniformly at any actual soft transverse p. Thus, defining actual absolute dyadic residual-shell sum

    M_res(r) = Σ_{μ,ν,ab} Σ_{r≤d∞(h,0)<2r} |C^res_{μν;ab}(h)|,

a sufficient supplier for the W² physical Ward hole in R114 is the **borderline** (M_{res}(r)\le\operatorname{poly}\beta\,r^{-2}) for dyadic r≥R/2, up to the finite shortest torus radius. By (9) the shell sum with r≤W^-1 is O(W² polyβ) per shell and there are (O(\log N)=O(β)) shells, while the outer geometrically decreasing r^-2 shell sum costs O(W² polyβ). A pointwise r^-6 bound is sufficient in four dimensions; no extra positive power η is necessary for this particular W² polyβ account. This is not claimed for the actual residual law: R113's inverse-logarithmic site-pair floor alone cannot imply it. More economically only the **signed** tensor pairing in (8) must meet W² polyβ; this does not demand all V–S and E–S covariances separately small or an absolute shell bound.

At a unit transverse physical profile with bounded mass, the pointwise uniform W² result would already meet the R114 Ward budget, without a transverse W^-3 loss. Combining with actual complete raw hard suppliers (still incomplete) and the fixed-support displacement contribution paid by the same cancellation would give the finite W⁴ polyβ thermal-cone payment; the thermal factor below h∼1/N cannot be removed. This is only a reduction of the original combined Ward error, not a proof of small residual spectral coherence, scalar H3, tuned D10, stress normalization, or D06 closure. No route, score, G or other owner's changes.

Finite verification: `Ward115.lean` formalizes linear-moment lock cancellation and the two-bin error price, periodic sine subtraction derivative in algebraic form and a finite weighted shell inequality; `verify_ward115.py` uses exact Q(√2) finite periodic fixtures, testing the genuinely needed joint tensor parity/permutation, per-cutoff linear subtraction, centered difference identity and discrete IBP, plus a noncovariant countercontrol. These verify the displayed finite algebra only. The actual Ward/measure and analytic bounds used above come from the pinned original sources and R113; no continuum source theorem is claimed formally verified.

Actual replay on the native cloud Lean 4.36/mathlib audit toolchain:
`lake env lean -t0 -DwarningAsError=true [absolute path]/Ward115.lean` exited 0, seven declarations, each printed axiom set a subset of propext, Classical.choice, Quot.sound. `python3 -I -B r115_research/verify_ward115.py` exited 0: 91,784 exact covariance/vector parity+exchange, 48 invariant-mask linear cancellations (48 nonzero remainders), 80,000 centered periodic sine derivative identities, 16 exact far summation-by-parts, one missing-axis-match veto. No Codex or GitHub writes by this author lane.
