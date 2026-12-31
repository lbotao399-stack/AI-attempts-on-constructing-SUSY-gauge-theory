# Complete selected post-Wick output and actual route-local scalar price (source only)

Companion to /agent_notes/lattice/B1-ActualRouteRestrictedWick432-source-dec31.md (actual route-restriction source; complete unrestricted local-record union induction appended). Original Integrand(1), Regions(2),(3), Components(12.9), actual increasing Local/Connected. Exact D01 numeric owner note /agent_notes/lattice/target-hard-two-Step05-actual-numerical-owner-rho-annular-selected-envelope-dec31.md and chronological hCost note /agent_notes/lattice/target-hard-two-actual-chronological-hCost-grouped-flat-path-and-integrated-root-envelope-dec31.md. No native replay.

## 1. Complete chosen route output including actual postgraph copies

The previous Wick route code covers open symbols of W. The original full integrand also selects numbered graph quadratic births from e^{Y−C_s}, each literal ordered particle/hole pair from actual postgraph path key, and scalar closed log copies. For one selected assignment take global ordered list gb of BOTH slots of every selected graph copy (actual exponent expansion order, even quadratic births commute), then append W route open list. Closed scalar keys add no slot. Put numerical coefficient of each graph/log selected copy (actual h² graph weight in weighted convention) and one first multiplicity factorial into owning component S_c; do not multiply re-summed graph polynomial. Graph endpoints are true output-root reads, any collision across components joins supports. Canonical output coefficient vanishes on collision. One global t.sign remains, graph order already encoded in gb. Source leaf (inside same Fibers section with owner,a,p,μ,S and routeLocalIntegral):
```lean
def routePostOutputSign (T : ChosenRoute O P) (gb : List Out)
    (target : ∀i, O i → Out) (out : Finset Out) : ℂ :=
  actualOutputCoefficient out
    (openProduct (signedBasis Out) (gb ++ routeOpenWord T target))

def routeIntegratedCompleteRead (h : ℝ) (gb : List Out)
    (target : ∀i, O i → Out) (out : Finset Out) : ℂ :=
  T.record.sign * (∏ c, routeLocalIntegral T owner a p μ S h c) *
      routePostOutputSign T gb target out

theorem routeIntegratedCompleteRead_allTargets (h : ℝ) (gb : List Out)
    (target : ∀i, O i → Out) :
    (∑out : Finset Out,
      ‖routeIntegratedCompleteRead T owner a p μ S h gb target out‖) ≤
      ∏ c, ‖routeLocalIntegral T owner a p μ S h c‖ := by
  classical
  have hs := actualWickSign (List.finRange n) T.record
    (by simpa [actualOrderedRecordRoster] using T.mem)
  unfold routeIntegratedCompleteRead routePostOutputSign
  simp only [norm_mul,hs,one_mul,norm_prod]
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (actualCanonicalAllTargets (gb ++ routeOpenWord T target))
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))).trans_eq (mul_one _)
```
Same routeIntegratedRead_preRoutePrice proof replaces first bound with complete read bound. gb supplied by literal actual selected postgraph copy keys, not arbitrary extra slots. Graph scalar/path coefficient full grouped raw−flat before absolute; no double graph or log factor.

## 2. Actual selected scalar C_d from original joint component envelope

Fix chosen route d, actual old incidence labels B/K, optional ratio/profile/rare labels, numbered graph/log and raw comparison paths, complete X_c. True Q=y^-1 C^-1 from full selected principal used covariance. D_c is deterministic absolute product of actual selected non-Wick numerical coefficients: raw/old branch weights with original per-occurrence prepared norm (before cancellation across different supports); chosen comparison Duhamel coefficient with actual simplex divisor; chosen grouped graph/log coefficients and one first-incidence copy factorial. Include actual prescribed slot powers, but NOT primitive route weight already in routeFiberPrice. The normalized real comparison Gaussian for ReβQ carries all ratio, rare, score, owner factors in one S_c; outer true frozen Haar and grouped correlated instruction law unit. Numerical owner bound exp(−Reβ c_0 t² m_c/2−λ packet_c) on its actual structural-live mandatory/frozen product, m_c true chosen seeds, packet actual flagged face magnitude. Where selected scalar zero, term zero; no pointwise bound on arbitrary unprotected chart.

Ratio atom xγ=√|actual bγ|, actual endpoint multiplicity dγi≤2, Fγ=xγ exp(2xγ(1+Σ_i dγi z_i²)). Original (10.25),(10.27) half-weight ordered chain hit gives 16Σγ dγi xγ≤1/(2K_c), actual real C0≤K_c I, Σ_i dγi≤D_endpoint=2. Fourth root E(∏Fγ⁴)^1/4 ≤ (∏ xγ) exp[(2+4K_c D_endpoint)Σ xγ]. Keep ∏ xγ small actual optional activity. Rare reps genuine distinct physical selected block keys R_c, not repeated labels; event probability ≤exp[(2a K_c n_col−a R²)|R_c|], a≥0,2a≤1/(2K_c), R=c_L S_y; fourth root. Score one actual ordered fixed-total held Bell and same raw polynomial envelope P0≤B_c(1+Σz²)^k. Fixed k gives L²≤C_k B_c(1+K_c dim I_c)^k by (Σ z_i²)^{2k}≤dim^{2k−1}Σ|z_i|^{4k} and actual Gaussian marginal variances; no independence. For many raw special marks use actual many-disjoint-bank product source instead of fixed k growing with labels; retained ordinary prepared entries preserve fixed total derivative. Complex normalized absolute density multiplier (|β|/Reβ)^{dim I_c/2} ONCE, original thin chart ≤exp(9 dim I_c/(1+log y)^60). Hence actual one-law Hölder ratio4, rare4, score2 yields:
```
C_c := ∫ |S_c| ≤ D_c · exp(−Reβ c_0 t² m_c/2 − λ packet_c)
 · exp(9 dim I_c/(1+log y)^60)
 · (∏γ xγ) exp((2+4K_c D_endpoint) Σγ xγ)
 · exp((2a K_c n_col−a R²)|R_c|/4)
 · C_k B_c(1+K_c dim I_c)^k.
```
Every factor is named earlier actual numerical owner/ratio/rare/score supplier. This is concrete C_d=∏_c C_c in routeIntegratedRead_preRoutePrice. Product over actual disjoint components with proven Fubini; no independent probability factors within a component. Across assignment-specific charts per-path sup weights remain SAME deterministic envelopes. Each seed and distinct rare rep counted once globally (true joins), complex multipliers product gives total used dimension. Frozen/tag costs already absorbed in mandatory numerical reserve, no double price. Scalar factor from original postgraph/log and comparison chosen coefficients before cancellation.

## 3. Original stable Regions root sum

Actual comparison raw ordered terms at radius2h cost exp(C_{L,h}Σ |S_j|), actual changed support Σ|S_j|≤C_L(1+b)^4 m with m true seed count, join shared plaquettes and all inspected endpoints. Fixed L,h delay, t=gS_y, b=ceil(log y)^2, S_y=e^{(loglog y)^2}; C_{L,h}(1+b)^4 and ancillary polylog costs ≪ c S_y², spend half remaining owner exp(−cS_y² m), retain exp(−c'S_y² m). Distinct rare e^{-c''S_y² q} remains. Complex dim≤C_L(1+b)^4 times complete cover, exp(o(1) cover). Fixed score polynomial degree k and path/cover derivatives absorbed spare exponential on actual expanded support/slot/path cover, not old n alone. Grouped graph/log short good O(g poly(b,S)) from true path derivative supremum (wave separate), long exp(−c b), failed true seed. Ratio half-weight paths give ∏ xγ and small rooted hit sums. For each route term same root original incoming labels and once first occurrence/copy factorial, no #target price. After actual integration, one designated marked root remains unchanged, children true hits using e^{-spare n}n^d≤d!, rooted plane-tree count 4^{n−1}, marked placement ≤2^{n−1}. Original Connected log and exclusion/restore distinct outer factorials. For k≥2 actual evaluated marked vertices sum h over their nonempty input subsets inside original root sup, not external cardinal; legal disjointness before positive overcount. With pre-ratio/cover/slot reserves and small marked allowance, original p_s^{k−1}∏c_i for connected nonlinear and emitted scalar as hCost §3. This is exact route-specific cost summation before cancellation; sharp single principal C_jL^{-w} still from signed complete Columns reading, not route absolute price. Full native chart producer/pathtype displaced sup and all-history replay remain named. No score.