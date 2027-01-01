# Exact target Schwartz primitive convolution read (source-only)

This is the next actual analytic dependency after root's verified 1D compact IBP, not another point receiver. Actual `Paper.Space` is ℝ⁴ Euclidean, `Paper.Test` is complex Schwartz. Actual common η_n from ActualSharpMollifierSequence (built by actualProfileAtExists/Mono, source pending) satisfies literal ProfileAt h_n 0, h_n=1/(n+1). Every compact primitive sector p_b=∏_{j=0}^3 b_{b_j}(x_j), real-valued then included into ℂ, is C^{r+1} and supported inside a fixed smaller cube (previous actual cutoff/half-axis source). Choose Euclidean support radius ρ>0 inside actual e/4 cube: e.g. each 1D support |t|≤ρ/2 gives total ||x||≤ρ (four coordinates). For eventual h_n≤ρ, Q_b,n support ⊆closedBall 0 (ρ+h_n)⊆closedBall 0 (2ρ), strictly inside e/4 local support if 2ρ<e/4. Thus actual CompletedNarrowSlab applies to every Q_b,n and all directional derivatives, differences, and η_n in one fixed cube. No arbitrary support-dependent operator or formal distribution.

Pinned Mathlib actual APIs (all imports hot available): Analysis/Convolution.lean `HasCompactSupport.convolution` line529; `support_convolution_subset_swap` line503; Analysis/Calculus/ContDiff/Convolution.lean `HasCompactSupport.contDiff_convolution_left` line430, `HasCompactSupport.hasFDerivAt_convolution_right` line61 (literal fderiv through convolution with bilinear precompR); ContDiff/Comp.lean `ContDiff.iteratedFDeriv_right` line754; FTaylorSeries.lean `fderiv_iteratedFDeriv` and `iteratedFDeriv_succ_eq_comp_left`; ContinuousLinearMap.lsmul ℝ ℝ, lsmul_apply in Analysis/Normed/Operator/Mul.lean 189–194. This gives exact all finite j derivative formula in the same target Space, without analytic-only symmetry lemma.

## 1. Raw concrete support and smooth Schwarz Q construction
Use q(y)=Re η(y), real nonnegative mass1 from actual ProfileAt. Define Q(x)=∫ q(y) • p(x−y)dy, i.e. convolution q ⋆[lsmul ℝ ℝ] p. q smooth compact, p continuous compact; convolution smooth by LEFT factor q, derivatives j≤r by RIGHT factor p. Unlike multiplying by a cutoff after convolution, actual Q is exact full convolution; support comes directly from Minkowski sum. Raw candidate (uncompiled, exact target types):
```lean
import ActualPrePointCanonicalPoints432
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution

namespace TargetReconstruction.Reconstruction.ActualSelected.PrePoint
open Paper Complex MeasureTheory Metric Set
open scoped Topology ContDiff SchwartzMap Convolution
noncomputable section

theorem actualPrimitiveConvolutionTargetTest
    (p : Space→ℂ) (ρ : ℝ) (hp : Continuous p)
    (hpSupp : tsupport p⊆closedBall (0:Space) ρ)
    (η : Test) (s : ℝ) (hη : ProfileAt s (0:Space) η) :
    ∃ Q : Test,
      (∀ x,Q x=∫ y : Space,(η y).re • p (x-y)) ∧
      tsupport Q⊆closedBall (0:Space) (ρ+s) := by
  let q : Space→ℝ := fun y=>(η y).re
  let L : ℝ→L[ℝ] ℂ→L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  let F : Space→ℂ := q ⋆[L,volume] p
  have hpC : HasCompactSupport p :=
    isCompact_closedBall.of_isClosed_subset (isClosed_tsupport p) hpSupp
  have hqS : tsupport q⊆tsupport η := by
    apply closure_mono
    intro y hy
    change q y≠0 at hy
    change η y≠0
    intro h
    exact hy (by simp [q,h])
  have hqC : HasCompactSupport q :=
    isCompact_closedBall.of_isClosed_subset (isClosed_tsupport q) (hqS.trans hη.1)
  have hqs : ContDiff ℝ ∞ q := Complex.reCLM.contDiff.comp (η.smooth _)
  have hF : ContDiff ℝ ∞ F :=
    hqC.contDiff_convolution_left L hqs (hp.locallyIntegrable (μ:=volume))
  have hFC : HasCompactSupport F := hqC.convolution L hpC
  have hread (x : Space) : F x=∫ y : Space,q y • p (x-y) := by
    simp only [F,MeasureTheory.convolution_def,L,ContinuousLinearMap.lsmul_apply]
  let Q : Test := hFC.toSchwartzMap hF
  have hsQ : tsupport Q⊆closedBall (0:Space) (ρ+s) := by
    change tsupport F⊆_
    refine closure_minimal ?_ isClosed_closedBall
    intro x hx
    by_contra hn
    apply hx
    rw [hread]
    have hz (y : Space) : q y • p (x-y)=0 := by
      by_cases hq : q y=0
      · simp [hq]
      · by_cases hpx : p (x-y)=0
        · simp [hpx]
        · exfalso
          have hy : y∈closedBall (0:Space) s:=hη.1(hqS (subset_tsupport q hq))
          have hd : x-y∈closedBall (0:Space) ρ:=hpSupp (subset_tsupport p hpx)
          rw [mem_closedBall,dist_zero_right] at hy hd
          apply hn
          rw [mem_closedBall,dist_zero_right]
          calc
            ‖x‖=‖(x-y)+y‖ := by rw [sub_add_cancel]
            _ ≤ ‖x-y‖+‖y‖ := norm_add_le _ _
            _ ≤ ρ+s := add_le_add hd hy
    simp [hz]
  exact ⟨Q,fun x=>hread x,hsQ⟩
end
end TargetReconstruction.Reconstruction.ActualSelected.PrePoint
#print axioms TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualPrimitiveConvolutionTargetTest
```
API caveats: convolution notation scope may be open scoped Convolution (checked syntax upstream); hqC.convolution L hpC may have L implicit (check compiler); hp.locallyIntegrable requires μ finite on compacts, true physical volume. hqS∶ closure support η argument definally η coe; if not use change membership Function.support η. hFC.toSchwartzMap evaluation rfl/SchwartzMap.of_compactSupport. This lemma supplies actual Q_b,n on given same physical bump no Cauchy/point input.

## 2. Exact iterated derivative through convolution (earliest native analytic theorem)
Mathematically for q compact real, p C^{r+1}_c:
  D^j Q(x)=∫ q(t) • D^j p(x−t)dt (0≤j≤r+1).
Use actual right convolution derivative theorem inducting j, with E_j=Space[×j]→L[ℝ]ℂ, P_j(x)=iteratedFDeriv ℝ j p x. For j≤r, `hp.iteratedFDeriv_right (show 1+j≤r+1 ...)` gives C^1 P_j. HasCompactSupport of P_j from `tsupport_iteratedFDeriv_subset j` and compact p. Let L_j=ContinuousLinearMap.lsmul ℝ ℝ on E_j. Base j=0: iteratedFDeriv_zero_eq_comp, currying Fin0 continuous linear equivalence commutes with integral. Step:
  have h := hp_jC.hasFDerivAt_convolution_right L_j (q_cont.locallyIntegrable ...) hp_jC1 x;
  fderiv (q ⋆ L_j P_j) x = ∫ q(t) • fderiv P_j(x−t)dt,
  by h.fderiv, convolution_def, L.precompR apply. Exact `fderiv_iteratedFDeriv` identifies fderiv P_j with currying-left equivalence applied D^{j+1}p. Apply inverse curry CLM through integral (integrability compact bounded) to get formula. This uses no commuting of arbitrary higher order derivatives; all actual derivatives in fixed iteratedFDeriv order. Uniform M_b h_n then follows exactly from probability integral and mean value. This is the earliest native analytic convolution identity; all subsequent finite Cauchy arithmetic is independent/native candidate.

Lean-oriented exact statement to implement as one module, with actual Q built by first theorem. Do not broaden to generic Q with assumed derivative law.
```lean
theorem actualPrimitiveConvolutionTargetDerivatives
    (r : ℕ) (p : Paper.Space→ℂ) (ρ s : ℝ)
    (hp : ContDiff ℝ (r+1:ℕ) p)
    (hpSupp : tsupport p⊆Metric.closedBall (0:Paper.Space) ρ)
    (η : Paper.Test) (hη : ProfileAt s (0:Paper.Space) η) :
    ∃ Q : Paper.Test,
      (∀ x,Q x=∫ y : Paper.Space,(η y).re • p (x-y)) ∧
      tsupport Q⊆Metric.closedBall (0:Paper.Space) (ρ+s) ∧
      (∀ j≤r,∀ x,iteratedFDeriv ℝ j (⇑Q) x=
        ∫ y : Paper.Space,(η y).re • iteratedFDeriv ℝ j p (x-y)) := ...
```
Proof obligations explicitly reduce to curry-through-integral as above. For use at root native replay, can split support theorem (source full) and derivative induction. Here Q_b is same exact convolution from section1. No final point assumptions or generic lemma beyond quantitative finite scalar Cauchy.

## 3. Actual derivative coefficients and sector supports
Define w_b : List(Fin4) by lists of repeated coordinate index m when b_i=true, in fixed chronological coordinate order. Exact size of list m*card(active)≤4m. Define D_b Q by fold over actual SchwartzMap.lineDerivOpCLM ℂ Paper.Test (actualTargetAxisVec i). Support containment follows repeated tsupport_lineDerivOp_subset. Tensor 1D compiled IBP on each dimension and Fubini gives exact η_n=Σ_b D_b Q_b,n; derivative coefficients all +1 in the primitive identity because b0 is negative q_m, not separate arbitrary constants. In padded physical Fδ compare test derivative D_b with spectral P(w_b) using fixed ordered occurrence derivative append, sign (−1)^|w_b|=+1 since m even. Therefore constants C_b=2^|w_b| (|w_b|!)² τ^−|w_b| Cδ,v from actual positive residual moment cap and narrow bound (τ chosen common positive heat reserve), not an independent derivative estimate. Q difference size bound M_b(h_n+h_k) derived from derivative convolution formula section2. All b finite and support inside one same K eventually; source actualSharpSixteenCauchy then proves hc for actual rows Fδ(v,η_n), no A assumed. This settles the exact remaining analytic local Cauchy source at mathematical level once native convolution derivative identity and tensor identity are registered.

Final PointLimit assembly still uses existing actualSelectedCenteredSharpRead432-source-patch §§3–8 and actualSelectedKernelPointLimitFromOrderedRead, with selected W quotient nondeg, actual old cone/period/RP/covariance/star only. Native syntax/replay of this new module absent, no score.

## 4. Raw complete finite iterated derivative proof, not a placeholder
Exact Mathlib currying maps are LinearIsometryEquiv (Curry.lean 148,472), so integral_comp_comm via .toLinearIsometry works without integrability precondition in lemma. Actual convolution derivative (ContDiff/Convolution.lean 61–90) supplies fderiv after one right factor derivative; precompR evaluation definitional. The following concrete finite induction avoids generic postulated higher derivative identity. Source-only, exact target Space and real-weighted complex convolution.
```lean
-- same imports, namespace and scopes as section1

theorem actualTargetConvolutionDerivatives (r : ℕ)
    (p : Space→ℂ) (hp : ContDiff ℝ (r+1:ℕ) p) (hpc : HasCompactSupport p)
    (q : Space→ℝ) (hq : Continuous q) (hqc : HasCompactSupport q) :
    ∀ j≤r,∀ x : Space,
      iteratedFDeriv ℝ j (q ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] p) x =
        ∫ y : Space,q y • iteratedFDeriv ℝ j p (x-y) := by
  intro j hj
  induction j with
  | zero =>
    intro x
    let e := (continuousMultilinearCurryFin0 ℝ Space ℂ).symm
    rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    change e ((q ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] p) x)=_
    rw [MeasureTheory.convolution_def]
    simp only [ContinuousLinearMap.lsmul_apply]
    rw [←e.toLinearIsometry.integral_comp_comm]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [iteratedFDeriv_zero_eq_comp,Function.comp_apply]
    exact e.map_smul _ _
  | succ j ih =>
    intro x
    let P := iteratedFDeriv ℝ j p
    let E := ContinuousMultilinearMap ℝ (fun _ : Fin j=>Space) ℂ
    let L : ℝ→L[ℝ] E→L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1)=>Space) ℂ
    have heq : iteratedFDeriv ℝ j (q ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] p)=
        q ⋆[L,volume] P := by
      funext z
      rw [ih (by omega) z,MeasureTheory.convolution_def]
      rfl
    have hP : ContDiff ℝ 1 P := by
      apply hp.iteratedFDeriv_right
      exact_mod_cast (show 1+j≤r+1 by omega)
    have hPC : HasCompactSupport P :=
      hpc.of_isClosed_subset (isClosed_tsupport _) (tsupport_iteratedFDeriv_subset j)
    have hD := (hPC.hasFDerivAt_convolution_right L
      (hq.locallyIntegrable (μ:=volume)) hP x).fderiv
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply,heq,hD]
    change e.symm ((q ⋆[L.precompR Space,volume] fderiv ℝ P) x)=_
    rw [MeasureTheory.convolution_def]
    have hinner : (fun y : Space=>(L.precompR Space) (q y) (fderiv ℝ P (x-y)))=
        fun y=>e (q y • iteratedFDeriv ℝ (j+1) p (x-y)) := by
      funext y
      rw [map_smul]
      have hPderiv : fderiv ℝ P (x-y)=e (iteratedFDeriv ℝ (j+1) p (x-y)) := by
        change fderiv ℝ (iteratedFDeriv ℝ j p) (x-y)=_
        rw [fderiv_iteratedFDeriv]
        rfl
      rw [hPderiv]
      ext z
      rfl
    rw [hinner,e.toLinearIsometry.integral_comp_comm,e.symm_apply_apply]

-- Combine with the support-and-smooth actual Schwartz constructor.
theorem actualPrimitiveConvolutionTargetDerivatives
    (r : ℕ) (p : Space→ℂ) (ρ s : ℝ)
    (hp : ContDiff ℝ (r+1:ℕ) p)
    (hpSupp : tsupport p⊆closedBall (0:Space) ρ)
    (η : Test) (hη : ProfileAt s (0:Space) η) :
    ∃ Q : Test,
      (∀ x,Q x=∫ y : Space,(η y).re • p (x-y)) ∧
      tsupport Q⊆closedBall (0:Space) (ρ+s) ∧
      (∀ j≤r,∀ x,iteratedFDeriv ℝ j (⇑Q) x=
        ∫ y : Space,(η y).re • iteratedFDeriv ℝ j p (x-y)) := by
  obtain ⟨Q,hQ,hS⟩ := actualPrimitiveConvolutionTargetTest p ρ hp.continuous hpSupp η s hη
  let q : Space→ℝ := fun y=>(η y).re
  have hq : Continuous q := Complex.reCLM.continuous.comp η.continuous
  have hqS : tsupport q⊆tsupport η := by
    apply closure_mono
    intro y hy
    change q y≠0 at hy
    change η y≠0
    intro h
    exact hy (by simp [q,h])
  have hqC : HasCompactSupport q :=
    isCompact_closedBall.of_isClosed_subset (isClosed_tsupport q) (hqS.trans hη.1)
  have hpC : HasCompactSupport p :=
    isCompact_closedBall.of_isClosed_subset (isClosed_tsupport p) hpSupp
  have hQeq : (⇑Q : Space→ℂ)=q ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] p := by
    funext x
    rw [hQ x,MeasureTheory.convolution_def]
    rfl
  refine ⟨Q,hQ,hS,?_⟩
  intro j hj x
  rw [hQeq]
  exact actualTargetConvolutionDerivatives r p hp hpC q hq hqC j hj x
```
Syntax caveats: induction j dependent hj as in compiled IBP; if currying map rw with map_smul selects wrong coercion, use e.toLinearIsometry.map_smul; hinner ext z may need simp [L,ContinuousLinearMap.precompR_apply]. Exact precompR signature above. At successor rw of iteratedFDeriv_succ_eq_comp_left expects function composition; heq definally operator. The hPC proof may require tsupport_iteratedFDeriv_subset (𝕜:=ℝ) (f:=p) j. Actual ContDiff ℝ (r+1:ℕ) elaborates cast to ℕ∞ω. This is a concrete full derivative induction source, no compiler executed. It directly links positive spectral/cauchy with literal actual target Q, rather than assuming any convolution derivative premise.
