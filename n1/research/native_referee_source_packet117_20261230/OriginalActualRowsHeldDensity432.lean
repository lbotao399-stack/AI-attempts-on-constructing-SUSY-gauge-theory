import OriginalActualSelectedInverseGap432
import OriginalActualHeldCoordinateScoreBinding432
import OriginalActualHeldDerivedInverse432
import Mathlib.Tactic
/-! Actual original (12.6) held Haar/Gaussian derivative built from
the very same native Rows/Windows, true selected mean and covariance.
No independent selected covariance or inverse derivative. -/
noncomputable section
open Matrix Filter Topology
open scoped BigOperators
namespace XuGap.OriginalActualRowsHeldDensity432
open Sprint19 ActualSelectedGramWindowBinding851 ActualPhysicalWindowResidual851
 OriginalActualSelectedRowsScoreJets432 OriginalActualPhysicalGramJet432
 OriginalActualPhysicalWindowJet432 OriginalActualPhysicalWindowMeanJet432
 OriginalActualSelectedInverseGap432 OriginalActualHeldCoordinateScoreBinding432
 OriginalActualHeldDerivedInverse432 OriginalActualHeldHaarScore432
 OriginalActualHeldInverseQuadraticScore432 OriginalActualHeldScorePrice432
variable {I G R H:Type} [Fintype G] [DecidableEq G] [Fintype R]
 [Fintype I] [DecidableEq I] [Fintype H]

def actualRowsHeldDensity (κ α:ℂ) (w:Windows I G) (rows:ℝ→Rows G R)
    (J:Finset I) (g:ℝ) (a:ℝ→I→ℝ) (z0:I→ℝ) (j:H→ℝ→ℝ):ℝ→ℂ:=
  fullHeldDensity κ α (fun t=>w.cov (rows t)) (fun t=>(w.cov (rows t))⁻¹)
    (heldZ J g a (fun t=>w.mean (rows t)) z0) j

def covJet (w:Windows I G) (A D:Rows G R) (O:NativeWindowRoster G):Matrix I I ℝ:=
  (actualSymCovarianceJet (fullSelectedGram w A) (fullGramJet w A D) O).submatrix w.loc w.loc

def meanJet (w:Windows I G) (A D:Rows G R) (O:NativeWindowRoster G):I→ℝ:=
  fun i=>actualMeanJet (fullSelectedGram w A) (fullGramJet w A D) O
    (fullSelectedSource w A) (fullSourceJet w A D) (w.loc i)

def actualRowsHeldScore (α:ℂ) (w:Windows I G) (rows:ℝ→Rows G R) (D:Rows G R)
    (O:NativeWindowRoster G) (J:Finset I) (g:ℝ) (a:ℝ→I→ℝ)
    (a' z0:I→ℝ) (j:H→ℝ→ℝ) (j':H→ℝ) (s:ℝ):ℂ:=
  heldScore α (w.cov (rows s))⁻¹ (covJet w (rows s) D O)
    (heldZ J g a (fun t=>w.mean (rows t)) z0 s)
    (heldVelocity J g a' (meanJet w (rows s) D O))+(haarPrice j j' s:ℂ)

theorem actual_rows_held_density_derivative (κ α:ℂ) (w:Windows I G)
    (rows:ℝ→Rows G R) (D:Rows G R) (O:NativeWindowRoster G)
    (hO:∀ i:I,O.patch (w.loc i)=w.patch i)
    (J:Finset I) (g:ℝ) (a:ℝ→I→ℝ) (a' z0:I→ℝ)
    (j:H→ℝ→ℝ) (j':H→ℝ) (s:ℝ)
    (hL:∀ r x,HasDerivAt (fun t=>(rows t).L r x) (D.L r x) s)
    (hf:∀ r,HasDerivAt (fun t=>(rows t).f r) (D.f r) s)
    (hA:∀ᶠ t in 𝓝 s,(fullSelectedGram w (rows t)).PosDef)
    (hCpos:∀ᶠ t in 𝓝 s,(w.cov (rows t)).PosDef)
    (ha:∀ i∈J,HasDerivAt (fun t=>a t i) (a' i) s)
    (hj:∀ h,HasDerivAt (j h) (j' h) s) (hjp:∀ h,0<j h s):
    HasDerivAt (actualRowsHeldDensity κ α w rows J g a z0 j)
      (actualRowsHeldDensity κ α w rows J g a z0 j s*
        actualRowsHeldScore α w rows D O J g a a' z0 j j' s) s:=by
  let C:=fun t=>w.cov (rows t)
  let Q:=fun t=>(C t)⁻¹
  let C':=covJet w (rows s) D O
  let Z:=heldZ J g a (fun t=>w.mean (rows t)) z0
  let Z':=heldVelocity J g a' (meanJet w (rows s) D O)
  have hCp:(C s).PosDef:=hCpos.self_of_nhds
  have hdet:(C s).det≠0:=hCp.det_pos.ne'
  have hcq:C s*Q s=1:=Matrix.mul_nonsing_inv _ hdet.isUnit
  have hqc:Q s*C s=1:=Matrix.nonsing_inv_mul _ hdet.isUnit
  have hinv:∀ᶠ t in 𝓝 s,C t*Q t=1:=hCpos.mono fun t ht=>Matrix.mul_nonsing_inv _ ht.det_pos.ne'.isUnit
  have hC:∀ i j,HasDerivAt (fun t=>C t i j) (C' i j) s:=
    actual_selected_covariance_rows_curve w rows D O hO s hL hA
  have hQ:∀ i j,HasDerivAt (fun t=>Q t i j) ((-(Q s*C'*Q s)) i j) s:=
    actual_inverse_entry_from_covariance hC hcq hqc hinv
  have hZ:∀ i,HasDerivAt (fun t=>Z t i) (Z' i) s:=heldZ_derivative ha
    (fun i _=>actual_selected_mean_rows_curve w rows D O hO s hL hf hA i)
  exact actual_full_held_score κ α hC hQ hZ hinv hcq hqc hdet hj hjp

theorem actual_rows_held_score_price (α:ℂ) (w:Windows I G)
    (rows:ℝ→Rows G R) (D:Rows G R) (O:NativeWindowRoster G)
    (J:Finset I) (g:ℝ) (a:ℝ→I→ℝ) (a' z0:I→ℝ) (j:H→ℝ→ℝ) (j':H→ℝ) (s:ℝ)
    (m D₁ A₁ B₁ H₁:ℝ)
    (hm:0<m) (hg:0<g) (hA₁:0≤A₁) (hB₁:0≤B₁) (hH₁:0≤H₁)
    (hfloor:(w.cov (rows s)-m•(1:Matrix I I ℝ)).PosSemidef)
    (hC:RC (covJet w (rows s) D O) D₁)
    (ha:∀ i∈J,|a' i|≤A₁) (hb:∀ i∈J,|meanJet w (rows s) D O i|≤B₁)
    (hj:∀ h,|j' h/j h s|≤H₁):
    let K:=(Fintype.card I:ℝ)*m⁻¹
    let V:=(J.card:ℝ)*((A₁+B₁)/g)^2
    ‖actualRowsHeldScore α w rows D O J g a a' z0 j j' s‖≤
      ((Fintype.card I:ℝ)*K*D₁/2+‖α‖*(K*(1+V)+K*D₁*K)+(Fintype.card H:ℝ)*H₁)*
        (1+energy (heldZ J g a (fun t=>w.mean (rows t)) z0 s)):=by
  dsimp only
  have hQ:=actual_inverse_rc_from_selected_floor (w.cov (rows s)) m hm hfloor
  let V:ℝ:=(J.card:ℝ)*((A₁+B₁)/g)^2
  have hv:0≤V:=by dsimp [V]; positivity
  have he:0≤energy (heldZ J g a (fun t=>w.mean (rows t)) z0 s):=
    Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hu:=held_velocity_energy hg hA₁ hB₁ ha hb
  have hvel:energy (heldVelocity J g a' (meanJet w (rows s) D O))≤
       V*(1+energy (heldZ J g a (fun t=>w.mean (rows t)) z0 s)):=by
    exact hu.trans (le_mul_of_one_le_right hv (by linarith))
  exact actual_full_score_price α hQ hC hv hH₁ _ _ hvel j j' s hj

end XuGap.OriginalActualRowsHeldDensity432
#print axioms XuGap.OriginalActualRowsHeldDensity432.actual_rows_held_density_derivative
#print axioms XuGap.OriginalActualRowsHeldDensity432.actual_rows_held_score_price
