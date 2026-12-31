import XuGap.ActualOddShellStrictReal
import XuGap.ConeLow
import XuGap.ConeTensor
import XuGap.HookAction

noncomputable section

open MeasureTheory Real Filter Topology

open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {V : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ→H→L[ℂ] H} {Ω:H} {S:ℝ} {T:ShellTranslations P Ω}
    {F:HookFrame V} {X:V→ₗ[ℂ] ℝ→H→L[ℂ] H} {A:CompressedSpinor H}
    {Q:Fin 2→ℝ→H→L[ℂ] H} {c:ℂ}

omit [CompleteSpace H] in
theorem HookOrbit.odd_curl_estimate (h:HookOrbit F T X A Q c) (χ:CompactTransfer) (z:WeylPair)
    (ha:ShellEstimate P Ω S (9/2) (3/2) (lowShell (T.curl A χ (spinUnit 0) (spinUnit 1) z))) :
    ShellEstimate P Ω S (9/2) (3/2) (lowShell (T.read χ.test (X (F.currentCurl z)))) := by
  have a:=ha.const_smul c⁻¹
  rw [← map_smul] at a
  apply lowShell_congr a
  intro E he hu s hs _
  have e:E≤1:=by linarith
  simp only [Pi.smul_apply,h.curl_test χ he e hs z,inv_smul_smul₀ h.factor]

variable {τ:Type} {D:Submodule ℂ H} {G:Superalgebra D} {M:PointMultiplet G V τ}
 {P B:ℝ→H→L[ℂ] H} {o:D} {T:ShellTranslations P (o:H)} {r:EnergyCut (G.P 0) B}
 {X:V→ₗ[ℂ] ℝ→H→L[ℂ] H} {A A':CompressedSpinor H} {v:ℂ} {S:ℝ}
 {O W:Type} [Ring O] [Algebra ℂ O] [NormedAddCommGroup W] [NormedSpace ℝ W]
 (χ:CompactTransfer) (hc:0∉tsupport χ.f)

omit [CompleteSpace H] in
theorem PointMultiplet.currentCurl_submodule (M:PointMultiplet G V τ)
    (Z:Submodule ℂ V) (h:∀ v i j,M.deriv i j v∈Z) (z:WeylPair) :
    M.rightHook.currentCurl z∈Z ∧ M.leftHook.currentCurl z∈Z := by
  constructor
  · unfold HookFrame.currentCurl
    apply Z.sub_mem
    all_goals
      simp only [HookFrame.p,PointMultiplet.rightHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
      exact Z.add_mem (Z.smul_mem _ (h _ _ _)) (Z.smul_mem _ (h _ _ _))
  · unfold HookFrame.currentCurl
    apply Z.sub_mem
    all_goals
      simp only [HookFrame.p,PointMultiplet.leftHook,spinEval,LinearMap.add_apply,LinearMap.smul_apply]
      exact Z.add_mem (Z.smul_mem _ (h _ _ _)) (Z.smul_mem _ (h _ _ _))

variable {Y:Type} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {μ:Measure Momentum} [SigmaFinite μ] {L:Momentum→V→ₗ[ℂ] Y}
    {R:Type} [Group R] [MeasurableSpace R] [MeasurableMul₂ R] [MeasurableInv R]
    {a:SpectralOrbit R μ (axialWeight (fun k=>M.axialForm (L k)))}
    (b:SpinCover a) (η:Measure R) [SFinite η] [η.IsMulLeftInvariant] [NeZero η]
    (d:∀ E,0<E→E≤1/8→Nonempty (BandActions M r X E))

end XuGap
